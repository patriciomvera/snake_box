import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s30618 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 88255274414894044026257412) (lf 117657408552976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1597507) (lf 6124985639985762959368) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 1153049058022850582) (lf 1892515) (lf 1892515))) (node (node (lf 4899020807) (lf 3277173) (lf 4899020807) (lf 4899020807)) (node (lf 128105521160357) (lf 6715425577628246376478) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344237589254090412032012) (lf 8560181037701221892104) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 129757942218856) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911371) (lf 92363809120296) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416622097) (lf 7527136367765052981292) (lf 35737416622097) (lf 35737416622097)) (node (lf 14430134419) (lf 1153052355886694412) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 1153051258119880742) (lf 16577781975) (lf 16577781975))) (node (node (lf 954862087519248516) (lf 1135023665269669972) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135252212498582) (lf 117659958689846) (lf 135252212498582) (lf 135252212498582)) (node (lf 1810643) (lf 8560036929110215540756) (lf 1810643) (lf 1810643)) (node (lf 3490065) (lf 8781587036667273412678) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597579) (lf 3539277) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 7084324429206577840156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 90169080578056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 107763280150566) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964965) (lf 1134993975838048286) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 1153052355618258952) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413930598604) (lf 7305658340891777351716) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 44531361882121) (lf 819750800632234030) (lf 44531361882121) (lf 44531361882121)) (node (lf 7084346957107568115856) (lf 9297978763947629002798) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 117112149942421) (lf 130851414065166) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020088513050675347548) (lf 9002947953457562779696) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 118209782210711) (lf 6641530507245635469328) (lf 118209782210711) (lf 118209782210711)) (node (lf 466997) (lf 13690830920) (lf 466997) (lf 466997)) (node (lf 8389369885) (lf 8560172037099036901396) (lf 8389369885) (lf 8389369885)) (node (lf 3440927) (lf 1153055658985029712) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3473751) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 7822284264148849655836) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 7305649318299359805448) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 135251742343216) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743115) (lf 756694358065217564) (lf 95117487743115) (lf 95117487743115)) (node (lf 11611185293) (lf 6715425583125804515368) (lf 11611185293) (lf 11611185293)) (node (lf 100949364644900102929465358) (lf 108861046964236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111830139851395719213236274) (lf 1153029267752779812) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 114910844559501) (lf 1135006073083625524) (lf 114910844559501) (lf 114910844559501)) (node (lf 64325255864341) (lf 117659421818926) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856248672278) (lf 1153022669206519822) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16510730462) (lf 1153030368606601272) (lf 16510730462) (lf 16510730462))) (node (node (lf 253979) (lf 6715389541134645952528) (lf 253979) (lf 253979)) (node (lf 516123) (lf 14362001486) (lf 516123) (lf 516123)) (node (lf 15101321431) (lf 1153055654958497812) (lf 15101321431) (lf 15101321431)) (lf 3457321))) (node (node (node (lf 2617368583) (lf 3195235) (lf 2617368583) (lf 2617368583)) (node (lf 57727649128457) (lf 9298113862040845713436) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 8560081958509419560968) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274569) (lf 134153572876356) (lf 7047274569) (lf 7047274569))) (node (node (lf 7527046286980775231620) (lf 1134996726765027356) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91277957943850287122169894) (lf 116559507521576) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396644407632502292496) (lf 7231916387398939181068) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 139104664576213) (lf 8560118003799113007142) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3557007381) (lf 1597512) (lf 3557007381) (lf 3557007381)) (node (lf 31339772698647) (lf 12080234548) (lf 31339772698647) (lf 31339772698647)) (node (lf 15034138836) (lf 96766955749396) (lf 15034138836) (lf 15034138836)) (node (lf 3482023) (lf 9002902928456405270596) (lf 3482023) (lf 3482023))) (node (node (lf 122056462221454) (lf 819734301850910736) (lf 122056462221454) (lf 122056462221454)) (node (lf 4362592303) (lf 5239505895649074839560) (lf 4362592303) (lf 4362592303)) (node (lf 17248821469) (lf 8560027923010472411158) (lf 17248821469) (lf 17248821469)) (lf 3359031)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 711654508266242076) (lf 99517145063557) (lf 99517145063557)) (node (lf 680003) (lf 7674512142180183867400) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 101166076067876) (lf 1990851) (lf 1990851))) (node (node (lf 4899086345) (lf 3408249) (lf 4899086345) (lf 4899086345)) (node (lf 128104984289417) (lf 7084369466302363254814) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344827939109294114897932) (lf 8560226073697495678984) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792429645) (lf 17181769832) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 783705509597364358) (lf 810742501865848876) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737416572945) (lf 112161729380396) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327135158341) (lf 1153002877996924942) (lf 64327135158341) (lf 64327135158341)) (node (lf 1112522164304265398) (lf 8560118009296671146032) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3691241495) (lf 14362001475) (lf 3691241495) (lf 3691241495)) (node (lf 3825655861) (lf 12885491776) (lf 3825655861) (lf 3825655861)) (node (lf 1728715) (lf 7305703368091958116372) (lf 1728715) (lf 1728715)) (node (lf 3408153) (lf 8707908146763358076998) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1089541) (lf 3457359) (lf 1089541) (lf 1089541)) (node (lf 96218610196615) (lf 94568469331996) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026937276964839618) (lf 107761266884616) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15638241477) (lf 129753513033766) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 774708755769425936) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 963857187447881758) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707800064226900869260) (lf 6493893502061884063756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298226494919463764140) (lf 6789194542823244169252) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10035389073414974177288) (lf 819754099167117364) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 864788446912512144) (lf 954858784151896110) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16443416773) (lf 6125057700878335901710) (lf 16443416773) (lf 16443416773)) (node (lf 141304224719085) (lf 1153049059767681072) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 963870386419851410) (lf 7526974222785304559632) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 466985) (lf 14362001480) (lf 466985) (lf 466985)) (node (lf 15101304989) (lf 8707754996888236507156) (lf 15101304989) (lf 15101304989)) (node (lf 3178789) (lf 1153055660595642472) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128487) (lf 85767142047772) (lf 57727649128487) (lf 57727649128487)) (node (lf 117661100425350) (lf 9002749773083725561864) (lf 117661100425350) (lf 117661100425350)) (node (lf 6912794663) (lf 114361557975096) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743109) (lf 819744752848519196) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693858444) (lf 98967321215016) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535523156041) (lf 130851279847436) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007157) (lf 9002902910864219226148) (lf 2007157) (lf 2007157))) (node (node (lf 936845489248256140) (lf 12215148598) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11363716797751741530132) (lf 100067638165556) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16577650899) (lf 8707800029585975410702) (lf 16577650899) (lf 16577650899)) (node (lf 141304157438144) (lf 9002947957855609290808) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10478164980977407000588) (lf 94567664025616) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581237) (lf 123159530176596) (lf 1581237) (lf 1581237)) (node (lf 14967038111) (lf 107762206408726) (lf 14967038111) (lf 14967038111)) (lf 3359023))) (node (node (node (lf 4765048839) (lf 3211625) (lf 4765048839) (lf 4765048839)) (node (lf 92919941079177) (lf 138548935098396) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302231115) (lf 7674674271766769500168) (lf 5302231115) (lf 5302231115)) (node (lf 15638249700) (lf 127556637229126) (lf 15638249700) (lf 15638249700))) (node (node (lf 43432789811215) (lf 864780749256523806) (lf 43432789811215) (lf 43432789811215)) (node (lf 131403519221927) (lf 138549740404776) (lf 131403519221927) (lf 131403519221927)) (node (lf 15034097868) (lf 8560117989505461846028) (lf 15034097868) (lf 15034097868)) (node (lf 1135041812513980628) (lf 1153029267886997542) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 83418980840616371454885892) (lf 1008918479804039244) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93696104730989123407855654) (lf 117659824472116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778333) (lf 114359142055956) (lf 778333) (lf 778333)) (node (lf 3178761) (lf 8781587035567761784900) (lf 3178761) (lf 3178761))) (node (node (lf 303139) (lf 7527136352371890192400) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 7305541231908302716936) (lf 4228243487) (lf 4228243487)) (node (lf 827427) (lf 9002839852772854530070) (lf 827427) (lf 827427)) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 6715371533333206204444) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 9002677715489687502856) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 127554355527716) (lf 7315726437) (lf 7315726437))) (node (node (lf 92918464454789) (lf 3187075) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560081976655523119240) (lf 100066161770526) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 112713566560397) (lf 9076734907762302648328) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788191944845590572) (lf 17181802604) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1187857) (lf 954857689941966892) (lf 1187857) (lf 1187857)) (node (lf 97318524526761) (lf 117659287601196) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544308438262509879364) (lf 90169483231246) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852597305) (lf 8707746005082144538672) (lf 7852597305) (lf 7852597305))) (node (node (lf 30238650327059) (lf 15033172035) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825655849) (lf 954868679756595264) (lf 3825655849) (lf 3825655849)) (node (lf 6510321741) (lf 9076590799171296296980) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 1153052359779008582) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 4630585349) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 7895990175650529263644) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670172895966150788) (lf 129751499767816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 17181229094) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957921293) (lf 918813493921603600) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068532859376786292748) (lf 116558836432926) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 61028331806791) (lf 81373255860236) (lf 61028331806791) (lf 61028331806791)) (node (lf 61029808201775) (lf 7231952429390097743908) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 79724190736521) (lf 954862087988478004) (lf 79724190736521) (lf 79724190736521)) (node (lf 3691405331) (lf 7822338317239982850094) (lf 3691405331) (lf 3691405331)) (node (lf 134704470204565) (lf 8560027918612425900046) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153060609204256988) (lf 7305793459875714990136) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 3825393685) (lf 6346391609265000529936) (lf 3825393685) (lf 3825393685)) (node (lf 106115288703145) (lf 13690847308) (lf 106115288703145) (lf 106115288703145)) (node (lf 14832738461) (lf 9002947938064399990804) (lf 14832738461) (lf 14832738461)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061861) (lf 918820091125661724) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535120453701) (lf 7674593206973476683784) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 134152767569976) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552868493) (lf 85767142006812) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026184060967) (lf 105564391079976) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523123217) (lf 6789140486433576091660) (lf 44535523123217) (lf 44535523123217)) (node (lf 64329148440629) (lf 1153051257985663012) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1543675923) (lf 12886237248) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 954862082686779444) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038103) (lf 1153049057485979662) (lf 14967038103) (lf 14967038103)) (node (lf 3219847) (lf 1153049060304551992) (lf 3219847) (lf 3219847))) (node (node (lf 120956816359564) (lf 9297942718657935556624) (lf 120956816359564) (lf 120956816359564)) (node (lf 1482925) (lf 138553498501216) (lf 1482925) (lf 1482925)) (node (lf 1585320401457348688) (lf 129752439291926) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178801))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (node (lf 128104984289447) (lf 756691603649003550) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679437) (lf 1153022668803866632) (lf 1679437) (lf 1679437)) (node (lf 15638249640) (lf 135253218738246) (lf 15638249640) (lf 15638249640))) (node (node (lf 81605370651179753903570950) (lf 10603749406) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130853696299174) (lf 7084360466799689891884) (lf 130853696299174) (lf 130853696299174)) (node (lf 123159329734800) (lf 7674737324360576057356) (lf 123159329734800) (lf 123159329734800)) (node (lf 1135041811574325428) (lf 1153030367398641702) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 99516339626117) (lf 1135019264605519939) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 864791189248278582) (lf 101717107859607) (lf 101717107859607)) (node (lf 761883) (lf 135249863294996) (lf 761883) (lf 761883)) (node (lf 3178765) (lf 8707908145663846449220) (lf 3178765) (lf 3178765))) (node (node (lf 1351843) (lf 79170072281104) (lf 1351843) (lf 1351843)) (node (lf 175926223028280) (lf 78074452492296) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892581) (lf 7674737329858134196246) (lf 1892581) (lf 1892581)) (lf 3522875)))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1335431) (lf 1335431)) (node (lf 30239724199943) (lf 92369446043676) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681115943860034904130) (lf 8559964864919107715080) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852630117) (lf 135250937036836) (lf 7852630117) (lf 7852630117))) (node (node (lf 92368171745412) (lf 3416479) (lf 92368171745412) (lf 92368171745412)) (node (lf 3154485291) (lf 105563719991326) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 8781713103371979554824) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 17181868148) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175854089) (lf 11544059948) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751783057) (lf 98967723868206) (lf 106114751783057) (lf 106114751783057)) (node (lf 14295916741) (lf 108861181181966) (lf 14295916741) (lf 14295916741)) (node (lf 206715971502136) (lf 9002902917461288992816) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 118208171532435) (lf 16912449603) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543157) (lf 117660629778496) (lf 4362543157) (lf 4362543157)) (node (lf 8389369941) (lf 9002839851673342902292) (lf 8389369941) (lf 8389369941)) (node (lf 3490077) (lf 1153049061915164752) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 98966515908636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687899719) (lf 17180983304) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 114361021104176) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932933) (lf 10939924496) (lf 42333143932933) (lf 42333143932933)) (node (lf 130304007577765) (lf 94569274638376) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104501263) (lf 91268860657676) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911023) (lf 8781478931584518651940) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697059465) (lf 1008913530995081268) (lf 114908697059465) (lf 114908697059465)) (node (lf 29140480991253) (lf 1008901980485697582) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641372183) (lf 1153012773601722382) (lf 52232641372183) (lf 52232641372183)) (node (lf 140753999085790) (lf 1153029269094957112) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 153935386165268) (lf 86871082516496) (lf 153935386165268) (lf 153935386165268)) (node (lf 105565532897448) (lf 123158993305676) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510338079) (lf 9003056024455457079316) (lf 6510338079) (lf 6510338079)) (lf 3227943))) (node (node (node (lf 1543577607) (lf 3490145) (lf 1543577607) (lf 1543577607)) (node (lf 57728185999397) (lf 954848888547295260) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453641) (lf 1153012773199069192) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 114362363281476) (lf 16577781959) (lf 16577781959))) (node (node (lf 6346382602072256233604) (lf 1008895937198424092) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34637770711055) (lf 11274879016) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750395921) (lf 7674593209172499939340) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852564533) (lf 7674638259462424887334) (lf 7852564533) (lf 7852564533))) (node (node (lf 115458788458643) (lf 5235081283) (lf 115458788458643) (lf 115458788458643)) (node (lf 134702322458773) (lf 918833285265195060) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 7674521155976508391444) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326211) (lf 1153056756886061112) (lf 3326211) (lf 3326211))) (node (node (lf 10551960982613777399830) (lf 810727102998806544) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2072749) (lf 16509747227) (lf 2072749) (lf 2072749)) (node (lf 193520556802128) (lf 6125057705276382412822) (lf 193520556802128) (lf 193520556802128)) (lf 3309875))) (node (node (node (lf 11208417415) (lf 3285391) (lf 11208417415) (lf 11208417415)) (node (lf 101716705222821) (lf 774706002561171486) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535388872717) (lf 8707745983091911983112) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 130855843250256) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387275) (lf 783718705078321192) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941189365801) (lf 98967589650476) (lf 26941189365801) (lf 26941189365801)) (node (lf 102158438002440724053245970) (lf 8707800028486463782924) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 9076734924254977064998) (lf 7986667575) (lf 7986667575))) (node (node (lf 954848892909928580) (lf 138549404860494) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101167352037526) (lf 112162400469046) (lf 101167352037526) (lf 101167352037526)) (node (lf 680011) (lf 6789140490831622602772) (lf 680011) (lf 680011)) (node (lf 3244303) (lf 1153055658179723332) (lf 3244303) (lf 3244303))) (node (node (lf 55528894341157) (lf 954842291477528592) (lf 55528894341157) (lf 55528894341157)) (node (lf 17248559289) (lf 8707502788712033533960) (lf 17248559289) (lf 17248559289)) (node (lf 1876131) (lf 9002947939163911618582) (lf 1876131) (lf 1876131)) (lf 3440961))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 155653) (lf 155653)) (node (lf 99517413531813) (lf 123154966773776) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 6789068426640514777096) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1153051257046138902) (lf 1990891) (lf 1990891))) (node (node (lf 1140924421) (lf 3252619) (lf 1140924421) (lf 1140924421)) (node (lf 128104447385737) (lf 810734799580200990) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827885064449117683724) (lf 8707754990291166740488) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478797) (lf 130857453863016) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 96217938911367) (lf 11275624488) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416605737) (lf 105564659515436) (lf 35737416605737) (lf 35737416605737)) (node (lf 16309182611) (lf 81373390077966) (lf 16309182611) (lf 16309182611)) (node (lf 16577781943) (lf 1153052357631524902) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 1135023662652096579) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 123157516910646) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 1153012774004375572) (lf 1810635) (lf 1810635)) (node (lf 3522833) (lf 9002947965552190685254) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3359055) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 7527046286976412385308) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 91268592222216) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 108862791794726) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 918821190637289502) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 1153055654153191432) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598572) (lf 8560036937906308562980) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 44533509398541) (lf 864786796906020910) (lf 44533509398541) (lf 44533509398541)) (node (lf 864788446912544936) (lf 105564793733166) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832804037) (lf 134149948997646) (lf 14832804037) (lf 14832804037)) (node (lf 1711436586065756268) (lf 9076734929752535203888) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 118209782145159) (lf 6715317483540607893520) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543145) (lf 117653516173384) (lf 4362543145) (lf 4362543145)) (node (lf 15101305045) (lf 8707745989688981749780) (lf 15101305045) (lf 15101305045)) (node (lf 3473695) (lf 1153056758496673872) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 105563585773596) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217821735768159698950) (lf 8560027915313891016712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927719) (lf 17181311024) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787531) (lf 774708756574732316) (lf 112709673787531) (lf 112709673787531)) (node (lf 15906218149) (lf 7084360464600666636328) (lf 15906218149) (lf 15906218149)) (node (lf 100949364644900102929432590) (lf 114358605185036) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 8560181053094384680996) (lf 16577896691) (lf 16577896691))) (node (node (lf 114910844559497) (lf 864791194952532022) (lf 114910844559497) (lf 114910844559497)) (node (lf 64324987297813) (lf 123156980039726) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104419007622332438) (lf 1153029266276384782) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249050849) (lf 8560226100085774745656) (lf 17249050849) (lf 17249050849))) (node (node (lf 1286173) (lf 7084324422609508073488) (lf 1286173) (lf 1286173)) (node (lf 1007679) (lf 15033172046) (lf 1007679) (lf 1007679)) (node (lf 1843423) (lf 90170020102166) (lf 1843423) (lf 1843423)) (lf 3391789))) (node (node (node (lf 4764852231) (lf 3309923) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999369) (lf 117658213859356) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 1153018270757289992) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274537) (lf 135253084520516) (lf 7047274537) (lf 7047274537))) (node (node (lf 7527046286980976582788) (lf 783715955963707422) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 91277957943850287122169870) (lf 9298113868637915480104) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396644407632502259728) (lf 7674638245168773726220) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 134706483601589) (lf 8707691956389057855526) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5704491029) (lf 138549404860488) (lf 5704491029) (lf 5704491029)) (node (lf 65424767508519) (lf 1135006070466002996) (lf 65424767508519) (lf 65424767508519)) (node (lf 1753300) (lf 101165002326036) (lf 1753300) (lf 1753300)) (node (lf 3514795) (lf 1153030369411907652) (lf 3514795) (lf 3514795))) (node (node (lf 14899470486) (lf 7527091316375616405520) (lf 14899470486) (lf 14899470486)) (node (lf 4362592287) (lf 76974940848136) (lf 4362592287) (lf 4362592287)) (node (lf 17248821457) (lf 7305703369191469744150) (lf 17248821457) (lf 17248821457)) (lf 3424567)))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 6641602578041397330052) (lf 86871887822876) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 8559955857719852957704) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 107763145932836) (lf 1990819) (lf 1990819))) (node (node (lf 4899282953) (lf 3424633) (lf 4899282953) (lf 4899282953)) (node (lf 128105521160329) (lf 7527091324072197799966) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912724082885) (lf 8707800026287440527368) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792429613) (lf 130857722298476) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 783713206245908618) (lf 819749701120606252) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11215908654132681343016) (lf 11543363628) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 46734814781461) (lf 82472901722126) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986913385) (lf 8707691961886615994416) (lf 7986913385) (lf 7986913385))) (node (node (lf 5838725143) (lf 1135024762163740739) (lf 5838725143) (lf 5838725143)) (node (lf 3825655861) (lf 918839882334961728) (lf 3825655861) (lf 3825655861)) (node (lf 122060556353738) (lf 7674638249566820237332) (lf 122060556353738) (lf 122060556353738)) (node (lf 3424537) (lf 1153049061244076102) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3539279) (lf 872488965) (lf 872488965)) (node (lf 127005338443943) (lf 9297933718055750565916) (lf 127005338443943) (lf 127005338443943)) (node (lf 954875284410613892) (lf 108860778528776) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638241445) (lf 130853024677926) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957888523) (lf 774698305241579536) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403915789) (lf 1008893184392675358) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 7674485122781442850828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413527748780) (lf 7305703376888051138596) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10035389090457605750796) (lf 864790095440904244) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 864788446778294416) (lf 11677532206) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14295802005) (lf 6789140487533087719438) (lf 14295802005) (lf 14295802005)) (node (lf 141304224653533) (lf 9003074054247129382960) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 963870385950048390) (lf 702640711941718032) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719541) (lf 1135024762163740744) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832804045) (lf 1153030366190682132) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 1153056760107286632) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174537) (lf 954848888547246108) (lf 31338833174537) (lf 31338833174537)) (node (lf 126457193447558) (lf 1153011673687425032) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040927463) (lf 127555697705016) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787525) (lf 864780749122306076) (lf 112709673787525) (lf 112709673787525)) (node (lf 1433647) (lf 9297969753449839362088) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 134149814779916) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566579) (lf 1153030367264423972) (lf 8389566579) (lf 8389566579))) (node (node (lf 936845489248256136) (lf 12214362166) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12416622757) (lf 7527136372163099492404) (lf 12416622757) (lf 12416622757)) (node (lf 14430134423) (lf 8781587005880947834894) (lf 14430134423) (lf 14430134423)) (node (lf 3162371) (lf 9076734934150581715000) (lf 3162371) (lf 3162371))) (node (node (lf 1279072873654468628) (lf 6641611572038928285712) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1581229) (lf 138552693194836) (lf 1581229) (lf 1581229)) (node (lf 1826975) (lf 108861718052886) (lf 1826975) (lf 1826975)) (lf 3408175))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402149) (lf 6420223629252828135454) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772262603) (lf 8560117987306438590472) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542568) (lf 129755660517446) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 43433863553039) (lf 89620801503262) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403519221903) (lf 6715398563727063498796) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027423888) (lf 8707691942095406694412) (lf 14027423888) (lf 14027423888)) (node (lf 1135041812513980596) (lf 7674737338654227218470) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99516339626131) (lf 13690830883) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 123157382692916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761939) (lf 127553281785876) (lf 761939) (lf 761939)) (node (lf 3211529) (lf 9002947964452679057476) (lf 3211529) (lf 3211529))) (node (node (lf 319523) (lf 864770298527350800) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 7674476113383164837896) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 9076626829067826954262) (lf 876647) (lf 876647)) (lf 3440955)))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 756690504540028956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 82472499068936) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 129753378816036) (lf 7852597349) (lf 7852597349))) (node (node (lf 756683911430455428) (lf 3219847) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8560118005452542083208) (lf 7527136360068471586846) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130305886871693) (lf 1153035862943596552) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429720636300764741676) (lf 135255903092846) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9346855575561) (lf 963864889196724268) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318524526737) (lf 123156845821996) (lf 97318524526737) (lf 97318524526737)) (node (lf 12544200348022960848916) (lf 96766553096206) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 206716105818168) (lf 1153029268558086192) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 47830836371475) (lf 15033983072) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825655849) (lf 1008911876090347584) (lf 3825655849) (lf 3825655849)) (node (lf 8389402717) (lf 7305739396888977145876) (lf 8389402717) (lf 8389402717)) (node (lf 3391773) (lf 1153055658313941062) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3277139) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 95667980976156) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630279) (lf 130851011411976) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 101166881374256) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143965709) (lf 79170072240144) (lf 42333143965709) (lf 42333143965709)) (node (lf 11068532857727317475340) (lf 117658348077086) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535523106831) (lf 6051207673089068548108) (lf 44535523106831) (lf 44535523106831)) (node (lf 1648378493627318318) (lf 7305739405685070168100) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 97316511015053) (lf 954862082686738484) (lf 97316511015053) (lf 97316511015053)) (node (lf 92487031301390908245950482) (lf 112161863598126) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002017000365523092) (lf 8781388847497343172622) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001711) (lf 7674728341350577111096) (lf 17249001711) (lf 17249001711))) (node (node (lf 3825393673) (lf 6641539514444890226704) (lf 3825393673) (lf 3825393673)) (node (lf 864792845495992488) (lf 1135019264605536332) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1826911) (lf 9076734914359372414996) (lf 1826911) (lf 1826911)) (lf 3326245))) (node (node (node (lf 7231862348606289805445) (lf 3375457) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 7822338307344378200092) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259987013) (lf 8560036922513145774088) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 135252279214136) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049477) (lf 954852741669879836) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026184060943) (lf 92364211814440) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412305) (lf 7231862344203410636812) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389566565) (lf 1153052357497307172) (lf 8389566565) (lf 8389566565))) (node (node (lf 10134659219) (lf 12885450816) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 963869282075738164) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577650887) (lf 1153051256509267982) (lf 16577650887) (lf 16577650887)) (node (lf 3252619) (lf 1153051259327840312) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 6715425569931664982032) (lf 1302559) (lf 1302559)) (node (lf 1482909) (lf 11811553307) (lf 1482909) (lf 1482909)) (node (lf 193520556818524) (lf 130851950936086) (lf 193520556818524) (lf 193520556818524)) (lf 3211569))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 101716168335497) (lf 92369580261406) (lf 101716168335497) (lf 101716168335497)) (node (lf 42336231399437) (lf 7305793433487435923464) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638233256) (lf 17181491270) (lf 15638233256) (lf 15638233256))) (node (node (lf 81605370723237347941498886) (lf 1134996726899245086) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130853696299150) (lf 810742495758942252) (lf 130853696299150) (lf 130853696299150)) (node (lf 1728595) (lf 9002902897670079692812) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 8707800042780114944038) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 117653516173379) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 105565330604086) (lf 135802102669479) (lf 135802102669479)) (node (lf 778323) (lf 17181081620) (lf 778323) (lf 778323)) (node (lf 3195149) (lf 1153049061109858372) (lf 3195149) (lf 3195149))) (node (node (lf 1368227) (lf 9664266256) (lf 1368227) (lf 1368227)) (node (lf 175926223028272) (lf 6051171642093026263048) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925349) (lf 9002902903167637831702) (lf 1925349) (lf 1925349)) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3539273) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 9297915703657241051164) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926090784102505085681668) (lf 8707538817509052563464) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 17181212708) (lf 7315693637) (lf 7315693637))) (node (node (lf 92368641532038) (lf 3441021) (lf 92368641532038) (lf 92368641532038)) (node (lf 1417261) (lf 918821190503039006) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 9003074032256896827400) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127590605) (lf 17181884534) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361898505) (lf 11543273516) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318390276241) (lf 819750794525327406) (lf 97318390276241) (lf 97318390276241)) (node (lf 16443416787) (lf 114358739402766) (lf 16443416787) (lf 16443416787)) (node (lf 1024123) (lf 1153030368069730352) (lf 1024123) (lf 1024123))) (node (node (lf 118209782145171) (lf 16913031292) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543157) (lf 123158187999296) (lf 4362543157) (lf 4362543157)) (node (lf 6241820701) (lf 9076626827968315326484) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 8781713142954398154832) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 9297969746852769595420) (lf 1384489) (lf 1384489)) (node (lf 56630687948871) (lf 6125057697579801018376) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449944167) (lf 127555160834096) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217805837) (lf 9664225296) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686285) (lf 6715398561528040243240) (lf 11879686285) (lf 11879686285)) (node (lf 61028197523471) (lf 96766418878476) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407344877742) (lf 1153022670682914852) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114910844559503) (lf 12080021539) (lf 114910844559503) (lf 114910844559503)) (node (lf 64324987412517) (lf 11677581358) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 7674638246268285353998) (lf 65426780905495) (lf 65426780905495)) (node (lf 17181884654) (lf 7674737348549831868472) (lf 17181884654) (lf 17181884654))) (node (node (lf 153935386165256) (lf 6641584550441164013584) (lf 153935386165256) (lf 153935386165256)) (node (lf 105565532881064) (lf 138552156323916) (lf 105565532881064) (lf 105565532881064)) (node (lf 6376054863) (lf 1153049057888632852) (lf 6376054863) (lf 6376054863)) (lf 3260711))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 57727112224777) (lf 10469621788) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 6789194527430081380360) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 127556503011396) (lf 16577781927) (lf 16577781927))) (node (node (lf 7526974222789667537028) (lf 10940022812) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 61027123585063) (lf 1134999473396187176) (lf 61027123585063) (lf 61027123585063)) (node (lf 53331750363153) (lf 9002758782482003574796) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852433461) (lf 8560081975002093977638) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 589859) (lf 1220629) (lf 1220629)) (node (lf 1098979476296204436) (lf 112162266251316) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798001593970114710) (lf 8559964871516177481748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3350935) (lf 7674737355146901635140) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777399822) (lf 98965710602256) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2072733) (lf 16509788278) (lf 2072733) (lf 2072733)) (node (lf 15101321425) (lf 6493992586751244533782) (lf 15101321425) (lf 15101321425)) (lf 3391797))) (node (node (node (lf 13355901063) (lf 3342703) (lf 13355901063) (lf 13355901063)) (node (lf 97318121808009) (lf 94568603549726) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928820162573) (lf 9002893888271801679880) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 134154378182736) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365063) (lf 810740302842593320) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416622125) (lf 7527091331768779194412) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430150867) (lf 8781587004781436207116) (lf 14430150867) (lf 14430150867)) (node (lf 13798700558169410289718) (lf 1153035864956862502) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 954862087519248530) (lf 138546787237955) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135252279746726) (lf 963870381587415094) (lf 135252279746726) (lf 135252279746726)) (node (lf 679963) (lf 8560027921910960783380) (lf 679963) (lf 679963)) (node (lf 3326223) (lf 1153056757691367492) (lf 3326223) (lf 3326223))) (node (node (lf 88255274414894044227608610) (lf 9664315408) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17248559281) (lf 1152999579059339272) (lf 17248559281) (lf 17248559281)) (node (lf 1925351) (lf 9076734915458884042774) (lf 1925351) (lf 1925351)) (lf 3473729))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 90119) (lf 90119)) (node (lf 95119098552453) (lf 138548129792016) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 7231790284410349322248) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 91270471270436) (lf 1925315) (lf 1925315))) (node (node (lf 40134925950981) (lf 3277175) (lf 40134925950981) (lf 40134925950981)) (node (lf 101716705222793) (lf 98966650126366) (lf 101716705222793) (lf 101716705222793)) (node (lf 100344827939109294114947084) (lf 9002902895471056437256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478765) (lf 134155988795496) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 6420178585566483398790) (lf 1134999476013858856) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941055115281) (lf 963864884029227052) (lf 26941055115281) (lf 26941055115281)) (node (lf 8929188018558074372242) (lf 6051198666989325418510) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577650871) (lf 7305739412282139934768) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691175955) (lf 14362001443) (lf 3691175955) (lf 3691175955)) (node (lf 35737953558581) (lf 138550679928886) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 6789194534027151147028) (lf 1827027) (lf 1827027)) (node (lf 3277077) (lf 9076734941847163109446) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3408207) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 774704903049543708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 96766150443016) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 114360350015526) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624270987) (lf 123158389325859) (lf 13624270987) (lf 13624270987)) (node (lf 26941055082509) (lf 112160789856286) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 1153056753664835592) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 8707610890496253411364) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 44533509398537) (lf 95668451000366) (lf 44533509398537) (lf 44533509398537)) (node (lf 797232803100295312) (lf 918829986596061230) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443482325) (lf 135249460641806) (lf 16443482325) (lf 16443482325)) (node (lf 1711436586065756252) (lf 1153035865627951152) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 819742003734659206) (lf 7084252365015470014480) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543145) (lf 639048) (lf 4362543145) (lf 4362543145)) (node (lf 15101305037) (lf 7674737328758622568468) (lf 15101305037) (lf 15101305037)) (node (lf 3490079) (lf 8781713156148537688168) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3539287) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061863) (lf 9298023790048298139676) (lf 31339370061863) (lf 31339370061863)) (node (lf 127008023044231) (lf 8707601867903835865096) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798663) (lf 107764488110136) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479093899) (lf 783715955829489692) (lf 112710479093899) (lf 112710479093899)) (node (lf 130303739076749) (lf 810740296735686696) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644899552838074382) (lf 127552744914956) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662547) (lf 8707755005684329529380) (lf 16443662547) (lf 16443662547))) (node (node (lf 792713258540826760) (lf 100066497511478) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11363446580124630417428) (lf 138550143057966) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12618104422856248573974) (lf 7674737325460087685134) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249050817) (lf 8707800052675719594040) (lf 17249050817) (lf 17249050817))) (node (node (lf 51129237020685) (lf 774698305979777040) (lf 51129237020685) (lf 51129237020685)) (node (lf 417835) (lf 16912449614) (lf 417835) (lf 417835)) (node (lf 15101321375) (lf 96767089967126) (lf 15101321375) (lf 15101321375)) (lf 3457325))) (node (node (node (lf 2617434119) (lf 3342691) (lf 2617434119) (lf 2617434119)) (node (lf 89464347826477860678582280) (lf 9298122869240100470812) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12101424440460528091144) (lf 7231952413996934955016) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7047028777) (lf 17181474884) (lf 7047028777) (lf 7047028777))) (node (node (lf 1171471) (lf 810737553727979550) (lf 1171471) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 117659019165736) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396644407632368042000) (lf 9002803818478277361676) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104664461525) (lf 1153022670817132582) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5704687637) (lf 138551552344136) (lf 5704687637) (lf 5704687637)) (node (lf 65424633159703) (lf 116560312827956) (lf 65424633159703) (lf 65424633159703)) (node (lf 1835222) (lf 107762072190996) (lf 1835222) (lf 1835222)) (node (lf 3547567) (lf 8560226106682844512324) (lf 3547567) (lf 3547567))) (node (node (lf 14899470478) (lf 100065222246416) (lf 14899470478) (lf 14899470478)) (node (lf 4228309039) (lf 6493884492663606050824) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942032) (lf 7674638250666331865110) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522871)))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1138821) (lf 1138821)) (node (lf 8412526040113757855906) (lf 9297870667660967264284) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 8707529810309797806088) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 108862657576996) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6789194545579406164104) (lf 819741998834958366) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912724082829) (lf 8781587002582412951560) (lf 114912724082829) (lf 114912724082829)) (node (lf 59930162339885) (lf 134156257230956) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 783713206245908614) (lf 864785697394393132) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11215841098488869093392) (lf 116559775957036) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51132995510293) (lf 6051207674188580175886) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986913337) (lf 1153022671488221232) (lf 7986913337) (lf 7986913337))) (node (node (lf 5838659591) (lf 15033172003) (lf 5838659591) (lf 5838659591)) (node (lf 4362543159) (lf 112163071557696) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 8560081965106489327636) (lf 1810525) (lf 1810525)) (node (lf 3490073) (lf 9003074066341757288518) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 1409359877) (lf 1409359877)) (node (lf 100616656707719) (lf 6641611578635998052380) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026932878448541828) (lf 114358336749576) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443613413) (lf 134151559610406) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143932939) (lf 783715955024183312) (lf 42333143932939) (lf 42333143932939)) (node (lf 11068262641749675245580) (lf 10603839518) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854107422429315212) (lf 9002650696090946486284) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 8560081973902582349860) (lf 1957999) (lf 1957999))) (node (node (lf 10035389090457605750792) (lf 864790088998453300) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3691421747) (lf 1135002771931070510) (lf 3691421747) (lf 3691421747)) (node (lf 16443416725) (lf 7231862345302922264590) (lf 16443416725) (lf 16443416725)) (node (lf 17249050861) (lf 1153051258790969392) (lf 17249050861) (lf 17249050861))) (node (node (lf 963870386419851398) (lf 85771570872336) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717107974313) (lf 15033172040) (lf 101717107974313) (lf 101717107974313)) (node (lf 16980353237) (lf 8560226080294565445652) (lf 16980353237) (lf 16980353237)) (node (lf 3227941) (lf 1153052362329145452) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074183301) (lf 3490139) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999399) (lf 10469572636) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575395639430) (lf 6494001586253917896712) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 129754720993336) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293082253) (lf 864776894858919964) (lf 95118293082253) (lf 95118293082253)) (node (lf 34637904994343) (lf 7084369471799921393704) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523155985) (lf 135249326424076) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679253) (lf 8707908128071660404772) (lf 7852679253) (lf 7852679253))) (node (node (lf 936845489248239752) (lf 1135007172595253302) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12416622741) (lf 105565196386356) (lf 12416622741) (lf 12416622741)) (node (lf 14967038151) (lf 1153035863346249742) (lf 14967038151) (lf 14967038151)) (node (lf 3187075) (lf 1153035866164822072) (lf 3187075) (lf 3187075))) (node (node (lf 1279072873654468620) (lf 783705505234534416) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1581213) (lf 123159664394326) (lf 1581213) (lf 1581213)) (node (lf 1843297) (lf 114359276273686) (lf 1843297) (lf 1843297)) (lf 3457327))) (node (node (node (lf 10134560903) (lf 3342697) (lf 10134560903) (lf 10134560903)) (node (lf 101716705222823) (lf 6715371534432717832222) (lf 101716705222823) (lf 101716705222823)) (node (lf 13758980235) (lf 8707691939896383438856) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542568) (lf 130855172161606) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 43433863667727) (lf 86866653634590) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384938639) (lf 783720897994670124) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159329734800) (lf 9002839847275296391180) (lf 123159329734800) (lf 123159329734800)) (node (lf 1135041812513849524) (lf 8560181054193896308774) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 117108525670547) (lf 13691543628) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104703966975552176150) (lf 138550545711156) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761931) (lf 129752305074196) (lf 761931) (lf 761931)) (node (lf 3293449) (lf 9076734940747651481668) (lf 3293449) (lf 3293449))) (node (node (lf 352291) (lf 105562780467216) (lf 352291) (lf 352291)) (node (lf 1441187619047669808) (lf 8559919828922833928200) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843843) (lf 7674728322658879438870) (lf 843843) (lf 843843)) (lf 3473723)))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 7822176177757792567324) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 7231799291609604079624) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 130852890460196) (lf 7047258181) (lf 7047258181))) (node (node (lf 79174032212100) (lf 3375485) (lf 79174032212100) (lf 79174032212100)) (node (lf 8560118009301034123400) (lf 864777995108745246) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 121510062301381) (lf 8707908112678497615880) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639757) (lf 17181818990) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 26939175854093) (lf 1008900885470511148) (lf 26939175854093) (lf 26939175854093)) (node (lf 106114751783081) (lf 138550008840236) (lf 106114751783081) (lf 106114751783081)) (node (lf 12544308438262509879316) (lf 101164599672846) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693418338862825528) (lf 7674737344151785357360) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 47832447049751) (lf 1135030262339436640) (lf 47832447049751) (lf 47832447049751)) (node (lf 466999) (lf 12885540928) (lf 466999) (lf 466999)) (node (lf 6510321693) (lf 7674674278363839266836) (lf 6510321693) (lf 6510321693)) (node (lf 3440925) (lf 1153056757825585222) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 2483134469) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 9297942725255005323292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47834058006599) (lf 134149546344456) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547813) (lf 107763951239216) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217707533) (lf 954842291477438480) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686309) (lf 123155906297886) (lf 11879686309) (lf 11879686309)) (node (lf 61028331806735) (lf 7674521151578461880332) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503516619794991923246) (lf 8560118002699601379364) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 114908697059469) (lf 963869287243235380) (lf 114908697059469) (lf 114908697059469)) (node (lf 1482805) (lf 9298077843139431333934) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1153011674090078222) (lf 1761367) (lf 1761367)) (node (lf 17249001695) (lf 8560172056890246201400) (lf 17249001695) (lf 17249001695))) (node (node (lf 3825377289) (lf 6715326490739862650896) (lf 3825377289) (lf 3825377289)) (node (lf 105565532897460) (lf 116561923440716) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510338135) (lf 1153035863748902932) (lf 6510338135) (lf 6510338135)) (lf 3162407))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (node (lf 57727649128485) (lf 112160655638556) (lf 57727649128485) (lf 57727649128485)) (node (lf 40136939708425) (lf 8707610875103090622472) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 17181376568) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093893) (lf 963859940924637212) (lf 112710479093893) (lf 112710479093893)) (node (lf 25841409253391) (lf 954855485617012776) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395977) (lf 9002749775282748817420) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389566549) (lf 6789194543922755797030) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161191059) (lf 1135012670153392192) (lf 14161191059) (lf 14161191059)) (node (lf 12148056213) (lf 12080185396) (lf 12148056213) (lf 12148056213)) (node (lf 14430036119) (lf 1153052356020912142) (lf 14430036119) (lf 14430036119)) (node (lf 3260675) (lf 9003083065844430651448) (lf 3260675) (lf 3260675))) (node (node (lf 10551816850382935736334) (lf 7084360451406527102992) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2072757) (lf 11812167728) (lf 2072757) (lf 2072757)) (node (lf 1585320401457348688) (lf 135249997512726) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244337))) (node (node (node (lf 11208351879) (lf 3162479) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160359) (lf 6641602572536254922782) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551710733) (lf 7674728314962298044424) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 127557308317776) (lf 7449976939) (lf 7449976939))) (node (node (lf 81605370723245044590043142) (lf 1134993975838007326) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1071953480082833550) (lf 810742496161595436) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5839167571) (lf 1153030365653811212) (lf 5839167571) (lf 5839167571)) (node (lf 7986896983) (lf 8781587019075087368230) (lf 7986896983) (lf 7986896983))) (node (node (lf 117110136283269) (lf 1335374) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669463) (lf 12214403126) (lf 135802102669463) (lf 135802102669463)) (node (lf 778315) (lf 6125057704176870785044) (lf 778315) (lf 778315)) (node (lf 3244301) (lf 1153051260133146692) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 918813494055895056) (lf 1351717) (lf 1351717)) (node (lf 175926222979120) (lf 6493893499862860808200) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990885) (lf 8560226081394077073430) (lf 1990885) (lf 1990885)) (lf 3375425)))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 6641602571436743295004) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 9002686722688942260232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 96768163708966) (lf 7315693605) (lf 7315693605))) (node (node (lf 92368641532036) (lf 3473789) (lf 92368641532036) (lf 92368641532036)) (node (lf 26941055131685) (lf 86866653675550) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 1153051256106614792) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 6494001601647080685604) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44533509398543) (lf 1135001675037114412) (lf 44533509398543) (lf 44533509398543)) (node (lf 106114751766673) (lf 7527091332868290822190) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916693) (lf 127552879132686) (lf 14295916693) (lf 14295916693)) (node (lf 1007731) (lf 8707800048277673082928) (lf 1007731) (lf 1007731))) (node (node (lf 100615985488007) (lf 5829873768000938803216) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825639465) (lf 138551351017536) (lf 3825639465) (lf 3825639465)) (node (lf 8389369933) (lf 7305793440084505690132) (lf 8389369933) (lf 8389369933)) (node (lf 3359007) (lf 9003074071839315427408) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 100066027552796) (lf 26940786663461) (lf 26940786663461)) (node (lf 47834057990151) (lf 6493992579054663139336) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274567) (lf 129754184122416) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000834017446539126980612) (lf 1134986279256612880) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15906250925) (lf 7084333443002902364200) (lf 15906250925) (lf 15906250925)) (node (lf 100949364644900102929465414) (lf 101164465455116) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986913395) (lf 7305793448880598712356) (lf 7986913395) (lf 7986913395))) (node (node (lf 97316510998665) (lf 12080930868) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339638464533) (lf 116559910174766) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672326) (lf 1153018271159943182) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17181884638) (lf 8560181064089500958776) (lf 17181884638) (lf 17181884638))) (node (node (lf 153935386148872) (lf 756683907067609104) (lf 153935386148872) (lf 153935386148872)) (node (lf 516147) (lf 14227767374) (lf 516147) (lf 516147)) (node (lf 6376054815) (lf 9003074038853966594068) (lf 6376054815) (lf 6376054815)) (lf 3309863))) (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061833) (lf 1134992876326469660) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874309) (lf 7305703361494888349704) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 129755526299716) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046280383705464964) (lf 10469531676) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026049777679) (lf 112161460944936) (lf 61026049777679) (lf 61026049777679)) (node (lf 101553310987325458780586000) (lf 1153012773467504652) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 68727329169461) (lf 1153018272770555942) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1946329107) (lf 1335368) (lf 1946329107) (lf 1946329107)) (node (lf 1499191) (lf 9298077846437966217268) (lf 1499191) (lf 1499191)) (node (lf 15101255893) (lf 8707538824106122330132) (lf 15101255893) (lf 15101255893)) (node (lf 3416479) (lf 8560181070686570725444) (lf 3416479) (lf 3416479))) (node (node (lf 86441664369572064459407374) (lf 9297969740255699828752) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1135012671294636188) (lf 828759092217905179) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 17248821471) (lf 7231862349700968775702) (lf 17248821471) (lf 17248821471)) (lf 3424565))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 128104984289445) (lf 8264925058224903012382) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928551661581) (lf 1153029265873731592) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 135253889826896) (lf 16040943819) (lf 16040943819))) (node (node (lf 96216999387271) (lf 864783498371137576) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189365777) (lf 819749695416352812) (lf 26941189365777) (lf 26941189365777)) (node (lf 16309199059) (lf 8707908114877520871436) (lf 16309199059) (lf 16309199059)) (node (lf 16577880279) (lf 8707908129171172032550) (lf 16577880279) (lf 16577880279))) (node (node (lf 954862087049461892) (lf 14228414548) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135252279746710) (lf 12214452278) (lf 135252279746710) (lf 135252279746710)) (node (lf 104576584825608356753915930) (lf 8707601874500905631764) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3408145) (lf 8560226107782356140102) (lf 3408145) (lf 3408145))) (node (node (lf 88255274378863047984037892) (lf 1134986279256702992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197695665) (lf 81372987424776) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990887) (lf 1153035863883120662) (lf 1990887) (lf 1990887)) (lf 3506497))))) (node (node (node (node (node (lf 155659) (lf 3227973) (lf 155659) (lf 155659)) (node (lf 125905692598437) (lf 7084261378811794538524) (lf 125905692598437) (lf 125905692598437)) (node (lf 614467) (lf 7305577260705321746440) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 96768029491236) (lf 1925283) (lf 1925283))) (node (node (lf 2751602697) (lf 3375481) (lf 2751602697) (lf 2751602697)) (node (lf 128105521225897) (lf 9297969747952281223198) (lf 128105521225897) (lf 128105521225897)) (node (lf 100344827939107644646129676) (lf 1153030365385375752) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 59930564993069) (lf 135255500439656) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 711647915559436422) (lf 783720904101576748) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416605713) (lf 11543314476) (lf 35737416605713) (lf 35737416605713)) (node (lf 1744981) (lf 8559955861018387841038) (lf 1744981) (lf 1744981)) (node (lf 135805189939383) (lf 7674674293757002055728) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5838659603) (lf 14362632278) (lf 5838659603) (lf 5838659603)) (node (lf 31339772813353) (lf 105558351347776) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827019) (lf 7231916391796985692180) (lf 1827019) (lf 1827019)) (node (lf 3375385) (lf 1153035867104346182) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 8264916049926136627228) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840311429) (lf 101164197019656) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443580645) (lf 127554489745446) (lf 16443580645) (lf 16443580645))) (node (node (lf 111060205011083) (lf 756694357259911184) (lf 111060205011083) (lf 111060205011083)) (node (lf 59926672416805) (lf 9298077834343338311710) (lf 59926672416805) (lf 59926672416805)) (node (lf 8117504253868195217548) (lf 78074720927756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930401964) (lf 1153012775078117412) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10035244958226898321416) (lf 11678277678) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 864788446912544912) (lf 95662746697774) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832803989) (lf 17181032462) (lf 14832803989) (lf 14832803989)) (node (lf 1711436586065690716) (lf 8707908134668730171440) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 963857191810515078) (lf 702640711539064848) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 532537) (lf 14227767368) (lf 532537) (lf 532537)) (node (lf 16980386013) (lf 8560181044298291658772) (lf 16980386013) (lf 16980386013)) (node (lf 3522847) (lf 1153051262549065832) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 918820090991411228) (lf 26940786663433) (lf 26940786663433)) (node (lf 126458200121538) (lf 8781388844198808289288) (lf 126458200121538) (lf 126458200121538)) (node (lf 7986798631) (lf 108863999754296) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720901) (lf 810737553593761820) (lf 86321394720901) (lf 86321394720901)) (node (lf 15906218125) (lf 7822230227550390878248) (lf 15906218125) (lf 15906218125)) (node (lf 1712209) (lf 129751768203276) (lf 1712209) (lf 1712209)) (node (lf 135256306770130) (lf 8781541981979301953572) (lf 135256306770130) (lf 135256306770130))) (node (node (lf 936828446616682632) (lf 100060793167926) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11363716797751741530148) (lf 7084369478396991160372) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14430134471) (lf 1153030365788028942) (lf 14430134471) (lf 14430134471)) (node (lf 17248821441) (lf 8781587028970692018232) (lf 17248821441) (lf 17248821441))) (node (node (lf 1279038238836817932) (lf 7822194185559232315408) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11585104751532353863706) (lf 117661971955796) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1827031) (lf 101165136543766) (lf 1827031) (lf 1827031)) (lf 3506477))) (node (node (node (lf 4764917767) (lf 3178857) (lf 4764917767) (lf 4764917767)) (node (lf 101716168335525) (lf 123155772080156) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663051) (lf 7305739390291907379208) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 114362497499206) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 25840603766799) (lf 819744752982736926) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524477583) (lf 123156577386536) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085556881) (lf 1153018271025725452) (lf 123709085556881) (lf 123709085556881)) (node (lf 134705544077493) (lf 7674728331454972461094) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46732801187861) (lf 1008918477656555596) (lf 46732801187861) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 9298113875234985246772) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1835220) (lf 108861583835156) (lf 1835220) (lf 1835220)) (node (lf 3383707) (lf 8707800059272789360708) (lf 3383707) (lf 3383707))) (node (node (lf 122056462221454) (lf 864770298124697616) (lf 122056462221454) (lf 122056462221454)) (node (lf 4228309023) (lf 6789032397843495747592) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 7674674279463350894614) (lf 843877) (lf 843877)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 6641584557038233780252) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 8781316786604770230280) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 114360215797796) (lf 1876069) (lf 1876069))) (node (node (lf 92918464454791) (lf 3539321) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560118009301034123428) (lf 7896026205547059920926) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130305886871749) (lf 9002947931467330224136) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 135255768875116) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206178758790) (lf 94568939372588) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11215908654132547092496) (lf 9298113870836938735660) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 64327135043605) (lf 7674521152677973508110) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986815033) (lf 7674728336952530599984) (lf 7986815033) (lf 7986815033))) (node (node (lf 5838921751) (lf 15033720928) (lf 5838921751) (lf 5838921751)) (node (lf 4362543159) (lf 9298077853035035983936) (lf 4362543159) (lf 4362543159)) (node (lf 6510321749) (lf 9002803822876323872788) (lf 6510321749) (lf 6510321749)) (node (lf 3522841) (lf 1153051260267364422) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 6715398554930970476572) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276495052932) (lf 127552476479496) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 135251071254566) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740152582149) (lf 819744752043212816) (lf 24740152582149) (lf 24740152582149)) (node (lf 11068532859376786292772) (lf 1134993975838097438) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854109071898083468) (lf 1152999579327774732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61030076637231) (lf 1153018272636338212) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10035389090457605734408) (lf 98966985834548) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7717953587) (lf 918829986730311726) (lf 7717953587) (lf 7717953587)) (node (lf 121510330671253) (lf 7305649321597894688782) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549869) (lf 1153052358302613552) (lf 16980549869) (lf 16980549869))) (node (node (lf 1543675913) (lf 9297861653864642740240) (lf 1543675913) (lf 1543675913)) (node (lf 106115288719529) (lf 16912449608) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832803997) (lf 8707800032884510294036) (lf 14832803997) (lf 14832803997)) (node (lf 3260709) (lf 1153055660864077932) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 1134992876326420508) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575395639430) (lf 6789149491433807593480) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 130854232637496) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479126669) (lf 89620667285532) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941189316623) (lf 7896071247040891846696) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412361) (lf 17181016076) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679221) (lf 1153049058962374692) (lf 7852679221) (lf 7852679221))) (node (node (lf 1204243) (lf 105564055650368) (lf 1204243) (lf 1204243)) (node (lf 16443187381) (lf 98961281581108) (lf 16443187381) (lf 16443187381)) (node (lf 16577716439) (lf 8707908115977032499214) (lf 16577716439) (lf 16577716439)) (node (lf 3195139) (lf 8707908139066776682552) (lf 3195139) (lf 3195139))) (node (node (lf 10537312397) (lf 95667175669776) (lf 10537312397) (lf 10537312397)) (node (lf 2072769) (lf 138552827412566) (lf 2072769) (lf 2072769)) (node (lf 1585320401457348688) (lf 127553416003606) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506479))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824393) (lf 7084306415907579953182) (lf 97318121824393) (lf 97318121824393)) (node (lf 1053954476615417994) (lf 9002839845076273135624) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 128108541542568) (lf 134153707094086) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81604190059559036492267526) (lf 10940039198) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 96768768655502) (lf 95669054717996) (lf 96768768655502) (lf 96768768655502)) (node (lf 15034097808) (lf 8707745985290935238668) (lf 15034097808) (lf 15034097808)) (node (lf 1103514964915290292) (lf 9002902911963730853926) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136283283) (lf 13690830915) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407757334) (lf 7527136373262611120182) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007709) (lf 134150351650836) (lf 1007709) (lf 1007709)) (node (lf 3326217) (lf 1153035866970128452) (lf 3326217) (lf 3326217))) (node (node (lf 417827) (lf 918813493921644560) (lf 417827) (lf 417827)) (node (lf 1441187619047669808) (lf 8707493781512778776584) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 8560172038198548529174) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506491)))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 7895963154052764991516) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336097181701) (lf 7674521149379438624776) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047258149) (lf 134151425392676) (lf 7047258149) (lf 7047258149))) (node (node (lf 756683911430455428) (lf 3391869) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8560118009301034107016) (lf 8265006123018195828766) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130306155323589) (lf 1153049057083326472) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 135256305746036) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361898509) (lf 1008913530458210348) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318524493969) (lf 810743595270570030) (lf 97318524493969) (lf 97318524493969)) (node (lf 12544308438262509764628) (lf 107761669537806) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 206716105719864) (lf 8560181059691454447664) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 100615985488019) (lf 16912769148) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542185) (lf 116561118134336) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241820749) (lf 8560117993903508357140) (lf 6241820749) (lf 6241820749)) (node (lf 3473693) (lf 8707908152260916215888) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 810733699665920028) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 56630151028807) (lf 135249057988616) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369543845) (lf 108863462883376) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957888517) (lf 1008913528579162128) (lf 24740957888517) (lf 24740957888517)) (node (lf 97318390243469) (lf 138549069316126) (lf 97318390243469) (lf 97318390243469)) (node (lf 43435743043599) (lf 90169349013516) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943791) (lf 8707691955289546227748) (lf 16040943791) (lf 16040943791))) (node (node (lf 97316511015049) (lf 1008905283517022260) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339638579237) (lf 963865983540903982) (lf 31339638579237) (lf 31339638579237)) (node (lf 47834326425623) (lf 7674593210272011567118) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248936159) (lf 9002893914660080746552) (lf 17248936159) (lf 17248936159))) (node (node (lf 153933104447496) (lf 7526983229984559317008) (lf 153933104447496) (lf 153933104447496)) (node (lf 101717040857256) (lf 117661435084876) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510338127) (lf 8707908119275567382548) (lf 6510338127) (lf 6510338127)) (lf 3211559))) (node (node (node (lf 1006706695) (lf 3440993) (lf 1006706695) (lf 1006706695)) (node (lf 31338833158153) (lf 9298077833243826683932) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874311) (lf 9002758780282980319240) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 108864805060676) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552966797) (lf 963856087936163868) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026049810471) (lf 963862685005971496) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388905489) (lf 1153011673955860492) (lf 44535388905489) (lf 44535388905489)) (node (lf 8389566517) (lf 7305703377987562766374) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161207443) (lf 1135012667535679552) (lf 14161207443) (lf 14161207443)) (node (lf 16443154597) (lf 1135006070465953844) (lf 16443154597) (lf 16443154597)) (node (lf 16577650839) (lf 82473304375316) (lf 16577650839) (lf 16577650839)) (node (lf 3293443) (lf 1153055657374416952) (lf 3293443) (lf 3293443))) (node (node (lf 10551960965571011592206) (lf 810727102596153360) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1417373) (lf 16375513115) (lf 1417373) (lf 1417373)) (node (lf 193520556818512) (lf 17181098006) (lf 193520556818512) (lf 193520556818512)) (lf 3277107))) (node (node (node (lf 13355835527) (lf 3244399) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402121) (lf 7527046288075924013086) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162629) (lf 8560172030501967134728) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 129756331606096) (lf 7315742763) (lf 7315742763))) (node (node (lf 87420906365067) (lf 774711505823563816) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450033) (lf 8264952087519248678956) (lf 1450033) (lf 1450033)) (node (lf 7718215763) (lf 8560226075896518934540) (lf 7718215763) (lf 7718215763)) (node (lf 7986798679) (lf 9002947947960004640806) (lf 7986798679) (lf 7986798679))) (node (node (lf 810733704834072708) (lf 639043) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968320663) (lf 918834384776822838) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007711) (lf 6493992585651732906004) (lf 1007711) (lf 1007711)) (node (lf 3162383) (lf 1153052359644790852) (lf 3162383) (lf 3162383))) (node (node (lf 29140078370853) (lf 112159850332176) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953526449) (lf 7674485120582419595272) (lf 12953526449) (lf 12953526449)) (node (lf 1876163) (lf 8707800033984021921814) (lf 1876163) (lf 1876163)) (lf 3408193)))) (node (node (node (node (lf 1335435) (lf 3490125) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952419553314) (lf 6715389547731715719196) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115941660810297348) (lf 1153003977105915912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 101166210285606) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 24741897609229) (lf 10603790366) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 9003083039456151584776) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 6789149506826970382372) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 26939175837705) (lf 810743601377476654) (lf 26939175837705) (lf 26939175837705)) (node (lf 106114751733905) (lf 100067235512366) (lf 106114751733905) (lf 106114751733905)) (node (lf 134704470319301) (lf 129751902421006) (lf 134704470319301) (lf 134704470319301)) (node (lf 2072701) (lf 8781587024572645507120) (lf 2072701) (lf 2072701))) (node (node (lf 118208171532423) (lf 6346382602065745772560) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825639465) (lf 112155421147208) (lf 3825639465) (lf 3825639465)) (node (lf 6241755165) (lf 7674728321559367811092) (lf 6241755165) (lf 6241755165)) (node (lf 3408159) (lf 9076870055333542608976) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174565) (lf 7527136358968959959068) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217785703672605851654) (lf 6789140484234552836104) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 134152230699056) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720907) (lf 734173611149213724) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304007577741) (lf 95668786282536) (lf 130304007577741) (lf 130304007577741)) (node (lf 100948774286038799349235726) (lf 107761535320076) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852679219) (lf 8707745998485074772004) (lf 7852679219) (lf 7852679219))) (node (node (lf 114908697043081) (lf 12080144436) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325255864357) (lf 9298113871936450363438) (lf 64325255864357) (lf 64325255864357)) (node (lf 12617996332616565440534) (lf 7674674275065304383502) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17181819102) (lf 9002902921859335503928) (lf 17181819102) (lf 17181819102))) (node (node (lf 237595) (lf 92368640737296) (lf 237595) (lf 237595)) (node (lf 516139) (lf 1135023662652096590) (lf 516139) (lf 516139)) (node (lf 6375989279) (lf 1153051256911921172) (lf 6375989279) (lf 6375989279)) (lf 3326247))) (node (node (node (lf 1543626759) (lf 3162467) (lf 1543626759) (lf 1543626759)) (node (lf 57728186064937) (lf 116558702215196) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535120437257) (lf 7674638242969750470664) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 130855037943876) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980976582794) (lf 13087506460) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91276186993368266130636814) (lf 11274928168) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12396576851988690042896) (lf 6789194529629104635916) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 112434676543674628493180980) (lf 7674674288259443916838) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1946329093) (lf 589891) (lf 1946329093) (lf 1946329093)) (node (lf 34638441930791) (lf 963869282075787316) (lf 34638441930791) (lf 34638441930791)) (node (lf 15034138836) (lf 90169885884436) (lf 15034138836) (lf 15034138836)) (node (lf 3449251) (lf 8707755023276515573828) (lf 3449251) (lf 3449251))) (node (node (lf 10671538318) (lf 7084369458605781860368) (lf 10671538318) (lf 10671538318)) (node (lf 4362592311) (lf 828759096714264624) (lf 4362592311) (lf 4362592311)) (node (lf 15101305041) (lf 7305649325995941199894) (lf 15101305041) (lf 15101305041)) (lf 3506485))) (node (node (node (lf 1122313) (lf 3539315) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 95668115193886) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114947140) (lf 7674737322161552801800) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130857723322570) (lf 17181573200) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 96217938927759) (lf 92369916067880) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416622121) (lf 100067101294636) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916691) (lf 1153049057351761932) (lf 14295916691) (lf 14295916691)) (node (lf 16577880247) (lf 1153049059096592422) (lf 16577880247) (lf 16577880247))) (node (node (lf 7822230220957683957892) (lf 14227767363) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107986675685179542) (lf 116560447045686) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1827037) (lf 7674593213570546450452) (lf 1827037) (lf 1827037)) (node (lf 3457297) (lf 8707800060372300988486) (lf 3457297) (lf 3457297))) (node (node (lf 88255274414891845003001860) (lf 116557896908816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140750441873584) (lf 6051198663690790535176) (lf 140750441873584) (lf 140750441873584)) (node (lf 1892547) (lf 8707908120375079010326) (lf 1892547) (lf 1892547)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p30618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc43641fd83d200d415581fca1430284084509f814203727edcfdb0b1542760f982398cb608e23f8c3c710021fc23f1c88d0fc5426e05080da8d8f13f4363480d80ba203284cc3630445425e3249095880a10fa849c40500d21102848c05b00d23212440c8791101423e0f986570c1942360868768a117055c2a58504a10b09cc32b806f04691eae04687ab2107224c3b547d591061f52840c5190b1541f6333822120f70434433507791221f42839c67310592036202843f011a203444887688a23144444d8837911a20da28fc40b008a10ba04dc62d0e521a8428f809aa0db192c33542bd809e05e204dc62d0e521a8c15e809a9fdb134c5e0488b874e0e545b947b380121ea4448874a8eeb0e54729475f878e1fd445187e6840307a47fe82008eb70f841f7475391361c4c3a8c75f11151d36201841c8ce722444064419883219cc713823d1c2119ce12a82491c0910667038e3b04863872163c1631ac9026e16387330c5a1ca435086a307ae0a6c23886810586026c1e883cb022205340a486eb0de21d2403585fd0c12141c29685cd0aba113433986bb05960bb43a8874d198632fc20c8cc08e9b1d4c7038e1d04861d323a9c75304aa1d3601a861703d21d340fe8e251c421ecc837875b10151d4e7068d5f210629340b08b548e9b18fc0f58617006a07f43d487ad0e9a1d4c3da87750442001405e4751998a39a471d8e271c22396c743823d03d6191c03480350c4607f47e182208833115c2028615083220143a8882f09c91d760f481fc813711c436483d107961bac37887490bfa1824283852d0aba19cc35d844720e6002c007802900a6026c3ae828f044e0bb40d585fd0c12111c7f6907b20d241dc387906d1ce2115c4f94fed9a2a39247258e331c8e0474259845713e11d7611d807f05960e0c1da827306ba0e040c1875d1cd2389c7088e5b1d0e10140f5864700d2188c2108fed04451d7684081bb0f121d7444b907ca103420420290830c7a42148458cbf024638d2845c615084242264028751210f21a433350858c7a101472c8e250c2a10840f58fed043d420e22b84531cb142067338cc1024638da83ec723140941ce839907d076a089c148838120ff01b404a507d851e0a5c1148094a0e70eec04e907320fa39247258e331c8a117c0928261137941f683d907d036a35aa83ec25d0e1e41b4731845f15b141ee720870f1c7541e60d78d62a0ef373c0d88d6aa0eb06bc6ea5073984e30bc3878c36858f18b439482c70d451c8638d87208e471c6c391507197522a7c0ca8b74a0df100c30a845d08391b1680787ac8a3f1ca4316848f093e1cdc2c586c50a3e1ba2836c70f0e2239f43618e7aa0d70cf430b803903fd41a68348123022a346a834cca7023a330a833c15302f1038e2e5873e81bf037c00680e2a0af415c2e950658b8e1c1439e506383820f9c0c481d8a0c307041f480ed03b5417e1f083f2a0bb1b94370860ca0b71a3c39350598baa415e1f9848990b2216c3fe41818b860602241c4830ada12220c0c7470e7d05ee0bd800f030141560f880430c6a0d4c13f8210813b0274005809aa0a7013c2155051803a005c2e481068e9f00243a8874ea09f19f4237478b8146123406e444f80f6113a2acc88d0f15113e20685590cb2113a826c6290851412e30b81fca063103481850498aa61132823c1f30ca209c411a5045809e05f2821c01d034d41060a981aa88931034224503f89f6162a81ec49709d521d64488874a07740dc43450398c6e0144216480990a2202281bc8930f5540d636187088893155422450338c9e40a2818c55508990d66026835902f940be2a98708a05b1d6c3d9502b881a1122814c40d0895408e32a865d05e1406e20690228ecb1e9c2ea876510b91e7680d879ca04f12fc3d1c7610f45409611c86570cb61d02811c65d0895408632d8236a03f07cc11c501d82a6069280dc8a310a540660b9816d004d405e206844ea02b400c2ea5013881a19742275011900e403e4418774a01b1d145c6500b97721d0c5dd48239146208a3c2c8790f0921ce4418872a0131694253500791262012802c65d046d20ee451883a90531e4c42a47618ec220a23e1c8990f85400e7df88549087216c42150018ebe20fa7ffc7e3111a209a7fec80910a21ec27fdc7dd111a1e527fcc805112621a27fbc6790d453fd63ee888d11353fce32686688ce7189c37585fd0cd119c633885f10ce53fc63cc889e9fdf3efc7f24fed8f6a22444014feb93e60c1c5834fe988da162a7e4c71b1f913f9e03981069fcb1c6c2d08fe38dae1c927f0cfcd07e13f7e3fb879391321e4a3c0cfcd07dd1d8e3b187809fbb040c0f24fdb82ae078a3edc8990fb53f6620784110b153f5e27a85149fab13d42a04fd3837e16840e54fd186ea1d027e7c71b07361b5c1f787231f9b3efc3fb47678ece20ec2a04fcb83a20f4c0be4fc98b421c927e3c6270cd13f16319842e9f871ea4086c8910f69042e085801502191ffe3b287fe90bf1d3442f85ee8f9b21f43e647c991461f227e0c153004d3efe44c88969f7b1fd47ddc8a30f391e9642d87a49f7317bc433889110bd3ede1f081bf05f60fcc05887fd039a1e663b187989f6b06fc05881cd0efb04ac3c988990ef93ece2db85d49f6306fc2ca81ca8bb307042dc83e303b1175e2ec85690bad) (ReplayFast.packedGroup 6 0x192c8af485b80b643ea42cc6252201214620290d4909f01a48a1484b83d2412a423c71b20b5072e0df81ca83ab07040ea41db8382076a0fdc1e903f507fe0f481fe839b06fc0e641c7837e071a0e4c1bf0391106e201841a8843100c21041dd838207720ecc1c103b1075e0e081d6844b07ac112421d83d60872220c405088108860f58220843f07ac10f48018e363f8a392c71b0e49110e20284428e4f1c6c39347e590021f923d3c8010f4d1e6e400879a8f1f20043c7478390021e0a40fc85b10b11fce42d881e8f1b216c3c647598fe61d623bdc7f30ef51dbe3f9876e8eaf21443ab481390a2204a40ec87d1039206643e88188f8321f43e0477f90fa1dfa3eec88d0fb91fa644c87e88faf22643eb47e191461f8227cc87909f11d5643c8754906721e44424831910620c23b9c8930ee51d2e448874a8d8321fc36045ef90ca17ba3f6c8630bdd15f6427857c8fd7212c2be47e9908e15f227cc83309f10f1e3f583c68fb31fb41e347d78fd20f1a199c7d906651d563eb833280131d54004474b8e9600223abc75700111d663ac8008a1bf1ca431690dea33b180c351519b8c9201a42599094a3331954223514780c6451a87fc06921fd1136206844ca1871034861489783e2225a842c1f3210907f630e81fca1171044845509780d2425a85bc5c3216d413e207904ea0c316fc830506b84b241aa829c40b20a5112603d8448a09b102c826503180f640c211ac1f3046908ce0f9823288df103c237421383e2084a108c1f1042108360f8820c841f07c4107423183e608c2215c40b085510c620584308a0b1044282420b83e2082a216c40b085910a6205842886ef01e41bb512780ea449a81cc40b2071465e03180691a51465624c842ca32709bc09b8096a32301b4224518f850a04f4049484d81ee009a3f7c57d078e1fbc426518d826e43da286c2490a19462e03891898caa40a28c3c40d0aa611328c2c6790d41460e8779094a24718bc89151818b8a15923f7c85b0fdd45fe19a817ca21b01bc139910c8f7f1fcc3df5131850a0ff41dd5119849a44c283ec46d0955107601b80b5083914360f5850c900b18b488c450d85a241f2285d07b0ccd10fe02290d2883f00ec20287b70f7e224c3f98805102a107420f8441087e143428585bb08d220fe2be883f0a814086006810886ef07cc1bb9020a1c7438c333517d8e9e203a355c5b10d5544360f9910ca1831964860517b84da40128bccfdf07d945de03d90128a5f01f480945218a5e14828bac1eb05ba08828b9c403083d088e0f58222a26307ac31f9130a2e31854333516f84da0dc41dc516d8226023211cc07903e60ddc11c500583e64012870c1eb21c145ae2958562909315f441fc83f111a2122802c371200945a603b9016a2cf185431d8666a2cb047c046510d8cb64432851d0a30edd458e11d8670a2c31efc2f787f310c944ae03d912a8a3b14742c5515f851219b28aec64f08971034038844a8d6b19d435a4871912621c23bbc8910eed21de4418876a2b70aa430d847d22591ed63da830ca2b30a243385157808202628aac5290ac5454e3149102a2a3170c2f251038a56440a3f3c8a30fce0f1a8a7c64f035943ee0f5824721f5453606b8178a27312ec89c9146a2971aec3018708a293189488751478c8212ec84a51458c061aea8a1c36121fd45060208094a27f14b42b3513d851619c2217c40b085d44ee84a913981e61de440851378b5e074289ac5f30d7541de01f80988f6b41dc3da51338ca209dc889513186c2088a891c40b0096448a897c55706ea06a284cc1eb213144b633a8692a257193c818512989fe162a893c2e7208d44961658108a1d743ac4095123894610b2890c4a10922162a824c40d0c9a412288fc5c70e7d4476328866aa237193c3354861912621842f751198e5e1a8288bc64d0cd508de0f98236a22b193c889c6290cdd44460f5805b2133191c84c510f8cf21a92886c373046d442e2018031083d442633c86baa207102c8815107a1ba1a82841d083100944160f5864706ca088a881c04f085d4406138866aa1ff07ac3248222a1fb172c39e50fb859e088287cc2e9208d43de142809ca1eb219c33350f38b96078a878c00b003618cc294842e90db1dbc3f9886d0ccd43be803880ea1db1c243298180a1d721443de50e9857e128c06e50e78aa243962a5858aa1c719cc43350e185a2088286fc6a321bb180c37450db80fa406a86cc6330a52147a7e2c40b1f89435e1b290c6a1ab191429d84408edb21443b650d380da0262226c65900e21132868c03f0262427a835c1e920d5431e0f590c6a19f07ac167822101de43363dc877991061de2865c00f00160692864c00b034d431e31f80650445111e2068446a18b0a2c04e50c380ee112a802c07d200943062a98446835b18a433441a9835a005c0d450bfa17e430470882571c95430612d82631c1142fe6178c2704b2308285ece991c360d0c6b950bb97fa30d41a18c20a17307c4024820a8de3054c0bb46ed8de217d437646ab803a03147e546a78d5617cc35350b78e861cfa85ac71b0b3a02d482d868f056242ce44e87c590fa1f12858c1d102a63f2a857c29905c5225e31b82128a4314842c547cb85c6225c44c87caa15b028406c50ab8d861baa854c6c30c661baa853c5c503c942960a981a6a147)) (q (ReplayFast.packedGroup 6 0x2328f8c48b092a47be2a685470b1545de2aa9176a3db0b7425751eb8a56414a8f4c63710f929c631d84b114e1479e311874d0eba11c414d909ea3cb18a443e4531809e14c243ec04b10f91fae242881d0fd5438632190e086a30a04315821186a208428f0c33f23c1478e311874ca3c318840ff4d2b8c4634aa8efc64100560484258880c8cff11ac33f51dd82760c928edc64f218547663218220a3af190c02d811b05ba02348ead08d0441474e09d8108a3a30ad41a5820a8cbb197411a51cf80de02628e6c4570ccd472e0308fc323294226844874ca39301ac09880a12149471e03581310129471601a82a50eb9470e01d833d03fd4706021828321a546fe0328361044546f62f184eea37718d410851b981a212a28dbc80b205a07fa8dac0690c9243828d9c043059146c6311875d1ffa45ca8d7d0871095468e10883d1041d468631b8210a33f050c04e51978c6e083a8c9c06d012545fe30b9087a06e421a8bec0450131449623884eaa233011404b5101807a185c3338869200e40dc3a6875d08e20a6c86850f9807a45cc0ff850722fd2e8e31f8ba2a02311e46599011017912be31f824f044112a62548583095d138e08690a521fe0074271504b8c9201a416884b1209542963248069021a4494110506f85da195c80f484d82a6213485248a385da228a682cd051965140e2818158905f18f44348867200e19cc83784cd21291476293851c89bf00dc23c84de8bcf174c3f4885489bf137c417882d200e19cc2f350e382a64112839c5fb0d41404e32591089bc311dc8374ddfa12e41cc26e4b7b85960a6c1924aa9955206245bd4ddb8b4e1cc26ecc7931f6135de03291189a6701848804ba3913246aa538d0e32129224e2e581e489c70d740d540f19a2203c40378d7709c6224c13b809d013200fc8098e0f0292370c87c8d3314e1224e70784e31aee03c4449806f20262e8c7064d0d82de0562659c0372341224e037901311260264022803f1965224e6f0806f2026377c31e806309664254408883104de376c08e889281e303c46884ba39c1e12cc5384ad78c3e45ca078ce0f1aee03c43388d2f15ae12cc8cf4ad79a5e3832538cba30316077c54e4779831e1102078c0f109c634346bb87790aca3aac54f477983162ea2078ce0f09c635dc69880f11bb22b5c20c877881e334c4707917d01e11de60ef8a7081e338147078d771a622b5c04e8111232604f4706805f233620443bc80f11aee062c5d140f181e2027c65b519389c6370a56bcd311aee2b5c707917d0476464a6eccddf0966376256bcd311aee138c70782850476370c70684b31c0a40947044a7195ae062c5385195859e08828c1c277013146060228ec78c5210b26bbcec70ce235da763ce0f09c634c47638d76a2fb12cc7064ec79b860a2c76391531c1206c46af515f8b0e17926bbcd311aee383a87dc2cf20b503d608e80f49bb337640308ddf1bc2376c124915ea0f712cc569502586c2469a7fcc0a301b53b1e70584511c193b168128eb51d3e09247544ebd8b6207422f4c8070bd21d3275cc5cb03c13776137806f1fc532ce6598de11bbe377431e84b300c600dc8c191a09d6720c44034eb184ee19b2755c5c503c134ce25a84b31d8d14c62988fc49a6301c48154d2f80e22232696c7570f7934ae23c874c8bcf1d342f3909489c701b4271800f034e46040f24d2990d245c2682cff922e1226683d917089c72264271867105163822271d0d300da383c44c902b1a52025475c814909c634141398d2b09663aca682c23b2056383c69784b31a6634c431e85650ac6141c75890fb1a5a3aac6824eb18ac6168c28c8eb10b16177469a4eb1814612448274eaba2e2185401d88691d43401c8b94d2f9d8634bc7508eab0c7e46ac08688670cce45c43088ebd22463b12271c06d205602540888eb90476138c1398d2b1d6a3acc031863d212a2044339883110ce137c333917108e2183c2168eb089c708ec815917d1122138a8bec89123453ae611d806d20560a141378d2b1d663a7c25991a706ba02540d5814f02a63ae2694c06d232a383a271c4e31a5e45f469444e389c620b40868673232e3b0c84b8ea2a32f46ac7509197235b18f484a51ab80c20b3c31f8220a3473a74755917da19a425a75cc28504de04f418b8d2b1af23a7c66881eb00c2027c01991a31d7246a4759840522fa425a8d4c655202d468e16e8b2aa19b41cc27140f580c20b3c11090cd01e922660368e0f205622648d190d2a34f425c8d2d0eb21fd468e1c18e0f1a223834259919f08a2382c86c915306b6385c6af834116c1467e11d828904ee464a44cc06d2056467c44c8094a34311e483748998222344470684b31131467e0369195a05635da8c9cd111c1a3814703918f80c6457e32482cf2097412c84b51438c5e10b244ccd111c223834031863d113135de70884571c1935d605f80269a0b465c6bb8d051aea44068cd8649059e412a87dd0a7214943563a383fea19f16a40e84d33896612c4699505b81e64334110504b902a1efc1105025a04a3ab41228ea2a04b093412f8e9c9fc70ba4451c6570469226684a88111062224e27188918b9a1592446c64f202d22162ca85d291070184867450d8c7e143220ec4030839026e33c809a90ff07cc812487d8816465243cc0752325219601f918e90c7) (ReplayFast.packedGroup 6 0x47ca975c5a10e4d4ba68fd92e7a57a0c328efc45923bd1ed616887b521c14b9632a91089ffb00f43118ffd243543ee03090faa58f18bc02292c69ffb3ff43a6517fa2fe47ea971c2470c922032970c4b11615106e841841aa5bf19343a052dd939e27b496dc2fb13914b66320880ca1db189487686a48d8b1b1405e52d79f860882967c62f259d4b5624b92d38a5210a28fbc05d23ed4b46034850ca277018c89d51fb84aa47ea967c497221d4b3602e8440a11f19e484752cb8bf61a92964c62f258f125c2164eb18ca23ac288ec62922394b1604f811501794b0e02e861104c2116c31e886ca583178c27452bf8c9606b295ed0370fa54aee2dc9294a57305743ab52b787c60fc28d7c255235d4ad60c581d6841b0d4c10652b3817607323f1c7e30ff14ac633e858aa55f07cc17745af8b5e02942c552ad8b2a487a955c199033e009a7dcc55b09f6159a346c68d0d0e3ee2954c5c90342078a377c5fd0be21bba953c5951ef94a9625f92a38ec22102950c19d03bd4a7e2ca8f7d1052174a94ec4d30b6e16547be88290ba94a6e3ce85d6a533175c09592978f06217294ac1db25271e742e94f7d816207327b2cf65191211547be4fb99f72199a948c67b08dd49ce0478317029549162ce922f24e508a611492449d4b3114766824f1d4940562e3873c908f164480a8846a47f11a491f523d873648f2947c5a70b861d0c2f2528d819e0742945c6f30e814a263e482de8467196c11952878b262002942c29905fa42d2941c50102b14a0603a8230a4ff02ec1585265a4ca226a93ec631041d1d4e3a98fc8a4f70da48a8c74722a149e617187a50f9d49de9398ff1039149d611382f08f8f1f1c3cc81c8a4e71a3c2ce8720a4e31674423429d878a0a741a3526f87de0ef41a4526d88d21212935c5c10bc949a60fa8290a4cf170c3a05265906e1452931c7570fd9498645087f2a4bf03240608026a4bb161c255525b894e4966317842ea4af1e043925255865a1b7492052538b32435638990d50e4949467e68726a49f1624255524d865a4902925c6570465492627f8158a48f090476d524581fa0bba41cc79b1071223e3ff888ea4873efc39241dd8b7e03b40ee524186921f7444d8724a47b1b6c389523588d21302918c06b021d489e2cc88008f471e8c26052238cb2111a1b4c3cb06d1487e0b081caa1db17ec3344ff59fea0d22795cfbf10012b7e2cc86d50e491fce36a8fc886d30f241b447df967a105459544fd8d1e29a21b4c3cf06d1120e28d858a88ff10d42a243c7831e0daa1b4c36909ce1a9c56f84c70b861d1c39e83cd078e2e945be8bb114b6488c5b08bc50d1e120c5de85a30aba11fc876846709fa162a241c4150fbe48f424147df8b2e02ec0b381c8878f0f341b48adf09ce1fcc5bc8a5516b62eec19681bf0b420e2c38d86d71e561f7c3ee879911361c840b081c905460f1c1f383e5154a2ccc7ffc0ff214d3cae0b083488fe70f341b48adf098e11a47ff8f2b170a28f42ce868f0dae02ec24287f30e413ffe2348a3916da167c9184f2b88d20f340c086ad06d2139c3538adf098e11fc5d78a690b3e02ec0b081c90f221e5c411881d090210545e5855d179e10d42dd84bc88ff1a3c2ce832d0b861d1c39e81810ca60e2c36b8721113622743ee881d06920d1c242847f02b60a940fb80a90176433c5268a19082a0c7c52f8f2b0aba40d21b4cadf09ce2c2457f8b1515f216741968369063e1d1c1ff8383079a28a436b8161069248d43ef43878ca208ca1b4cadf15fe1d1c57c8ab9070e0cb40c085c30e7a1ab43798369076f0edc1ff436989ce2c24585846915be2bfc263813b0632429c5778a7b07d2085c2df922706d23ffc26050d58ea2226a56fc4e715be43541e485e307fe0f341e783af243d48fe242923d903a1e5a91dca730cca2a7a910c0430131487e744921f24411fce3f9889ea473226c3a88718a43f487c2ce92390cca2b2491b8a18a4732d5452692379002058444f92358f32072a910d221175d48ce237858aa4631a3c42380bb245f227440e8484a45b1e4c3c4522b8a5a1bb2910c66515d1082e026820aa1ab2b7c91090d4a453089c1775221875e19c256fc4e70276050c18e8141063e429c56f8a9f14e619c453d83cd14162a9405d866501162fb256fc74715bd487e5d0866515b92b7e0a08319063e0c7409d84e72452349c56f921f244148a618f8670a44f2bbc0768b0aa44b18ac106522396162ec405d8a5aa4430f341e786a7244603b45998aef146648845a252238d4e2c2c5d88a5b178a488605d868f19f92b7e56f80ed157d487e90f80ed0cca2e9290fc6651655487603d902aa437188c8e252198086083a90bc25123893f060398fc0a42b192411052138dde48461ea86e8a41f471408f87aaa0df01d483743598a5a0d62906c617005e1dac3b49037021a212c0ff84af05321f6631f805b095e088c19683e505c61f343ec520b8c7e482630b8666a40f170c39e520580ee462256bc50f15ad228e03a88a2a28b17f48a244a18096128421651f58c6e47d21a8c04d06a143e631190f8a40717240f252018c6e01448d151ff80f20dc411b51fd809610aa8fdc617238947e6051904ea3ef18f422d802f0c2e21b28eec2e723b945b6015805722d940161339004a3eb014421751f3805618ec090886d90da))) (q (q (ReplayFast.packedGroup 6 0x1e0c0975263856242ce859872084370f245cd421984360864931540985320ab22bcc5bb104620ec26085790a81501e7e683f2a80b3f347e445178b36145aa01c47723c5145e0b18516a7db058c9f653e98b9206840f353a9a7520ab29afc2591db54b7e6278c3b04b2314a923d3e9184e387c1278e4aa45b192c96f4fdf9fbe0fc28c9d22d03793ab69af8b9a9d3b01048c94c3d987a3ab49238c60987b30f4127825b1d394cee2cd933aa803090c70f53ff80d601bc1774eaf98c63b741208eae987b30f41218c4ca7fb004c0128178a7f7005411853f984ba09841238ee0a7ef114c63f53f598b2318c1248c96a7e702240dd537180da4dc29dcc5a127714fc62e58ca983c601cc0f24bf597ea32a40908d3a97cb2fd45f2811718bd445e8369116a7df00fc04a53d1a7a2316232dc65b00ea08d29f6cfd324c31e6c93053eba7d6095c1258e04a7d7308c11f8c20a7d34fa4126824b185d4fa6713826318454f9e3f08790a7cb096470253e38a0a4ac29f0c06d03554f7e020835aa7bb060c0f353db83420df29ecc18906d54f5e04481bca7ab167423d8726a7a7002c11853d19896090c64b53cf89a204b29e6c3df071a0fc29e5c19f03c14f263a48e42a78f0ba41bd53c58e9239529c8c5cb27214f0e3828740a7834e7499453bf816232ea96bc06525ad4ef61f19368a7771e4c18393b0a66b172c99a82eb03c94ee639393b79fe24cb292ec18306f915fe2bf925c8ec71d8c0965385a70a0fca9dac06b012d4ece2688e38a7631fdc1f953af8de643f29d6c0e511254e261f481da8207040c9c453ab8e9243f2929c6d524a52e4e0748b92a7531f143cb53a78d921c929d2c1e501424de29d1c07904694a261f0905f05324a243fa53a1824206ea0b8c1091d7105ae0b58171004d4e7e374835aa73b3f7c1f9539b9f7a0fca9ccc3e3074e4bb499853979f7a076a936c59d0d1e49b253ec3e107c629f29cad2ab03c54e4e2369378a72321fc03a8892a71f3eec8308bc2a71b17c489a514d808e45329c5c10d043d4e260808026a6b7078c7ed81aaa6b34d6c3a49358922f245448b860ca70f06e43c6c78d0ff94dae4c9898f0c194d6e9b58b6aa4f341841f492788e071c0c9ad47638ec61ff27e8c5cb1fa2078a9c2c7f71f7e2b7a9c1c30726424e067ef83f4a16b0c1c85a5069a0d232ec71c81171a254dfe0908cbaa6fb17d42f8870895572aac6934b3980f221fa555caab167203a453e4aab81ce03ac555537ba5da418a9bcc1e303ca4dde0398108a6eb3ef41f64431809610c29b9c01d03554dae9b58b9aa6e301ac75c536f80de08c29b6c3271c854dae1c183d126ce0fd43fb879316264c841e98a66a6d303a42df81daa6cf0c1c5895365a1fa4bf407153638b961d029b0c6b90c194d7e1848ae6a6bb0c0482f535b8dfe18329acc3a71ca949b605a84cd24d94d5e1ef8fe0a6ab1ffc1f8535386ea078a9a8c1ff1f86088a9a7c3e303b54d3607281e4a6971adc33f50b5a4e242d445083bf0ffe0fca9a4c1950b7a0762252c58909494c862d08f7ca63f1ab4170520f84a6483a417c451105d137e22884dea3a3099c8e852f188ae4c7a0c8c06103214b6e31f92f0a4170954905513980c644e2538c45714e1473631e91cc9a0b11746824ba388ba2e8a355c00d0d554ad63109320a4e70c0496d509580ba425290ac0fd24e547de2de92b4a3db096c8fb51b180b647b2695c0351a55465601e91b0a1d3012c874471d80c2465227cc40909f10cce0f783328d831c74360475583de1d5282dc07120b5478e01e91e28c6b01a490a4229862e08a2106c63504192b5e01d8ad6a68f09e48e851ab849246aa860c40d2181214603388508d6b12ec32082d30d69084e3188212a32f01448cb489780a2225a959c59f25654d162cf917925654d0e2cf83f11fbe4aca9a0c5950ba64cfe41492ac845b08b40358290a67b166499dc16303954ce61138378a66f0c1c1f653298b3e4ca299ac74901c522162da8884a6670e9c1fa53318b7a062c0ec532f81ca076a996c5a10399427603a909ca657013c2909258a65302cc0e6532796562e2418089f2a11f01bc1378096893f010c13d927c842701241628212891f123c24f858a86df18b4847436d86de0ef41b652a58b7613d4952853e895f016c25750f9a00e40dc87c5325807a188c8b9532380da4102883c62d220d4c861a181fea63f01a4538531d801640a298dd0f120514b5631792d48a17142c11053198536212a98bc073021d46de311803d15ae0d0c8db5315807a188c8f1917308e2141c8835313807a188c3ae53098c824c2296cc4b125b14c2608c9308a387188c8e153118c9e1894334530f82320232986c16503fd4c2e30a874c90b7192442d530989762032983c4972071083e024820ea22f445c3a05305821e051a981c70507014c0632b82e922114bfe32b9108841f18c4162820e90b3194442c52fd8ca61aea93ec2b924f919b6140911a84fb18ac13e866ca5a718cc96952fb9f861d7284ac45521294be61438670a0b704fc3d5c03f012d1dde311803d0f561d722f6c2410119064616e8643096a416a077c1eb0eee0434110821d01de17b40c8874aa5ef044408552f58016043a759ceb30e994bce12790c6a5e318441278666a5df01d408752ed9f7a0fc232ec07d0cb947ce231861704b6) (ReplayFast.packedGroup 6 0x93c3ec520d849e4832271c07309c5479e01e91e681df017c07753158c5a4c52426c0731099525e7ef81cca92b3fc4938549387c64cc29c4c0e727112fae5f28119022a04745f54be1824a048c5f0479d8f3a1752a35c5b90f221e4c7dd885503b604742ea4431894610c2751cea328d62fc40928d1aa92331942298c669e7b3cd422a8f3c8b1316242c19489a91214caa0cc5d709120fd29fcc47d198543760aa8178949f164c2ca8a4e9a1b13fc6864c4d811606ea122c245189933e6a0c909e98c30a9c1528cf898a718b486e86a894a716542c8858f14a5313e181934484bf3b6c6304245a7f20914124825f189d09169fc8c53048a31aaa47c1f103e60a4a11cc23903c5522681c835a80a7082402948ada91222b417d88a8a9130c1c18089068197032c0134abd87d22af290cc631243152160d48158a8f30f8c1f9546b9d46046408e8c2ca80339d473d87111c91295e2c985950b22295a371c6e30d8d1496a008e08820b0034005810489071494241545fa6c6113c0f154378b2616542c78a6096632b7c598528985f64a2296fce0905563932949c71b0fd129b63178428886318bc218439387260e941c78a6c8dff1bfc1bd4ca7994e4a4c661811318594a4e08b811b17c53ad60388043012d1e763ce81d8994f346c653812117e13a8e68994371c713a7e2dc929303b1310e3818740987f16d42e9425784ae310c61f824304b64b7a621c25704c6093496f4c3f987e093c74f425798863a8c11f825725bd3a8e770824118d5310e75a8ea30496310a9bfc55703c53b6e76d8cc3023e30b276dc123024a2f8a630ce3926fe3092626cc611daa3b6c1318c4c98c3517c630824d18b5517e127824b1e1114162fe8504a85308fc7034b8f8b2616445c754219f76418aa03c07102954e767e683f4a6e717f42f886e8a6cf501c39252f79fc22b7a94ac5b907c62a262ea879d03b529be050803f01b90e4e5378393151149162dc83e3252942a640f85d68ec71d8c1fa5035802a4dca7fdc68f248907561f481c103a93ab69ce92b29d330fa49984aaba852200254bc7931f7e4cb497580a928bd0ce636d8ffa85ab062ca06933083ab3eec3f087e703aa0b541b3421ba8725214a44821b1d5a0ce45cd8ab516d62f0c1cb83e326ea4da219ccae70437086ca4493670671086e721833907b6086c74c8aab062a1cec175903507065084a428a969d33086c97b8aab062a0ed41888285050e09e4136823b06ba0dd46eb8e311872386c744946b218e00bc30b84710f6e401c81b81ff21523a6436b8bd0a1531bb485485070842399297bc21b206b2aac18a94788d871b0c37585f120692aae97b94851555508608884ef28414bdea4292f6a84350846a6548586720f34a42936787ae4d9aa42ce4306720f5ca42548d876a3952a3cd4791ca95216a4481112909522e1ba83b4a9130f3419c5413801a504aa34c00d0016041a54bd469152d44d63259134a90f008c00c81a70701521636c8326a8f351e45cd54839f9a1d6a3e5c2990f954e562e49394a903093c76e547f82c635caa3ec32d1ff551ee16e8edca8f30e6c5b554778fea0fca8b0c1eb22c2087aa3ad43327dd51ce2c39392a8e30a643eb53d9865a0e249ec546f8fb60d22a36c00d003a05f219dc7c30fae0cec157546b8d4e3a44a15cbd128562c4aa34cab517860f8c9769368a88b0f643a447e3a88a1f8c1b64339867251a41ec8bd0a55f007c00c92aea8d350e45b5923714cd3fee7fd9446a8cf007c00c8104a70f4e1c1fa546582c206e2a31c01d002e04221b5c38906d551862d5858b092214caa2fc681059150fe0b0943f243d0d1e1968346a8bb0c4493a545b9f321c447d054598dba16640b29240a7830c049e0545787323f7c90f545583e207cc14744c188d213342604ffb82ce3feaa29c03f01b50ce619c8b129a5b1b6472143398672299a5c9c4051a590ce619c943917262dac9b380b128a30e6c1fa93538fee1e4ca274b9386722e6a54bcb93152d47de07491f68db3038c17588928d9f1b3c36c85ee944f4d8c9a983b486730f3c51342ad86720ab2696c0691a5a18d20ebc1d703064ce24b4c9690f29513e0b081c69fdf3fbc3fb944d87360fc257bc2eb064d289e5e88a67144e4c843cd88a11fca5132513d439144e2bdc91bc5a1246d5136a1c8b6aa89718ac16454498b42487aa23c59b02ce072aa22c3df07e1510e0208176a6930f9c9a454418f26072a8d0c051234150fe3ca87dd06893fee7fd8348a87b003c00b8092a87701248dd543987aa086aa00d4011c9550de08d8c24a6c31adc9b05435801605e2a19c01500160372847c03f211d04b6044812ca6b316ac25685890a65086e5e8833507924d6410d5421a8422f0aa18c4ef1c9150be1838e328f1b0fc43c681baa85b093462c542b8d1e2ee2a14c56b0a81509e1ef83eca84b0a8439154238c56189c1ad5367a6ce2e6a301c6030bf61c22a10c4d117593aa62e3874099bf3c2c75482ab19bd4abe08392aea83f18c4351541d8bf61a8a0cec19d032e009aa0dc3e726d15066023804906b540fe2d5903ea82f003404a5415985e308c1218c20a827002c0844bf58b964de25f2cbe517ea044c08d8ce2a7bb03949ee5411a6e202521e3c6f9078d503e280858aa63f085498f540d8f4225a62ac81b892cf259c4b48026a817)) (q (ReplayFast.packedGroup 6 0x3cbaa89ce2f1d260b7469253758e8a1cfa9afc3ab06f93b869e8824104b63bfa762cec526be094412a823d1dc14d7e9ba823f26bd541e6608e0d055639aaa82c4b31a414fe615582a51e3931ce22b846318e549962cc84f502ca4992424c8491fa94dd676a82431e11266e9ba949292cf543c95648df81fe0792208c47908ee331a009c3cf079a237c009899a881f39649fc8e768817103c20584110a3a120c4b354d385520732a62c0ff11255246a498fbd256d4ff61cc8780a7ef1654a62440d88161034732535588b631d299fc3a30a49464e99d816323254b1624483f09e57132c2ea45cf8b9e3cac42a4fb58b2a3ed22e8d33f0ba14ae62d585329e7b0a0c3374839a88e20e428a4d659aca3cf4635524187361b5c400924111420ef49aa528d8dd61b5c71f5279853203b493c4ff19f9a4ada7ecc88f0e313cc635d93629c7716c49464d65a922116c2308f3092cf16b429949399c8e309c22d8e4a916f115461747818f02489a452c4cb108d10362068e7312ce114c744487b8982208c3c8477ba7d652d239ac49d0d4903ce04f887b0ef603ca350c61d29a5182615393128c0b0a9ca6b45ff8c8646fa2fbc5c70b15080601e820088031b5474640258026237c2d4950480272584009801b9fb2006a010c5e10b15006e7f8950280272584206840b27ee259c2fb8e571cb2396c22d8c290bfe00842eb88550f263f4c019840b081a395c200801b0026025404c8143027238d468b8063013e182495c81eb03d21812010c5ff0bee102c2068e5712c24fdc4b38e5b08b630a472c84010036004c4528025116e050c09c8e351a2e018c04f80990c1200846b2803325710086009801b12c2102c2fb840d1cae259c72d845b1852009445b8099127217fc05481c327fa14b401046098f7a1ec48d591fb0c0b38841348e0a804b17dc20581c3066a00940b08d64804b009400981768bff17dc205840d1cae25849fb89671cb6116c6148e590036004c65f813f012917de4b093f712ce006c39a845508a639d461795131c9617dc054813f265a45043c9879b1ad6215445085d71f920d0445b45f792c21cd4229896708aa30bc00d8013012a25849fb89670e6a114c6628455185e39d438f86050bee050c71d85ff05360aa43518e808bff258439a845327ee259c22a8c2f1cea04e468e81431c761c7c66286a1006e18142ff85f70c124b1480788072a0e21542eb936aaa0f3efca838fc90c3e1082350c6050bee11c423e86a11d01544e00d8013012a02640a1813f027209fc1398e3b198a34747088e27054a535a39ac96127ee259c206801b0026399c73484610c2a30ac39a8e47012a02640a1813f027208ec13f82731c6e330468c8e0d1c4646ac7e191c48e6b10344b38e691ce61c7c2fb840f0c12544c37484830e1e1cd47385513881a259c73487111cdd54467e191e0a7ef25844b3840d08164fdc72b84571cb54fde228845d1cd13fc6206840b1cca114473949678bfe17dc334491788c24fda010c6050bfe17dc012801b002618240108ff112ce544444f879925660f4448b55118c0a17fc2fb860925d649c43408203122d3fc6207840b082216ac29984ad02b61a047f88fd2a92b52549595503aa063f6473f42038636080c164550f8f2621542eb550da152227aa85cf6b0bc63de27ecc5e10bba3f62289c795106e144a45bc8b7287224e2a84c47b1cb94f563c98fbf27aa4cb27f8cff125d5541e3c98fbf1fa6143c7e455058b863f62a81c5db0bbe3f62965c5f12595540638e85eb0d2528560b28161142953fe5638163141d53f60379156a9f7015c08d8463011944e604f811322713ff623c8ffca9b3186ca6c54f98cca29ca3d9c1510f6553be30e94eea9ef40e40689196a9eb13542678bb0a9e7185c12a91cca9e300f48b954ef854e09443ae4fe19fc24baaa76c05b048e1ed2851c24f0c7e0494851450b849e016c28554eb85a212ba8eac247023e016c8ea94b889bf018c259811709bd53a604f80bca9cf018c25991aca9b300dca6c532386ba14d49914211809a0842888c24b22212e4e0f58b928bdf07ac35e83650bde1efc11254e580623782a71c61508c2442aa70c70b1d1d06160c2874ea147199c85194b8a34b469484954df80920adca6ec133213d536e015812101191de608686730ef243faa6cc47d0e993ace31b910289cb11dc30d8eb309c9535e324823d0e3a3f0c98954d580de09cc04b54d3854e1d72a68c01508dd4af6037804304d2025a187c255054e4c4c95e830ea99f177c8f754cd86e2078aa65ca050d1e27daa64c9c9137e0c0c4f6450b8c7e142a702d41504b6093c70241d587c60cb41f681d50fe9531e0b18969267553161f185b920b1530e4148884a87717140f142018c4608021a9c3532875530638e92c5201e1ee2a5fc0cf095152f60358094a2cb00ac12391648bdb00bc2f654bb856e465aa5cc05b048e0232849c649212552de19f8f6aa96b382470f8241184d52ce1558c30a9633ffc35d54af86320ffaa56cb0d0d1e2ed2100c201084152ae7078fa1067e3d32a54c14307fd50d600b9434a94f06241f38e9ea00716842e790031f9152961f884890bad528e3278446a9434aa44d1549f8b2a26b2a4ec0ed0f45526e3a29064a4cb489c36e9264974709245d1508f827a423a95ac039256952660178e0e8fb3) (ReplayFast.packedGroup 6 0xa14a5948bf923202bc08886070bf23f4445f90650e5a1a8a45fc111015e24647e880b10c0e17e400c80230d460f6c46a948f1126069c45f818b1a15523e00c801f020e1cb436c4fd1803207c400f92df291e041c1758fd0a91f34441558d1e92bb0c541e688c08a43148425640af92320e0c47b81f306ba0dec1bc956d03e202bc05481110022006404a844f2a0e523c1558c2101122572a47c3830c0207cc0f88e131c5230c487f87b7206e47847468fc7291e3a0422d88feaae355bc70982a51c7955be15582a91c0d55b605886070bf255b435154b3a9663082ab6c3d507b60f3c4638399119555ae45f80e9119d55a61938d12aacf250436d8980a96b1b5449853eb8d463a3247bd3eb0222246418288f71c3a559247bc919022223dc11d81f3002200640f894b491ef23dc1fb956691ef02c41d588f707a6232aab3c23b077552d604994b49c3b07cc70e81f11c0e07cc20c8241218a3092ab2c1f303e2382470f823d1c654fae11d811103e6004400c81f101264faaa14c1f303e250a470e48f787d60c24043823b0222004400c809306563092460c8f7016223029c1c01f003200441e9811101b207cc0f88cbd196e32e41d6809307aa2f8c120890511ee4e0c460436b865a0daa39dc7030e7551f61c2947c8207040c4494bf793e62fae26d84cf13f52f96113837a97c32f945f58be117ee047c655556389a62c2aa65d4cb13915586ab08c171bce06d46ac5561aac230240d98d94aac306c40d78c68aabf132c4fd40db802a002c06d555d92d23f4a976d2ed03b1554e2e2953497eb0f8417d8eac90f721ec99444c38b76134421a84c28a2f0f845fa412b8a2e2e0c1ed8b850b2604acaa98b7f07a62d241e68b73226e056c92055538a2e2e0c5be85b72a7221547df9552aaab136c2eb554f83163a7a095d54f152204ac58f94c52aaa145c5c1954f152202a44f28b7d09a6224c0729298aaab0f345b9955d2aaa2792aaed54f152204ac5fad4c5163d04ae1e68b7302560c0417d89e5019a2bfa095cbf516f204ac4f2954f1522145c5c1889316fa04d409984cb1c7104ae5fa8b79079a2dcc1f0954f152202a428b8b8309b2224c072812b0efe1fec1f94bf58596553c54880cf018a2fd2aadc68f24a1553e1eb955b13ca033c5bc83cd16e6553c42e87ff2ab1553e28b8b830b2216e4aa7555b95fe0f345b9830707c60fcc3fa8fbb26d22df2a6ecfbd20c1145e28b83db1709145ea6e851716fd55661d392b68a2f0f345b98adf11421ffc28b89e5074e0fd4aaac30707ae2bfaa6ec51713ca0f345b9855d17022dd41d3808929222a442e283d3076a309caa481e28a2f0f345b9894907ae2bfcaaa85c3251e2e141d3851716fe0f4c2ae8b49076a2e045ba94f515223ffc44981e319522c7c07b8b7d243a06ac17d9019086a003c89b8e3b29ba3c1228bc3a70a2e2b7c54888a11ffe1ffc58f955785f61d6aaaac4e716f2178c1eb8aff07b62e14353868f1d211c0607b80128dfb1c0437e860c891312242e95549a7c2003c83f5251a4a20fca9ddc0b12776073228bc3e30b862dd41d392f7170a1d0caa483db147a4cec8c98795106e022428b89e5082a54d45bc555387b62b7c5c255518b861d1c39e554f8baa132c5be554d8b8a3f72aa5c5c5214e004c0f1540d87c650340ec55498daa1b6c5c283d516915276a4e90609fbf0e9c41ccfdf2675059e2cd816710714bee017824100b64bec1115547848e4382aa2c03722e5550e15480bcaa8302840238012a433465c90c84a88d530c1c9c08f7c86df0dbc33c86e10d5153c601c9007206e4c34a78530f80ae4c3aa9fc077205554f673e8d25023630daa9dc4a9112e383aa9cc58f0ba554de56f8fcd279954d62d284e70bc91e762dc879c8da3187c201931303fe1b4434655338c2a18ec23e9088a13f04d484f55318cf63f06051846e8027004c7e04c438026310a9cac013272905ae009816a833b004c0ce536180264d82081c01302051c0e009870286df004c1b752ab80264aaa80cc0132031497e009925e909b004c426505d80264172306c0130c19009e0098026a807117ca0153b5857e5372906c05b241a17b23e6c3e10f9a1fec1f750cd88ae4334a73520982724ed2417c64900d220bc904552fa5a6455424a848b21cd438e29590e2aa5b14ac822552b807e471aa94c06f04de455aa93c045085554960a9804121f1548e5b68af90d1e2d6aa90c6250d45420e037827722ad34ae695908329b5547e13791ce8bdb016c2f6551d8b6e4d02905c13d21ed407680e83ad0de140ee8fd903b2415546e31e9208a35f186c01e82a7235d546636d81feaa2f0a148cf5503827e4fbaa7fc115227551ae020907ea1cb16a487281e29f67134c7d953b187c616540e6879328d64ec2a7ac39929214ba60b181c8a4ef02ec93b513b84aa0a9497440cb8026030c0654d758026031c6ba50799b8e41e461350c987420e9c5614a15942a53fa6ecd13b0002203220dc031083602324c9c00f21912596a7a8ba08dff004c37f936089ab13542658ba492c30c241fa4739860e0fca206c7ff2799102e6ec8854804b172446f401b8b861ce2009c0131326006c012950312ca131c947401b8026006c4c940138b9a25842b38565002610343a485c7081554560d98dd4a6eb172c9ba547b87560dea797cd3d28f6)))) (q (q (q (ReplayFast.packedGroup 6 0x248499680d90dbe239c35f87e692231804305890b1222157438489130df2390296fc011003e036446488af277e242a190c023002205dc0f88e1b1c8635cc1908ccea44f55c44908cc6a42707c47198e09054e181ca2a95211c992486ab7921291cf0f7c1f088e71c5a2482909ccb7054e32ea45fc8bf077a5162844c32d28b141262dc90629fa3164c3924fcda80a0fc2785c1f303424c0a473c3e307be239a75bc3e126893a162dc8e6f8b26174a469c8d325ee2382730c2dd05a63b62716c1f31249223e389888f07e924c630085f903e6004400c81f1012a23ee3348290915b22b447d89309c3b0fc4702c88f0e2d34e64a888e3117107e60fc89290732250a691c92712320bec4a84d0b8b724e22675c6ad1e5e0b4c1688d3892db1464890490992da24621fcc3cf0bf2182c67583c9079a0fe43758d0b11fa3704484893c9a170044011817699d733ac0f881f31d8a08ec4ae496d932e1a3c4b64ceb920630d6a2a8c058c0217e433449639ac20a9c6af495d8c0217e4335492faace1b5ca5a492581fe0bba48ec45d211124260b088da920b3adc78582a519d523f649e86d7132d23ee0b088d291f307cc00c802306f606aa47bc89d11421f143ff82b1077e0fba475ce05282a389c1208e1091c70c1c48c48c7a98a1aec0714107820e22e2461c3df07c2248245fd2271f9a5132456c16302ca231a432c5bd031650323f5c7eb10ca369422f8d9c90cb115422c8d9e8fd7301c602845118110cf62cb84690fd50c86152872e83f30e241c6892a8237165449b40af815e044400880190129041e07380e9124902be0f8832103e6041c149811b047602bc00c835d03f232dc65c8cbd17c6188419f802f03fe1ea408690ff222233048248ccc83f3044419081070236004400f80d907a624f40f881f3051a004400f80d907b60cf41e681f8867b1b5c0f8831512aa0e6c7048343039e358a0fcc1f303e20c9c146411b8236041c190823b015e04442fc81f30022182c0f8801f06ba0dec1bc81f901b232dc65c8cbd242614b42948cb1197e470c3d4810d21fe113c66041f983e6041c1bd85f907a60f6c855411b803e00440838111015e332c06c83d3079a07c470b8e51039e35bc19e83a71255041e190823b015e17e40f9860b06ba0eb41d781f910ca22fc3758e2d020e4aa408d8287050a3a1461a863f00b6088c086886703e638b430386010bf2006480b86a31cde3a3422d92da823707c470b81110022007c06c81cf1ade00e471f81f31c5a07c470b86070c0217e400c90171cde43fc3db90370d424faa083c3210bf2182c1d688bf0dd62194088801f06ba02bc1d781f9003222b408381f11c2e0444008801f01b2073c6b78039059607cc71680dd0476348c1778061050e0a1410e8e85186a1edc30b9007206e4c3408d48ad83e638b408894671a4622b41938e3e915b22b416789228237046408d8e3f1cf60a1c24c8e8529c6398245fc1110022007c1ae80af06420eb41d781f907b60362432c1110022007c1ae80af06420eb41d781f901b20f6c432448989120fd2432c321075a0444008801f06ba02bc1d781f901b2070c1c1823b118621944958941060e0fd43fc8559117e056c9eb892e917f1b540888011003207c4497808927e602546108bfd00724ad40a887af0f0a05a2432c6c9075e07c436b8955060e219445f8287039e238c85d8d5f1c2206bc3858dc306ea3862471c34317fa02244b148bf83e222fa432c01903e2219445fce070686073c6b041f98bf2182c0fc83db0dd6332c45f88c392121b5c48e48bf8bf2182c3758ccb118624ac45f8307010632ec1428be2918707cc65c81f1196e08ec0088023068632c40be86d712aa0c1c65d8287050a33145f1863f00b6022411187b70a5643e465f41f983e232dc008802302ee32c401c872f03f222fe0f98cb903e232dc11d892b060e32ec1438285198a2f8c30b863f00b64d420fcc1f3197207c465b823b03f20d0c0b081651996232c469830719760a1c1428cc517c618fc02d808904461edc29494f1197d1cbe484816111850c8648c80af117e0c8447188fd079e0f2439748e3815e0c8408883eb11c50c8645f8321022217e40f9801103e2007c06c88eb1c120dec1e981cf07b623ec6b1834321563942475c111117e004400f80d9079a23f41e9839b11f522fe19080af0222004400f8305117e036447583cd065523aea149564917f07cc0f88cb7197208fc65e432182220c841828e1d07ee0caa190c0af0642044445f83cf11fa238e183832b197522fe0578383117e0eac9c188fc917f02bc190872f91f624142fc860b0dd61b5c6654321822217e4008860b003e03641e683db07a60c8447e890511f60c1c37586d7065638fa190c1110022007c06c83cd060a0cac70e40af822207c447b89190e5e02bc46088f907b60f341e982fd120a0c8447e88fb2ade0f847e740af8e5e246405880af022223ac46283cd124622fc44988e307c64cdc3fa8fbb26d22492475c72f1232044417e88bf112625741d78d0b01ce03ac4754d0b822255a24aec89303e60064011837b06f21c140d348bf8032007c084472f923202c42fc81f30022008c0f888bf2ae20bc47fb83db07aa1cb43978177217a231a45fc919016202bc47b81110c0e17e40f8895d117e03940898893065655ac1ed86a325be) (ReplayFast.packedGroup 6 0x3a4a0fac1ad10b61924034823d03ea398c01e862308a239f44f090c51ca60cf43db9037238a1a8498991e1199a3a3c14d8e97093a4b2c7e3433d84421c748df82cb1a4a3754035902120fd07d642d864900d208f402290d922a63a5c6b892b50f52043438e82231a4a01ac04c828b0ee906b642d82f703ea1d7461b81ad1cfa0cf473192c723ca3a3c1648921160d0cf642d875d186e06b473e89e1086608f419e8539218a394a3aec85b0c9201a40178abd1cfa1d746668929023e475430e8f0305963a3c8098e92957b00bc42d864900d208f482581251d2617b4325876b0ed240dc08686a104423a3c16591088ebb00bc42d823d23ca398c3118abd0ed21ea4401930f0d421d748f18d251d1e0a6c2388e3e957b1924034810d04421c741658d25026a028408590a500e643ca42dc0691d0e185c7da8abd186e00bc851892910b639f255ece871f6a19240d68e7d157a3c2a7dace870c9208f422d845708a630dc73e8e6313c23c2c022809523f601ac3d48d25021a1c72785ce87199a216c22d8453186e398c4f0803f0932025406d83d72865216e666864900d208f47858c371e62043442d84af1a4a0b2c09a80a1021201cc3bc8dd49e63185c87a4f0b8c2e192411e90f51a6704348e491ab1a4906b6324823d1a6634940d68e870c2e473455e8867239233320d6c23d1a66349403581ad199a00fc8e481310f52200c8f38e6322464464747828b0c3a1a841538e53007207ec6b8833f0a623a5a0d6c23d20963a4c3248abd1d0e192c11e8ffd035a398a4f0c649047a04fc09c8ccd1a4a0a9401a871d2982535c3db84711cc640dc8c0884b1d0d14e629c8d7123861ea43d886731012424c99285350a0e158a29cc64900d254943db880f04464c8c8494537a2ba41fc19ece71218a3754311823d042a2f645ed8e5306fe213c81283610f6e46944f09007206e14dc29c932523c6182490b84cd06793c0e2f6908d129938fe09a86a707b6037a02cc63b024a118c96c886d1ce201648bb8dd49aab1c44729435786ae46ea675cd2b036a3334aa08d7099c7028c246904e987b10b42178be5892a122c840455f8b1647bc2ed855e97ab003c00581aa97a7010c8e7427d8c9609f255ec25522fd28f6a6192ac932b0f8ca264987a7f2338a46cc4d311b1259626a89649303166c974497d8b3e49da4bcc6112259245e22e8916929f016c8b2494d80b6551a4a2c27329f9250622b94e6926f04ac51e4699892654c233fc6990cfd08660f58218926b32a49ad492f83e6521a494c035241d248e2e5945e922b0f9c9ec49138b8e1bf439e490f8b2a28641ed890e8e730f8c39c49118e924192380d0f30e02224a487c59315d1239696285d290730f8c55e417992320f2c0bc479985ee33ac6aa82cf1e0505e60bc891912a20f641eb88db07a205a449383e11fde265a0bcc17912320f2c4a84179923205e441c88e503860fac17b89970b42243c34092eb113e1e641e8921f02d1243e0e183eb0032004401181f105920f44054817702d24cb43cd88a11f921b243a490bc9217048c89d48e587ae236a0bcc3d711b60bdc0f883d7074e239495b87f70ffa2a5c40f83d902f21654479c5b90ba5239671688ee8d8b00d4362875c919f01948708e9321ae3a0a464c59f292d231e3038601118d05fe45c83db11b60f3c1ec80af0222004400f80d902fe20e40f98595119e232465c81cd0f261fdc42a83f507e63ecc1af89449193165405888c9121e558c1ef85b720b123861f185b927ee0fcc08b939682ff05fc300860b0bf2181c9b5409381260fd246cc2fd01d63ed246ac8db254e2462467c8cb121a4a744a748c9919202c44854107820e23ba0bfc3db02fd2306254846e915b0c1c67348a78b861cfa0fcc94307ca248a0bfc3cf07aa170c3a1873d0c020044011860b07b202bc384855d02fe22b40fc83b51ac520e61e783d91a711ba62cf81ca82f300644ca41699256006449b894111b623f42ca8fd1113e228440f87ff187e4f3449a89291e163a1447240198022008c00c855d02f205a4456855d125e17e430586e91add05a646d883902d2006241cc0190aba23041c188db114e20e2460c5f90022008c30581f102f24e7a41cc8391301229e1f183df11e63c2c4a641698aba4fb44be409387360e3c494401991b6265c91b801907a224f200cc8db132e233c1d385a107d6180400c80230c1607c41ee88d51a720fd43fb87931f7e3f4c996872502b61b241ad809306560c9c1d6870903564d8c1758eb881270fac69c86010bf207cc008801903e205a43358093187a230445348d58c0e180400c860b1ffe1afca5890f31126405c691870906ea38cc7238e4f064604cc09d8137047632f472491df184d234e25990cc919f0e9c4c3949111dd1e161d68be48d7f181c3008fff1e6118861cd8ff110010f1e340872682d330d41d6838303e20f540b48e0707ea1fdc3c98fbf078e18844ca894d0b2a0f7c82b85b712f118862d0932d25d60aac485891507be415c2db890e878f236447088c90b260f7c46783318b6e415a0b4c1f107aa30d41d68383066a08ec7038e3f07ea00e495a87f50fee1ebc3f087930f0a220431088e111920f7ca9b88d302d2157419883c711a9188671f81f11c0e2f545e986070bf2058c48886210d4638f2310c621002207c400f82ab0542)) (q (ReplayFast.packedGroup 6 0x3a1c6b8802d00b238649838e8f2586047c1b8433d8c7e016c02882d10a1a47543088ccd1d1e128c162909e824301ec7438d71005a016470c81211d1e0cf473892c3024a047c73e8371a3d2333219ec079067a34921b7c1b51ca5048603c8d2502423a4c17692fe824301ec74380591c3201446b88121046309840168463024a4b640d78e711baa06d48028e5280b301e4692807b1d0e35c401c80ef0c2e09547178231186e0dc4747862f0a1621a481b91fb10964ad4666829b1d2e012c2518431213e0dbc73e80591d25142e61b8e8704aa142c1858e708a1703bc19e8e2e86e330dc0778e2f1d0e095401c86a1206e21a4185833d1ce10c2e22d951a846303bc7178e87008a08c481b8869067a39c4a79830b1cfa394c1399208867b01d480d423184aa47ec42586a1199a0a6c74784a321a101e603c8e1901de38bc03d8e871ae200e411882cb05a63a4c19e8c3702320dc219ec07b1d0e421419e437180f63a1c03c8e191ae203bc71781af23da37548bb8e70846308c461b811906e23a3c89194ff19990dc612a82678d420a9c973423181de38bca7f8ccd046208de86d8e70846301140778e2f04aa448c74786a1054e1ea43d686730faa25041868e7d022221f4a6a86330d2101e6072807b1d0e35c431b8079006600b46668c3704ce38bc16791ab0f7a204c1188e71128221f473e40798c6e014403c8c37046e09a48d1426784d2480211bc079186e18dc072807b1d0e38bc16791ab0f6e1ef43b98813046239c44a08e7d258e40e443e8e8f08e2333408a809f2a8508c603d8e871c5e092417b844b0caa0bd41188e5300f60c2c743423184fe2afa03cc63700a201ec7438d71023209840da81af1ca6375403c8e2f23561ef43b694fb297239f422d8c3d1ce2153490e407986e2099c8028079046208dc73882cb0c72195c22d8dd909763a4a090d2c91cf901ee6b881211ce2457461b903300f641d2090c7751c8204846928d710a7239f48f28ccd0066142c8f28ccd013e0454314864901de386498390391d1e11c4154954329821dc411d887520da1ad474945398eea390431487b90c9614e48998e2f01de3cf470c45399ae21dd472081211a4a047425987b90c9630dc016845925c638bc29c827522251ee60908775098e3904692811d09661ee43148eb11a4a12cc720811d098e30dc0a5845913e11ee66928e411d260b4c71782f501de273470c814b02920a0ca7b47758eea456461b47758eea19c2090cd71024201cc0358dd5035e30da090c1211c3219c414182810a7230da090cd710242142e7179133186e447413a8538824304848ed8e70824303bc720850b186e090401c8629024239f409d91e5199a1ee474781fd0f52043431a82cb09de04242ed800d18791ee609d903c824303bc720850b186e09040908459022204cc2f692d9199a1dac749903705d6404c0fe8e8e8f6b06bc6b84121812e3a1c0778e410a1630dc0908775850e14e672981b522a635c2250d06d1d25048604b8e8701de39042858c37048214e431489bd11fe0484666804b01421284217842d004e124427f858b20a2223473890a50f52454c2948d71256a3a5a29cc62908b2446c738450b80d604dc1449118812f025c666850b0a7230da348c1ad1ca514e603580ef1c8204cc02580948a17025c66680ef1c8204cc05090e91d1e090c30b80e517b22f6c017846325b6142c4348867059640dc086884b03fe0a843ec92f11ce201dc850409781ca03bc5ec8bdb012e30dc02d8463024247cc906409781de39040358137008a03bc7208097050a0cf6729830ba1b206b63888e9681df06b473880ef186e4574743830b1a4a481474982d1067a0444098913b19990cf619e8e6301de30dc0d68e710a6f011424dc07101290c2e0778c37035a39c419e8e6322ba3a1c1858e7d047a0b3c8d594ff023a1ee466687d522460c341538e8e861703bc61b81ad1ce20cf4731915d1d0e185c11e918b258e3a4c74782d1054e19d424d8d2523561edc3dc8871206e1f5489686910d4207ec185859d0072490224dc0ef186e06b4738833d1cc60114038813901290cf60778c37067a349424d8e7d027214e224dc33d1a4a06b4738849b240a3a4a24dc33d1a4a03bc61b823d0c86126c7fe8ccd007e04c488085371d0d126e0d68e7101de30dc038845d093514e619e8d25007a03bc61b81ad1ce208f48ed918b1d0e14e442587a9021a233c3aed1911ba914e614d82a7054a3a3c666849d14dd0cf60778c37035a39c4038833d1cfa2e8c24dd0331d0d0cf60778c37067a33340d68e7100e2540a19ec06101de30dc0d68e71047a486c3d4810d21c207d68c58e9281df06b4738802f067a398c24d8e870c9e40c48ed8dd51a4a07d408c80ef199912be8ed8d2489370cf4731862300b606b4738863f08c246bc24d850d1d1e0b2c9728e92867b016c0d68e71047a0cf474384af21c246ac74992051a4912be01787b7206e47ec3508ccd22463a3a19ec1ad229e39c20fac2cf035a39c411e81f50d423a3c24d833d1d0d126e11e863f08c212bc0868f30867b06b49888e7083eb0b3c02d87a90f6204343b690e104424c3c749863908be39f4671844723de533c24d84e881df00f4167823d2436027c07787a8835b08f4034885b035a07d461b845908aa39f473191e5199a0a9408f92bf0f6a) (ReplayFast.packedGroup 6 0x92c02d802d1cc600c40268803101619cc3b7808d036604441388dd5225639c4849853509c5013604b826b1c320144717824b005a398c4278dd5036a35c4026815306b23a5c30f910b0a0e0d540be427184d638640288e2f0496016c692836f023209f4720426b80a238bc125805b005a398c0188bd917b6188c0c281b51ae209ac3b58769200e40dc086867323c64c9498981ff23c2165c14d833704e239f416c91db1ce218d487f9093212e0a641af84f50b7611a43f742d99d2e189c14d802d1cc6478c23893250ce604340288e2f01de390431181eb08062f645ed8d2506de443c74794d905421a1c6668141286640cc73886490c6a424c42f82d909ea1fc4360436f9c5e3a4ca8991d884e300b473191e308e2014471780ef1c82016c0188d2b28063334747804722924ed474991d71a4909ae0288e2f00b600b47318185036a35c41258383006201fc0d9808d1baa04440a9912b1ce209ac73e953d19d6004447c90f90a6a203c849426b805a398c311823703fe478419a8e971f8e14b437742378f62202489291e2830b00b40c28e628423178c08884ee80a300b4731867104ee09d461b8e5300a2061622a80979ce244aca8a4051830a35c40168e630ce209ac70c862304ee30dc01882751ca609c4720823b03e60844738805d1252333404b876b200e40dc8f194ef262608dc2388e8f053639f4028914925b23a4a04bc02d1cc600c498781b3012d08de0168e630ce209ac70c862304e2390413b8c37042239c402e8929199a00c413a8e53047653bc9898e8f053612748a48e3f1d264c246924211805a398c3388277186e00c413a8e5304e239041358e19047608443b59007206e4c94a77931323c2141c747829b10b63a5a108c02d1cc619c413b8c37006209c4720823b261e12ba0c2c67104ee30dc13a836e80a339f461b81252a7a449c720402d805a01440c241ad85120a0c72080ef1c3106168a98e86812f3754aa08d2480fb08ec1308fe31c81014601685311d2e1c4401680511d663862028ce5300a200b42988e970c26013c03e8185012e38bc13682731c8230dc017852b20a649642388e8f0d420a9c3d6903710e621a434985eb0ccd025e729807d01de39041428c3700b618fc0c28051005a013c295905324b2025c747418580fa00b40d68e2f01de39041428c3708b6118c7388e7d0a5606148298155091612542af41ad84e608dc61b407d80fa30dc0d68e2f042208de22d82368423014401685311d2e14ac56a86d50db62b6c1ea8ac4835b06b403e8c37005a013c2959053085e17c4108845b08c639c473e91f1202d0846016804f0a564964747905300fa30dc02d863f00a2025e04b81850932122c24a8155199a157c0fe8e710f521de40a98dd4812f30dc02d863f005e014401685311d2e184c73e809706e106b60168017030b0d34a96407d83d20144016804f128a434c8ab8e2f1baa01540358071013a03bc6928e711c8210148cf813d1cfa333422b89410966027c01a880f030a469a028c02d04760144729807b1c32096c1218c37128a38ba03dc6370421014611d826304b2093461b8e1917a638ba016c02d1ca601ec74381ad005a394c6b890d9036a30da016c02d1c8201ec74380510c7a01f47384051805a39042188e2f0946386402891d0894700b472084311c5e09b42858c3700f63a1c12d84a28a1701148e744a3805a39042188e2f04da01ec7438d710a1617b461b8045094517b622d8e7122f641d2285cd7103d210c4717802d1c821ecc61b81af1d3637541fe916e886301ec7438d7103d610c470c82430a161ecc61b805b0f720034005804b199a21b474b92b50f521ec4086876d044217b48b682cb02220424692486d8f72012c66681eb0862386403d8e870486142c3d98c3700b635c443694db035e39f4a978dd490db14a403d8e871ae200e43b59037109607f414d8e8f10b7437c74d47d9a37a3a6a3dcc4311c3201ec74382430a16185c6b887b91d2e421c95a47b98c6614a421747b39ae200e40168e41008a4364142918d087e026490589011d2e34946ea8055199a4ad404f87b28a1710c470c802d1c8201ec743850b186e011414284a28a1701ec7438243042a00b4720805b08b6118c7388e7d0a160034005804b231233343dc87a9021a088416591d32a251ee66b892b503fa3a5c96a8e8e8a1700b472092c91d1e142c14d82ab199a21f424c81410eeb17c48fe94330f16148c348d1ef202d142e9648e8f00f63a1c1218d710072085442587a90f5a043443982210596142c749951312f2430c23885398be210b2285c6550d76111c2f9854d1879128e04c919f00e239f422b8e70886300b472080510c6e09e48d14371aa7a21b203ec63f0c7638bc749807d067b09b47f14121826e047e73e89411a4901e686d8e2e80b308ec04c402d80b2386401680791a4a01ac028809900f63a1c01690d91d2e016470c827f1aa900b602c8e1900f2349403d8e871ae230dc0168121023e39c419e846323ea40e473e8523091647bca9f433d9c5e30dc743837121860cf432a8e9286e301dc61b8e2f00b63a1c130863703e239f485181250c2618440468e971d1e1da408694eb1d26026c32a86791226405a08fcc37024238bc03d8e8704c235c4016845b023e39f482590a31d26184c3088e971d1e026c74d411f80f6))) (q (q (ReplayFast.packedGroup 6 0x398c0188059200e4c2c30a826d00f23a4c0778e7d14e211e46f0809681df01e4749826d009a3a1c31e802d1cc6014461b803100b2401c985847129c6141c81b80ef025e33340c292cb23ba1a9c8ff8d2507b6375489c82cb035e08d4a1a8d70830b0134743802d1cc60a6c15c8e1904b64c4a097c26d02820afc19583cf0d4d03be0168e6300b2401c747867529b233340268e8700a230dc0168e6300b2401ca71861508062b644ad825b10c2386436683531d2d01e61368051186e01740268e87005a398c0188059200e4c2c23894e3206e228c19e8d25002a002c03c91ad102a1dbc0778e7d025e3a3ca6c8ccd02820aec06e412f805a398c018804d1d0e185433c927d100a386474b825b2a3103be0168e630062013474384791bc253ec04bcccd1d1e01f612d820f1c3101e60268e87005a398c0288c3700624c2c23884b3260239f474794d909d601d60a08ccc80b3014461b804d1d0e00b4731880f00b2390403c8263049e096c3318e531c5e386486d8e71212a01d4749807d00164d1a03ad1470962349473e82e7027601d481091d080f33a6c434876b005a398c0268e870c2a199c31e863b1ce23a4c0168e6300a230dc018804d1d0e4814692805729f602341088e7c80b321a4407876b005a398c0288c3700620134743861504c2459c9878e931a4a4814738805d0c7a47342208e7d0a6a06142b24051805a398c0268e870c2a014471780791ce218f402c809701de203c43491cd22ce39f474988a31d3634942f180630882048629a856481df00b473180511c5e01bc04b91571ae201640268e870c2a401c81b8ad71d2e03bc729905529e23862077c04d1d0e41ac70c804306ad025e0288e2f00f239c402c80ef1c820134743863d005a398c1348e19235e3a3c1398e530e223a5c74d8729023e21a4a798e7d0bc6025c89f8d70823f401c81b91e3264a4c4c23885070536314a077c02d1cc6013474380511c5e37747498059211e333401b95331d1e01e4738811f1c3209bc03791571ae246dc74b80ef012e394a077c0511c5e09bc02c80791ce246348cf8d2520f639f202cc0791ce20144717804d1d0e00b4731823b00b2386412a82591c82394c8478ccd231a467c077405980a238bc037804300b1047e95e8043005a398c847887902863334077cd2509be39f203cc07900a3014470c804301de08ec08f8e7100e2026208fc02d1cc6014470c804d1d0e03bc1248e41093e3a3c0908ccd29b2200c339824d1ca643dc8c68143023d04860268e8701de0934729824924163902077c0511c3200b4731804d1d0e18545ec8bdb01de3a3c24f86311c82048473892d11d2619e40978e7d035a34940c98ccd058a1cd20c9c615235601a431f87bd102611043db9007231e12dc25c82cf006e027c08a954526162e4c441859709ea064c41f41ad81de3a3c0288e19093e39040908e71025e39f409c87d8830b178c74d412f809a3a1c31f802d1cc618548e688671a0a34cc666412180a238640778e8f093e390409781211a4904be0168e63009a3a1c30a80610a1a07d2090c0511c3203bc747849f1c820134743802d1cc618549028e930a1a01943ae40ef80a23864021804d1d0e18fc0168e630c2a199c4348867200e0434a6c8ccd01de39c4090827b1c8246ac8e38d2482430134743802d1cc63ad482d813d026239f47208ba31a4903be0168e63009a3a1c31f86150cce21a480394d9199a219c339810d00a238640348635235a47246998d251c8203ac13d813d137901460268e870c7e00b4731824300a234a204bc04d1d0e00b4731906b1d361ec43948809262901460288e71005a398c01e804d1d0e090c80390372616212c238829b012e219c08680ef1d1e4b2c10a918b21863494030836e81df01347438243005a398c30a803d206e07fc4259007264a4c2c0778e410c7e07ac03f84031bc21a3423e86d11cfa13dc19786c102861e0c09789f2812f0134743863f005a45c4731405181de39040168e63007a013474382430c2a01441428e53012e203c40a90370f7e07fc1c590fe812f03bc720804d1d0e025c0a18120812f424c29a804d1d0e03bc7208243005a398c02882851ca618fc44c804d1d0e43fc6bb835d2a923752028c06901de39040168e63007a0134743824300fe2f645ed80511cfa050c4de8097235a424c0c287b70c6a0b2c1928237263106162dd803d0c2a401c81b930b264a212c234859709ea1074a05857c812f00f4121880f102a40dc3df884b16f618d2028c0ef1c8200b4731803d009a3a1c121882f137a04f409b8ccd1a4a32cc8778940809b19c40268c3700a206b4717404d80a238bc0168e63009a394c04b84551ce24be472080ef1c3218ac3364097809a394c0288e2f041a025c6ea804d1ca60d443da4097809a394c0288e2f012e061470c862b050209ac720894d094109ae02692f91ca506160288e2f009a06147294097809a394c0288e2f012e083670c818581de4be472040978f7a1db43db900700a238bc8958e710c92060c0268e5300b600b47318bd917b60d441408d7115ae107c74b861b06a608347478ccd0572253c720404d80a238bc0168e6300622f645ed826b1c32061402687b70f7a401c40981b5036635c46ea815322560d647388e972126425c30f85bb0e9a442c23485970a122122026c0511c5e) (ReplayFast.packedGroup 6 0x4480c41698022497a08dc0111099041e008905c80eb004430640278022009a011c06522090046602801103e207cc03a8418803f094c62c4019848e312a008c07500320f34008802307ae38b4691801e815f164c2db84cf0b9d007e00f8019015e17341e68075279102be4c78903003200441e6807521e60f4c0118c350d7e0dd40b44023920601d4498401f87b60062008c01907b6046c03a8019020e0f5c30385f9015e1a8c00884e7003d00462fc860700ea006408383d70d46046c00880cf003f242471e4011803202bc2d485c30bf2181c1eb86a30022008c00f90cf1f9614ac460851c815f02bc00c411b9206006408d80af87ae0f34057411b80ea07c408383d7079a18042fc81f31a460bc41e982ef186a0ed447d85c30b520044011813102723f2c2f2855d0e6624ba083c3cd020e0f5c69c410780ea046ca3381071a25046e03a92ae815f181c2fc83db0d461d2403a81f11d22390c70d82a702f1006603a83f911b62544057801902fe0e9c10980751c860f64008802303e20f540bb8d610e5e1cb4ab8949703f2046a109c3d5074e00440118177127a05e40f881f9054a05846af41f9a6a60fc20bfc01900ea07c43a48e431c3605e40fc899680332544008801f00320f640bf823104260382118c01900ea0f643a183d5064105fe0bf80188427139c94741f9854a0a9c9dc416980ea0ed461a40af920605a405740d98b46158a057c075015e03641ef88e725be238c45740d980ea0fe40fc8011003e2434465894307ce23a4a6282131a7203649df41f9918607e2057c0af00ea0fe4465890d0022008c0f88c35075a24ac1ee817702c2258c6b9872d1ad902be1f188ef07c201d41fc80af0022008c10988c5120e0e9c11883d502ee247c0b08d231ac108c603a83f907ba0eb4909421380ea0fe430385f9002207c400f94c5115234e406c817f0d4655c465d41698462084c03a83d912aa0a6c2fc860b02f20f449468168846301d41fc421380ea0f6400c83eb053605e49e44193826e224a0c2cea5030a3bf41208c94830b096c1218c5480eb09ac1098075030a0c7c0c98902842701d40c2831d0bf2181c10986a312320c6449389750c021aec0f88143026e04f4118823704d609b425a8fad05563b4a136cd53055634d2135c3fb030908de03a813d026e061411b83fb195d08de303860100ea061418c86bb124e0c7448c85f904261a8c0a18137027a08c44ba84b507f63402118c1f303e2383c11882ab195633ec16e8cd884633e6c77982dd1a91084e1e78185830a17e430586010c0e084c9b5807504620c5c1358902846317e430586010c0e084c9b5818512ea254403a82f7124e0f841f987f51f7641844778743118d084e4ba895105ee084c11b892707c208c211bc21312ea254403a82f7062e240c136823107c6224c477423191b61654198421387b60616109890304620614109890312a218042fc81f303e200643358237267e0f4c89841858c02084c2fc81851205084e13e86070c0201d418b86bb0bf20c6c351895101c6084c3a4427d80ea0c5c493897512a20bdc4778271a9ba417a11bc1f303e208da136c07503e607c409b823684d71d0c0c2c66b030908de4ae88ea8427172c03a86070022008c00f8019112616a410942318c0217e433587490309084e09d8133219e3f2c295851d297e11ba107c411197d08361cb8c4e83eb027c36241ad881e1044a84418583e607c40c241938c0208ec2fc81f103e619ac09741859c3605ae74482431c6104be77093d11d4e093c767411f8b263eca049c5590ff20fd203ac17f11720bdc08f898f025e254400c89970e36181c2fc860b03e20f4c1eb893d11fa1bac35180af12322f5c70b8e8d12920a8404983df00e904be45c817f0bf20044305801f07920f341e588fd0dd6236c06c89190162332a08fc11f12a20f3446d81bf023e25440bf89970e3622e430385f903e600440f8801f07ee0f241e5893d0d460364057891911aa25240588791065a331c65b8cbd19720a841af87e6823f05fc4cb859311720bdc08f83f30ffa207c7d98974823f0fac2e683e107c6249c99a88ee81df422c2c5409b913622843ee87ff24dd025e1cd8fcf0e460ef47fa407d8736495a03ac32d0ebd01468778850809b054402f874a805b0134743802d1cc601442308c3708a639c48c58ea91a6101661e883ba80a301d40268e8700a230dc0168e6300b2401ca7185071d36178c2b340759d36014461b802d1cc60134743803100b2401c9858e7d08f233346f08e8f00fa01d4738847129c6185404b8e930c76199c433886b021a1db4a7d8d2500ee028404d8e1903e2084c02494df058a0384720816b29d635c41188e2e813740dc0168e63009a3a1c30a81ff0db63a5c394811e80fb0134743823b00f9025e0168e6300a230dc0188059200e01347438e7d1bc23a3ca71809b1d2e1b543968bae80eb0134743802d1cc6014461b8059200e538c283863d01de390403a8e2f049e025c8b840ef809a3a1c0168e6300a230dc0188059200e4c2c23894e30a0e18541308097239a39f49608e9a812f18f44338673259a01e629a856280eb0134743802d1cc6014461b803100b2401c985847129c6141c03c8e530e223a5c74d80971d1e539473e85e329b201d427840978e52441a03cc051186e01740268e87005a)) (q (ReplayFast.packedGroup 6 0x24c8b0461381261b3a10cc0930431002604980088c1b024c3ac460b81261d2a303c0930fd91806049885e8bf3024c3ab45ed81261d3a2e7c40f1402173c2f5cbb7216a2c422e7ca010b9e28045db83591681173e2e78a63176e2d042ce830100fa0f4c5b445cf87c20f5c518440f8b9e17ac5cc41ad835a103a2f5ca63079215f22f3c77d2659173e1e68b988b5f189421845ada3fa414c867455f8bc6399208fc11f0abe0cf4500453d9f7e1c6c39387230ae20cea08fca011fda16bc50085ad179e28042c98bc11622047c42a8fbf07a214f22d7c55f173116b6183848681a716dc0694597966e2d7c1f094568abf2f341e683cb14022f042db855e8afb48dc5b44561871a4dea091c3df151d04569d888e1022a048c94a455f96224a7c53141d7a45203940eb453d90022da2298c6d524721fca03ec6d700f9144e19280a1214d121e1d39418883b0eec1bf440d874e2392203c65322950f0632c841c8127101c04984870b2a25dc2db83a70781101e20389528813103442e4407879e266424380930b2a1024203871b037e179c2db89768a23171c00892b10e7d041e2d681070e61107680b844f080701dc75c43fb87f61e5a1b5c5ad0e621a6c34a81f104d61b1c0f94195832a16f497641c1a6c613ec2e581c086b30f849e0433d8e92086a16cc5c902fe079a062c0c501aa009a0e0c1e7240a156a049c33d11ba024c4cc83db11b9024e0498988833f16dc45240d3872a0f7c4724093890e024c2c9871b0381024e243809311e2067c2c98403080e43cc44982d9015202840bf80d501a622c420e88aa85b30b640cf836b226e22d216cc5c71952224c0cf836b116a13ec2d78178833f43cc0d0819f0332224c11b80f709720f341e983b506d624cc1d082d88127121c04985930a22200444f881f06b114461e683d3125912d625a90f286b30d642eb43978e0a4f6a049c487074e0e5c2db80930ffa207c2eb84db12b1024e1f585c70e3e4f340498705128d024e04987490e7907062048407038216e42f344f7a4e20beca4144f18b6e12fa25ac55721f9101607d80f7004d0cc61e181df03ca065c2c38237066212e21e1c0fb25410e5e2c983c0867b0cf40c5839711e10f06204840711ca0f041e185e686b3134c4bb433d890e101420485b50a7e400442b85d70ba6164c2c884b511ba0cf41ac83db11ea25c41af88bd09a625ea1afc4b711250d661ed8982867b101420485b50a7e21143d381c106b207641e1833d0b2623741e6835e897305e489b44b781f613da25ac5070a6a024c2b04487812626421cbc18321e50d7e1af89568127024c4a983cd096a168c2438409080a101c2e18181079e55443a386ad0de6179426384b703820e5c2df84b9097a235c4c588250b424a4a1cbc7470b46170c2f284b7079e121c4bd871b12e623442d08396896f121c4c484c72aa21bcc0c086ad096e12e62048405080e16ec25e92a30a7912deaa886f311da1024202943b0306150c420881912b2131c25c836911650cf620484050679024e04984b712dd137e3148431a45a19a21fbc893240a248a049c95f0126139c45d897708620fdc278443181261014289409389be23741eb891b12be4a3c21883d30aba24fc4c4839b06b223c48798893030601cc27b88bb060e024c9f944f781ee05e471d44df92be100c2028511086215744c4835911e243cc449818300e6137c4a5819709ee22ec07b921d004e109472b44f78b86044427b89768a27178c2248e728a23100c947874307b2139c48d88bb0162333c24c8e648a1b4a8c26244f78a1a22ec27b89888a1b134445d450989061cc227bc5bb09ed0fde26883f689ef102420284070972205c411883b097e4f7429f44e3888e40ac2f8800b08590fde1f180e907ed12de25b928f098e13da25bc4b709c513de25b88dd0b3e100c20383d9123602ec24088210f360732278d0f311e1138e46e8999246e525449f83d11235137e20484050df24f3425085428973100c202808908c912de25a85c3090e11c4201840513120d641d388f107a632a41ed893f07ae266435386d71236167486a868f0de64d8c8d48f8d0a523d7a25ac4870ac512be36b839b0b3a495a243c55d08620f6c46e848712fd128e1cc9179243d128642187fc886310c44cc449f8db6059a243c403081211062cd81630a264cea218c36b12fd107e1768380867b0cf441e853e883b49c4347889d07f7207424343f9907620d21fbc405080e16fc81381da86b316f4a4987a120020d621cbc1c10812101c2de87e9107a0d621b8c3a725ed0dbe36a936686d7100c20486d50b32144456f435f87b623321acc409080a062c29f40e786b203ac0738aac86b32cec0748a7e86af0d9497d43559ea2325c1258efe86a70e6c45f4351a43e4f9c1b5433d880e10243f44337a6ae1c92198c237014d083e6308986835b06b4107432f862248a2192c5c5033a078a190c49714d90b6638f83350dae1bb472842c5aa1e4cf215dc7491cfd0a86150816102ca292a150ca3702c62d42140c2cf00c2087213ec1310f5509a61348bd280230044489426d80221c02135c0110e75094e00886fc84870044aa541038022040a11bc0111ae9032e00880ca8463004437f40138022004a109c011188507e60089394833b00440ce41f380224d820f8c0110e0505fe00892aa82f3) (q (ReplayFast.packedGroup 6 0x43922f7c6470bdd1de6324877891530f841f18a7e8a2f0f7c28b440992ca1022452c593081922661d383e30b26239243cc5b708191a262ca88e48d0703b495d457d971a132c5ca42d785ae1f5a05cd32d25d602e405686830d1215f22eacfb103624ada204c5d508120f8c4414409881229fc45285d490ef16dc5564847a0c62dba2eacb23081217545c58a93253641822eac4090b2220142ea88531f762a648308b94900b16dc2dc8a94878f3efc1e34575908e49c43478575245d1f66959921f15e110263ec840910f221dc59a8805165e16dc2ea885510ba3efc3ff93cd163a07045984877914a21e23ecc879115216442db8f2b10a6208c43b885d0ffe22643ec48ab87c20bec1f945d18ba254e2204c40910f222a659d88a587c2220e1d394a4881322942db83db10f22ccc44184090382294a204c5d708122de2452c5910b6e3cac429882310ee21743ff88550f260f6c43c83d9114a22a495993cd15d522a69e68a2e914b21e444cc5b70b22220e1f0840c90f32e545c68883171e21e2446cced08fa3cda43bc5c927864fa4356887690f316dc2e6874901c63cac356887891070f6c5ca85b714864d041ea8b4c90f3214c41193ad10c121de072886090db2c8c17e8b0290d749cc1838aee825b08ec09642ed8b8e4f0c38282ec8383068438281c085b34a0416c4815902a0ff473a8e25049238e216cd3e927f60b621abc64706ad2036733880d1859098613082471dfd219e6498dfd035e36d23ccc7991e5d18ee8fd863b05a24b5a430c5b72469217e324844290b71c2c7d0479d8b9a3ee40c1879c8e574bf480a455b8b8e1ccc2ad46978e561a5c91942ed85da0dfa428d1b71cb12136382947a909329ac8248aba90871894a25483f8b8e4f0a16cd3e927a60b6208ac3cb022920d62eb9297025120be2e38b39052a48b43d94829946a20045164819a1b62062410c19b250520663d9864f05291ece14a87b30519149608c8d16881f115472c423f8a4a08fc12693e4847f384411f8e2686ab0d542078c71049e3b9240bc1b317f9205673a8e49049a3892408c5f120e520162c9859116691ee63dc8e888fe30f543a446b3902221dc35947efaa7220a499e47ed89a62e52252c5810949094e39982528fb34f3458f475d871e2df208ac3d10229094e33f825282cf163ca23879310aa174c36d857302cd1d3e2698b608ba321543c9933a89b70f5c51c42bb8d5a130208ac3d7022a527c15d89e713aa26944f584cf0b6e174215dc11517ee0f5c08a949f057616e41f185d510ba1ffca26949f0b72175442e87ff252a03941f181d3134227649e693f701da23943ae82f713960e9491489ba85770f5c08a82bb12ce04544d985d710ba1ffc9e692a913a50aeea4f89a1133a26ac1cd85b711ca0f7ca50411587ae1d3c15d84d309b62e1c54e811514910aee1ec82ba822b165408a47c38b26165452247bf8b2a163c52047b988a639ca3dad1f505911d3e2e684ef0f161d3a3d9c62b0cd11d5e2a987568e9f4aa43a742bb8b9a13bc15d478b89a62fac5d247838b9a159a3bed2a9076a1c0472a476d9cce39d4229845b1cb20114616476b808a450a3b2c7650ed31da422988b68ed339a42308c2a8ecb395c72d845b18511d7e1508d728ebb277c4e9899513691d662dc8a888eaf4d8c9028eb88e9f1c041da8e488e9b0624a06474b8cfa1cee052846e8e5341943948701874e0e5438047358e1e39d20d1c1a30336009a397c5cd0e921ca6832948c8e071734488470187422d1a37fc3951599103e20783548dfb129c99584aa8a2b1b5428a44d989a613645d846d19eca245c9aa8f5a8d9f4ac433f42f1a1b6481417846cd803a140491946c7812a41fc03581e086cf085c1b34233a49608cc75446c5aabe27da360c3892111007e00f8ea68d7f005c005817c8d1b3fb45e6466d9732020c50083d907b62c4453183d501622da41cd8161038e1e542ac93d7175119ae1d393812675198e36d871886730ef419c46018c02219a31ec4d30bad0ab63e183e105320ab4a38463187b2020a311c087073a06ea30fc6f11ac50e2e196838b067117ae2fa919c8b9f16dc5e0457d8bf2181a207c263285904b63bd812d248d0b9e2dc87651a1504b631591168107020c5e7412787ae4db2049c09d04ad020e096840f1402020c588830726661fd47dd8ab307c615f2041c11f0b9e04b4049840f14022c4404181270fee1e4c9908a62824f0c1c999408394022c4418385c50b4a3f7485390f30306020c0cb80c5219e056c1d39386810703948798fdd07a62804183847107d624d40d58bd5074e0ed40a983f51c663af43fd87f915ee0cac17380a90d321e2c248877f0ea21d04727823b1c3e049c7268e491c8a1bcc32180830d16247438b45cf825a103c2f58a0082470f8c091457d97824da4559412d87ae298c1e8857c8127103c0498b41025a2802049cb410126103c2e7811f14020c049ae87fb0efe187c5e080eb0b2e298c2d08fb71609187e2e2889326f24e9405286ab0a3a3af22cbc089279d024e2e7840f023e2d045008093025b0c045e082711565024e5a08a0107ae298c9ae87f70f2616840e680a906020f8492886810b8a169404993930955024e50083d714c64d742d087fb0efe131c1e883e10602128c2cb8b5301d604b2026c093009917be04985ee8c2b) (ReplayFast.packedGroup 6 0xd0615d82cd022a067c4f48b01147e4a745c542fd8b2a16e41f185d311ca102c74f42cd833e0eac0db819f05760b3407f93e909960d0451f859505fa1e4c42a857d0bad132e16681b701fe4fa40cf82bb14ae2e341a0c3a706821ff440f85d30b6e2ec21a0c51707e10b360cf82bb06820b32260c3e30ac10d0655283410757165452a434191e6214c42a885d1f761e4c3ff83410bb2175452a4341947e0bf690f83d516950b3615d819f0b9a295c3a49065059a23cc55242cd8576067c42e87ff059a21743ff88531f760aec0cf85b92ab2211a166ca93279a2a2a15dc1b70576067c0128115176216dc1e68a5513ee4a7c58442bb879a067c55285b914aa4d0417e419f833e1cd4362419f857617341a08735022a067c27685c901be224c66181e32552039416680bb11060f7c1d542cd8bae214c42e855710461ffc3a084cb09e1067e0cf82bb87b61cd408a8341036e0b2c29a889301ca0aec35385cd09da39dca6586870d1e02d45e288350112130215dc1150b92078c4e485d70aae2c2c42987410b6e208c15d419f8b9a0d0439a84ed022a037c3bc80e5033e330c16680b5017626ac2f789a4859b1644359899f144228941668fb28d6702cc4e289c30bdf175c166c2cd26e9067e06f86a70eb217bc0cf8a2a8bdf2c2c2db85ef10aa1e4c359477991260d023acc5d710aa1e4c7df92b324e21d644d746b3a6522722320c38d0fc513c69e68afc898311a42db85d710a6208c27884c1106a190435992cc8eb302d427e8cc68e6b0d042e488df036d1ca61ef88828d0729ec3478ab68757268c05a8a1e86830eac1a08682875721547df834107560f6c1eb82d88caf05cc0b6857581f203f401343418b2216e42e983ab068216e44298fbb20c604aa204c30315910d061d583db06821c0a1d5c3410aea195c20488c307561e4c3fb8a99279a2a421d5c3ab0b6e22ea204c5b9075616e420446578aea195c461868390ee0eaa32bc575068217342dc90650e920eac1ea885d0ffe195c52183e3289a28e232bc85d0ffe21543c988531f7616443ec85d50bb115d61a0857487270ee41c98e548aeb1734a2283d10e5113561dd8e55081f0ea48644341879a0d02204c85310aa3eec3c99063116d0d061a08409079e2ada204c3410b22102420794a7126d132e35684ca881f526c534440986820f3c2048591294e2e12204c3c9293616e42c885d310aa1e4c90f8b6c875716442e9434187960d0442a8fbf24e24a1c1d583c914390eae38f92eb0792548a1a0c5910ba63a1443b42e7a47220020cfca5b033e28a216dc091052106de0db8b33036e102416d8593079e2eea16dc409036e0b9c1a083ab0b920fac5dd900d05b50eae0db8409079e2a9a1a0cbb10b6e174c42a8fbf250e0bf61e48b5a85cf0fa41738683079e2eca173c3e90d063a14a538e9f10aa2ddc0c18fbf0e0a4d7c9438b58836f13540db42dba6fe1cf20dbc77905b60b9c0db80b5168a16442ba41b785ce0b6c0db877907562742173c2db036e045457742db88121de40db8341081e02d417e859105ce4a6407280eb24060b6a207c341022a0f342eb88550f264ca45144341868228141d5d50d24e10d0608a89c885b74a1455742cd90a61ab416642d9956e49c453d42cd9046132a0dbc1b7117108ce4368e611a760b4469b41b788120f342eb8853104610242e685c70f0606dc338823303820b64274920307ee078c40a80e501ee155c0bf93630eda1ab42658ad2846706dc338840905b61ccc11983fd005a0d0439a8e4884670b6c0db86710bae1de42048341075608cc2c888151c4a38e4539840f059a0b3c3ac440f90a63eec42443ab8e6619c42eb88551f7e16441d58829081e20547128e3914e60b3416792ba881f171c2c883cb0cba1e7446243ab875621341be865727450d062e684e885b706dc2eb88550f2610242e6883f04660d04207831d09d2164473c8e2505ba0b6c3ac88b2881f0d042e681b7107e08cc27488ca8683173420481b7107e08cc33885d710a63eec42484e9102906de3c184fb0bae21547df8853104610242e687790b8e044411d831f036e0704274920307ee078c1e4939101ca03dc7338829119638940bf86490d5a1d2c01480910996162c4068c2d0a46103a0dbc409063e1e0c27d85d710ae15642e6877909d222f446683c9119e06dc1c1834100fe023c8c4855b030606ea1a0c14d02960284902810f00e6156a0dbc733063e175c42b855910aa3efc2e385911032156c3ce8183105e231c03f8725037606dc1a083951501233e20488cd0e6622f42e38591075e20643ce83cb1189233645e85cd09d2102418f85c7107e1d0471c8e7911960b4c84e8d1a917b10242eb88551f7e1de445e4819863e2064047918723123aa2465ce391cf20b4471248c7950e259c50648c58bae230e42a8793116522fe6128d61035e371245ec3c9105316444148967163122ee53c92b3141122e62e684e91cfd22de49b92b315fd1e761f4879c916b0e84a3248b394f64acc505486d9e3e3bd41678d4a90d7529c54f4779879e1022205c1b1081506561f381948bdf1644795406580ca17ba033c0670ef12186436811110d5132e26588608f171e2c5fb47578aaa1d5a362c4d90d890c2e12d830a8c630454318427d80d609f2285c2730a1507561c281d491630f8c97648af8b82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x101a2d9c5b70ba621543c9933b172d0d7e1ca835e881b558c94f878686bf4ceca638793030621540f185b32a71047e2068b1908761cac2e5840d023e0fac2e68a3907b638ec1af85b121e61d24318815301c643f4329914527c61aea318c3eb0b9a1d24318472b881a1cac5b04713871e20ba318c3eb0ef90dbe5b0836f16c91036206843b07a628cc1ea871307d617343a488350c6221543c98fbf1f621d7456f8b3c906b038c87e86530b9616542d592fd221218c433e92b110aa1e4c0e680a90a3212b23aec163167d1c4e1ea83970b920fac2e6874901c61c5438993ed16791c4e59f8b2107be3f7a318c5950ba622142db8b36881b047c206843a85ff0bfc50c440d87aa10343ae83d307a20f843188713114a16d4531475d87d61734269c7490969103621d83d507d617343a4859507c2134c83285cf0819134e1f585cd0e9243f4071865322960fac2e6874901c6172c1f0871509a61cac3ae92f71779134e1f084d30b6e3f7c5df47ef81220532395c3e10b6e16542064715a07e11ac395471394ca16d4389835f14d118c617d8a288b9f16d42e745d185f62c52269c5d117950e5e9f4883f072e1c140d08381075a228a1b7c5b70fdd047e08f8b1906de047c4e7436f823e0f441f584cb090e134c59d411f823e276c1b7811f0c620f6c51c46318e2a4d7431887fd103e2212417c6f924a50dbe08f836f13ba164c1f0887913b10dbe180836f10ba1ffc82f436f823e0c041b78593105d0dbe1b78b62905f3eccaaa8b4e9053164c2ca8a3a823f0f5408f478789a6296a31ec5b714b513b601f90ac86df134c243411f87a6047c1f0836f0c6216d4a4f840c86df49cc276949f07c20fcc3fe881f06de0faca4f8c3f0cda1724012889326f2029481f89f90b6e39ba276d49f07c227f42db84ed20ad047e1e9830107c21e1c2e683f30ffa207c414811f0b6a18f44528a5c905300942e4889326f2029481f94371f6629741b88a588f0f165418083e107e61fdc3fc87930ab207348798183090e0e9c9d047158b2a3edc9ae87fd103e3ecc57a4713a86e415a372c59520ad1b8635690ae8d8b0f8c4cd44a38b42128a359c6d70e26221c444883b1f7e2aaa0eec3e903b90d1e19687f70d661f6c1a346b38e361fd43fb87e71f7e5092157d0b3055d1ac688485f11fed1a6e89a906c8c1b12dc901453d8a7a1fda126c13b1125092e306824b049a098c62a424b9dfa092c64a4695850e0eea309c07320864c5a306cf4f18da093c7714591801a002c982456f801a4bd215ec153057902de1ec80b6883b04cc449436b97aa1bc21a4c00b02ed0d1606582ac85d305840dc82e90a8102de05b83cf17350cee6cd8d970e163662174c6c50f0d09ae70a906d1c21061e0c48395298d02de05b818717060ba413541cb87be0fb40e587f685d32f0c16fc5bf0981061e05b818704d7531455a41879626061c1818ae705ee02dc5e185bf074e0f8c95b87f51f764cbc914418d86760dac34a869b0dc207cc135418787c602dc1d383ed0fea3eec9988bcd07aa20fc3828b6b05d2107205bc0b717062c4c5a1859107c20e3c1ed8a672aae1fdc0e58828816f0d1455a8b430b222c4c1ed83d514ce0e9caab87f70f264cec5e481c1179a1fe43a885590fea1f240df85cb06ba0a641f0898d16d6058414f857d178606f405b80ab030606340c38eb90d6617b430680e50de61edc85782df25e61abc35886130e290d165a1859107c251dc9c78b42839706fc0b0832d03950ba61f183ed0fea3eec1f584a30ad2076c0ec80e503060ba41be922907750cee9a5836b020e1b9435c826a855b12a4255842508da009a14fc793039a071c2b782ac83971f6c3c981cb038e0d141a4856f05560a7c19d46578cae1d62414c3d516d510761ed8a6685d30ba418b841c9033167ca2b459185f62c4a27ac59120c1127e884874085af0b5c76a4195871e06520f7c4f5093d07b60f681ef0fcd20562d191508a2b13d428a47558eaa0022406c303074a0fba3f1c73f0e7a451432992fd0e121524958479d87b60cf21e2c79d01050b961e282e48fb305a4164479d8b7621ea3c1d46929791de605d93a925651ca62ce87288ecf1674aad4759862e48a23a6c59f03991cd681490c3280d100637684008e530bec1f0955a8e070e242a0c541243d180e301921e8d8b15ac3b342cd926a1d2c166846e8d671d0498f83808d0f0dd48794489874e1222301c161074225a22f7c38d0e9917663e490ae8bab12842a245919f7a555a2bec39928c915ee02b87768ac3039c4e7454182c225a217cc2f928110cc62bd853e82f30f0c19880f7097205e40638237033a4922278c38d06d913b61808a0489b329ec1818a728997218496e443d875a0de221dc0251121102e113892487570f84a264367879e020a1a0c1b11e9902e621e843b01710aee1f282ba859b180c9b140c1819203040ce90f285770e441b341b7831e1be42a0419fa4e22c42069c3e92a9d0096166819f004a045406986c5090e175c42e87ff279a278c1838afa81a7034c1ed82ba804b06dc01282cd033e259444183e315490aee15d8702859b0aec0cf8b8c81a70d04166819f01a626a408a8a23060e121c2698a5081a7067c166811506820bf41d592a90b2a0e9c06986a915f6136439440d393c6034c4fa43ab822a26dc53b929d1545) (ReplayFast.packedGroup 6 0x2bc0698b4c84bb0c1c53d4167858a10ec0b3825d07b60b64395836f080e070428b944d0fee1e4c9568514880f298c2e7934086df259c4418a630382145a16cc0af0b260b141ed80af12ce290a12ec16708760b1419a80af0b9a0dbc1d082d904ba19b40e083b50f1650c212ec3d9099e14d451e8a2904ba101c24344cfa1e6060c1d0949f0a8226b216cc43b015e17341b790f30306059c1d08335099e0b6433681c1076a1fb4a1842d9815e0b62267d49f0a82269216cca3d1485059e16283db05b2059c52f93410b6e2ef20b3c3db0742059c0b286db0c7a133a16cc3db05b1134e4ff830716190b6605782d888770dbc21d84d3141621dc9a044d387c60bf428a8882899f163ca9c88e510aa0ef4a37443b815e0dbc21d8a07100a4d0221dc0af0b724d04521436f87b60b1216cca4302ce2e5a162c89107420cd4057872e82eb2adca7a8bce815f0f2c1e78051015e05d45b084cf16a905d60578051079a20a41b7805102ea10ec1e684d3298a17345428a3915f216e474282d9058a400c42a815b16ca1b243c98fbf0b56073439380a90d020aac9ac953b0a32122c2fb856486df02bc1b7417587960f3432281750cc701445b08a39253a2be2322c3cf079a1a8c32286628d470f3c1e6861b1409134e1e780d3015e009408f83cd10522a141f484d2815f1b8c35183cd015d1b8e91b86a3879a198e534951d1789191691b9287113e1e1c854461ba46e26b21c2c385284d0efe85c820b03a10836181820d03ee0efc3bc45d387420ba2201d02b243a100a2a8cd312056153e03b8144815f296c0578a4c8a2b296c2678a4c83bf38ec06781de8a17447c35b801089a74aec0768b60893b2d349e68b48855b16ac15643458b560d1223fc5bb08fd124e1d0866288870f8c1f6441b8b321452206c59924a90e4e2df949c812f1b5c04b40d3866a034a107c20f1c1d0b9e36b82e686df01445b6434f8db62f2a16cc5b90fe2174a131c68f1739097618389ac84b319c4762424988122be2117c36f14fd08ae3a789da83373d141538f0682eb01444ed416f85b22a920b5c519091d01461e8805080bb08bc1c040518876134c3e1833501a6014418b86711d120c6444883d3081a17342b385ab09f601740b78c39028604f412c92191caa386c0b595290a160d3c299416f84c6096c72a834b1c35014619a80d309a60f2472188910a6a1f0c1e980a7081a17342b385070b560f5427d8051045639fc0cd921502ea34340b788210aae15442aa90e71ae600b4739846b0c8a0924a95825d1d120a2c141942306b61a8c29484a884bb115c5ba8a4f10d5092673f8d27029212cc03191210926110c7328e91101e186c228803b1d4108ae02884d31122173420687c307a60cd406983c90ace13ec2d58e43014e0b2c09c813f1a4e333c04f819b0476023c0ba814f1a1a05bc224855721ce35cc73986e308d6122c0198b930a6638c4373822b00e9066e3388e8900ba092412a8e3104d2386a02eca1914e60bf4568405189a622442e6840d0f860cd406983c90ace13ec2838e43022211c461c805101ca03f402e8e7f029a032c686819b0aa2155412e91211ce608ec73284590e29017619a80d30f86134c44885cd081a0f242b3805101fa039461c85ab0a0e390c053811108e20e4c11d81751a1a11248738e7309160174732845508350e4e448906504b9014661c85ab0a0e12740a581451d22123424c903f21ce47bc732854f1bae39cc018861b005a1154028917284bb0ee41c98e5504ba243c92292bb07ce2b32053c0f908da030c05341758196009c21281750122014a3fec18f03162a423e1c4d30f851fc6a2088548b03160492747c38b9a13bc3c58e7e84b309641318e1b187204f490c4261a7ea0984a408f288f7f06c440b477d84124f7a346cc390d1a39523aecdfd1e9a06c46da440d881a1cae29a88908d1b06d46b944d38b9a0f243f8449d829612740a2440d8792103419a94c501a5103633685cd07aa134a069c3c907a2103408f802507aa0f4c06945939712133c5ca40d381a6164c34687c30ba20fa49cd949281a7034c1b78c3f10ba1ffc82f8a988e2b017420d46e5a92a29ea206c3c908191a362c98595141918c60a6814900d602622ebc149246205322dad0610f3e1e4ca6992788b670344164440d823e16cc1e985b5081a0fa42dc85d70b2a1b9492282fb01da0f4458545d7914a29a2206c11f173a164c20645b58b66047c1e985b505fa296c8308fbb0fea22ac1ec8a288b6b16cc08f83d314861654206c3e9081916ce0128ab3004a17342d9874915322adc8328a91279a1ff440f88771cdd16ce012811f07b20dbc54c93330ffa207c2eb8a9f099e2ab2206d2bb01da2e521b7ca9905f629ea08fcb19079200941e98b2314fe0bf45194025823e009458c411f88762244012840d023e0f341e78a3921e6060c44980f7255207e42ca8b6116da2d242db83950ba655741b7885502b616ac27d84251f7e4e9c29944b795f22d6c9388b6c83bf05e425b816d03be4f840a3440d881a045608a8890881b00944ed85b3004a10322d9c3cd023f009408f8b4c881b2d8451c88d915f1101e2e6840d0b6a1a321e0d41329790d7e1e091a926c5009608f889107920e5c01283d30b9a0d7c1ea8749080d0d7e3df8a430b662dc41af8b90880f172c07190fd0e2a)) (q (ReplayFast.packedGroup 6 0x50ec0818197214e01cc2d0889b0f2a4bac340822d13b63df4188410385b2075c54285c50b46429ca1d80730386081c5b48b4906d606ac49a86f9072a13fc3a986c92572122c8a840b98b42081c5b4871f07d60e9c9f68b6501722d241da849d07be0cdc0c786f90ff2525c7f086c92aba190470e855901521a040ad82150cbe06ec03f824f15920a5414982b5112e4d64a9140b9a7da2d940eb8a85040e2da41d385a105b2171449d90f3112632a40c1819701ca55740ae81030fea1fdc3fc88230f263efc2ac81cd25d63f2434086cb040a276c5b085bb045a2d6c9ea8475017212fa116c4e7068908161d393f316a9040e0eb8a8521e6065c0c183a70b420b641f883f507c20bdc58c8fff0206276c354896115f22b241028a9716aa1e249f9420785b208b428382070e3e08c451c817b02c61bb436a8dc08463075c54292a90a0e081c38f83cd0dda1c041da86d51ead081e0eb8a8505b21d1c5a6820716ca4aa4a9b8b48840f157416c41d7840e075c1038b4d04620b0c9cc8b68858728e416c855d16ca05eca3f4207840e0f2c16189db05b20da42e183cf22a254d45b685a30d4e548c2008b64804b009453e40b7804a02da274c02511a5139601284e489c30094a1544dd804a50e2266c0251bbd130e012900a8927009426e4481804a2f3221dc02509c1107e0128bc2881300945dc43bd804a2f22197c02517590b0e0128b6b03021ab41e78b6d2aa20b0c188c3cb15f10b0e5b08231147216847be879110463eec074941b16921c145b484c316a908c61ed83cd169a2db41f183a725ee0b0c5b24207804a1d1c5b541d7840e2d340eb80250e862daa103c025169a2dac103823116c9081e0128b6b0e862db49f68a3883af0f8c5b683d715f20b0c5b292f715be4e141c1838f112a0bdc17d840916923eec58c820703ad0b0e0128b6b04634e642ae8b68845b15745b242078b7e2d820f9c02516d615745b4943b03062d8423f8b54833b4dcc7e340ff8776432450a8d6281fb04040ce40c986220324a2e84cd0192517418880fd01fe0cbc90283d707960f443a5822703e60b0c1168291012a15d420f84ff077a1cdc010874883e70c4406482c92072517407e80ff065e07cc0a6945d062203241648207046107ce0f993ff012907ce9028765035a097c4f740ff81fa0cbca2e80c906220f5c1e882050592089c8c286250c5e18b490282cb05220244020823b090203fc3b68e0f10a239ea07fc49302c2276c5aa84d716b503f6064831128ba0cbc11384eb027203f41028595059103f6197945d09d604e407e80ff09d2032418883d707960f443a582270aea15941488295040e40e40f98381203a055c20f85db0bbe120c29941f3a91607cc0bd81550b4610ea0f9c50303e51596188945d099b192c42186688463089c13f82308927124c4d385b71351124e2498a4709a22942249c4d7099a29221dece891cfe39cc22b83bc890332c46b08d5f1ad2242c6b5441f82f620842b143bd9c363a246678e43207638c209acc39023f06bc6b940c987ae0cbc050945d0e96089c1e5811f01fa04d40648169077a068c20f43bd85821d2439987370702055c01042c18aca03662e180d90bc9047e197945d07960f441608311044e16e4148828d0b8e0e0c32f80a90b9a047c2d0949707c60f141de923716b50f1630d89da877b5174356832f01ca14c491b8b65150a07041e28b60823f08ec14d811f0f2e1e543c9881d0ab21d443fb83f1077a2eec5b68a050b3e124c0b0943f178a4f5c23484cd232a12022e6ca6914721b5c52a859d24721c922e3ca432136011c02585b9240a13ac5a681610fd62e222dcc0a10262514a2dbc4d7099226aa08fd44f023d16568c286250521164e18d87ee8b1f37342248e668ae318948c24523a2f24cea28ac7b30ce1125e0128ae6892b0bdc48282a7055233420fecd63256a14a472841139272436c6138e4b08c2391449c81130a2a3452089d2471c3e309c72584611c8a118c724893903fa1edc089829320723acc24a848b23de487483c41fd8c7e016c11091b10596393c32a9189088e1aec00585c70be630f2089c773206e044c704802f03fa212c726829b092e0c84964862f25961a94291800b0cf61a42089d4bb232e40e465e829b08e2044c01594e883fb00bc0fe884b197a0a6c0a0887d009612643ba4515a18617c4224910320f1136e0128a66899f297c3898936845708ac39c441f907e1c1420f448981460372243c48715c61b5c56344878daa1b6c565440d96522c5c58d840d16590cf619e81668437009410d433d804a0cf221dc5db0b150d1e1ef8346881716743104407804a2c4a1b7c02517a10d1e1f792570ae20d1a05ac3070d1e02d447b927085fb009455a42d9804a2daa162c5c5274a433a124c0250f3908ae3fa8fbb2779077e0128b8282cf00945014115804a2d0a069c025173502be21a8f4080a318340ef402580a2059c08a8025015e531454240af82ce2d842db80af01a622645b64115815e059c4ed811515f20c1c1158486823f27745ae93291475034e057802502ce034c1ec8b61074e16dc1ed8a390b2a0bf43448489150a145c17b840b0491034e0b383db07b2198c4ed40af82ce02bc5a6402582ce034c0128a8505b20b140698167023e2be41d384f516c10b6616282fd01a6059c26d42c582ce) (ReplayFast.packedGroup 6 0x40c1ed8ab70dae0f5c1f581cf012e05bc04d822f0cae136204bcab70dae0f5c53d85c30b5214d427386fd0a5a14ac54f846b297e2ab434084fd283e10d404b84471d920a9467941ef83de2ac49328ab683df0e9c0c58599068a2f2a0b4d399141503f6081816514bd01ce29a805300e6142403980fd0a6a05a45e58a6902f208120b4c3a700e603f444990f301ee0b340cb832502d205e42bb4169a1e6060c44980e50b8a32a47ff8a3314be296c0f785a30b760b542c584f30a7e20f40b48fbf0ada11a4393840d14a90b5652d85bb1ffe28cc8798183112603942e28ca908ce05a429f85450ad61bcc9b186ad0e96131411683c7104905a642088450ec21ffc25f95570eb6131c514816905fd0b3603990f30306224c07283a70b8a3ffc29a89370df208142678a3314b607bc2d185bb0a8a24d4420884508ce1d843ff87e5098a1d6c16884f0840b43cc5ea826d112603dc2e285a91c760b320f7ca5b086a2932039c0fd0a6a0fac26d83bd016e0b643a483d302f20dbc0818937076a1b5c03940fd87d607bc05b82d90e9203f41b741ef83de141c2bb41ef8a6a24dc38985c51ffe141c44990f3070a03dc5ea8a69168a090c1eb83d30ba2433c08186ed083a059436d8d8e82cf02dc1b7405380a628141ed89ad07aa040c102816703de27fa102c053140a08141e789ec840b08144dc8a01255227940298a0507be173c306816782ce08144dc85c505aa060c0f142d582ce08144dc8053140a15741e789ed074e28042e283db135a1d0c39e83d50de6040c156c2e90ad21502039c6f91eb21b0c7ab405380a601cc4ff835113da08144dc83a701fb4ebc929407382ce08144dc855d140227cc1fb82d51ce5014e1a889ed00a627941c783df0b9a08144dc835121e627b402989e50306059c4f989fb279a1fd441d855d14021be423f4053840a26e41a890f30306224c4f683a7078a1b2436b86d5020627fc1e989ad0b4255740ad83d1139252544fb89f300e61a0439393b91fc2226c05483e10ab2273c0dd8c4d01fa01fc4df842500a501ce0b38205137243cc0cb85c500e6144ca30804b0bc61292039c205137243cc449807302ce178c15643c5840a26e487992a914020d444f683a7032e224c03981670b8a0f144d685a907a60f5c08189c924ca27fc1f389cf09960f8427b8fcf13ee1a0406294730a420b121f3c2051372224c87983d7139201cc07e810113f612e405480d513ee11a47fd84c913e50f161a889ed074e070c7e48753078a3f3445086f307c21ffc4e783f50f0a0f44a64435182ce1d1c1e481030dae0e841e689ad02c216841a8924d13c90d461e481030dae08144dc83cd135a05840b3943b0e3e55441ba83ff0db20f2c4e4897d0a0627da16ac43513f508162e382d5140a0814500818b06a227b41cc834486a30814500818b0b7a171c0b383cd2aa226b437985d2840b16e44f68205079a26b2102c62113ca06241f385b913da0b5450285c702ce168410283508c43059c2dc89ed0c371d1c83245b982ce0b5450285c706a616e22fbc189068b1b5c1a242d58b8e17dc1e789ed07320f8c30d82d51401186e1e789ed07c6059c1ed89ad0aba18367ef89fe8bef05842e7c3db13590d1695b88b1068a1fda2e6d2f713fd171e08185c7079227b22e3c10307aa28141f18167074e4e6497b8a010b7315744ff45b781ee224a2c9c13911250b8e3e682e282d305a42c94515a1e61d0c87e85570a13224c7ff85c50b4e4a3c3a190b709ce4d942b1874b0cf21422206c68104590ede1e483b6846f29b43da41d18b8a3ffc95483852722224c07b81f921e606641fb8ca90b520f4c11b8701076a07440ad804f008210346b2922d0a2a19a412685f30c4a23044574577a552158a1c2c5a70e861f8a0eac189070a07543fa8577284116661cc816510c91656a568b0e8acb1be435942b18f8e0ac2299cd63184e50f4a214503a8e606049b286b10be616942e190a7274a504c8a88c3d095913f62f8941c89cb36ec70084b783623d4224ed079182606d46ab44018d062a921b5ca2909fa29521a2c56924850cde91c87208623393461881b51ad90b661d380d285870ca414ac0b70e9108c67398c3908aa3992103c0d1095247d42d941f3822a418420f41d788be139202ec70700b9040e0578b6d016a0f3c5a640b9815e0f6c5b640b5816a276c16c81d7150a02bc5b683a707d61d0c1ec90f31126038c87e8af915ee522ca1740b585b2075c54280af16da02d45ad87432aa502d60eb8a8505b23ffc58c83e1015e2db41d383db07b228e49a18af8815f081c5b482d903ae2a142e280b914720f345a683a7015e2d942cc87130daa2b7c5a4889b106e43cc65483d71fae065c57c815b219e08dc0628b5b016a276a057cb6105b202bc2f1820716d22d5421a81d7150a0b6405c8a3907ee43cc1e68b4d074e171408187412916391a081c20716d22d5421a81d7150a02e451c83f707ae2be444983cd169a040c1da817913b62bdc18393b2820702e451c83cd169a0e9c72340af83ae2a1405c8a3921e60f345a683a7040e2da487e844929162d840578b548173070c38f82d901722d340818b650dda05ec36a81630e8e3702081c23103ae2a140f981030e3e20f47df83cb096d040e0eb8a850462040c80081f284630b64102c6f32aa1040e16c81d7150a))) (q (q (ReplayFast.packedGroup 6 0xcee2398a9f16560e4c5d242bf86264e3418d906d027605040a18be317e2095c23e8c3105724c044758ad884d71da48cc8655299e19f403a4057a0da30bc6628d1d00ae0afc3b44057a0da30bc02b829b04ae11f474082b9260209ac4758776857f46648c484490aba50d41cb424186360c4c0888e790286050409d84e7049a30cc6648d21048211843388e828483015c14d825708fa3a2c15c8e150eee090412d8e2b10b23a0a12bcb25173e03b454d4253a2c6096c741423588ee11e474582bf1991019e09b813d0286044473c8cc91a42019c01b8479013e374c05e805f0ee2403c2f4860a80cf044409e813700da3324690803708f2027c05e8771201e19cc4038cb31d0645748238e2b1cda11448cd4021846a044c18d831d004204dc022951f04a6157402c852b07a2019a0fec3a70dfd019e3388045013201c48d0840f01e2095c7248e4b1c8e387c0fe8dc708ae019c3d442578ce208fa129c021008a547c18d809921b20f5c189831d23ea147ca1a938d0c52158c41f83b906b608fc07f4021846a044c01083d706360c4c18e825723ea094c06885a5028e19c42b7842f1f8a49649c6907d021e50d42b1883f077241e41ad840d2191095e11a831b063a168c29585290a32095c02c9489081e41e212bc5190a56044c2ae85a3046a008418d8313063a0344211814701b217742c586cf08da4bbc12b83b920f20b561d383a915a1095e0f88380846b044c010831b06260c7421f82350ce2178416a855d1326095c21683d10776103c1e342d584a603440a3856f262e496483e425781a2184c0a34235863610fc0898021062608d416a8253885647f42c842358aba0362089c5e306360c741e884d48043008409d90a68043008418d831d00b10086449831d07ae04dc07d85b702260ad42e2831b0626044487982bd0042168c2ae85290a3219c41fb94890b16103c23785fb046a095c2414021a1e610a42e285f50be6422c237802126c9044e2e2831b01a20fe40a380f70226108c21381f90ac5044e068831b0b8a0fe40a380f7063a044c20483b882270f5c87982bd03064a3c068831b0b8a0fe40a380f72aa619c415a8313063a094c8a2873307ce095c08942bd8a560af2089c3d1081e1bac19d840f142a15742128325094a05840898ac4894b284c50d8a11142e283c2dd856484a743cc068831b0b8a0fe40a380fb2aa619c415a83d706260c7408893630cfe094c227823903e2095c82083d1081e120e2418ac902c20aca241cd971806364c8f68d7888ff392c72384e91a2910360a392ef04ad102619284250aed0fe609b843f03c10f9e4518ddd028d0f1e2f891a10a5641e49d1903104ae24e456c40ff82f603fa1a8c3510da2245c63943c59ba230c40d78d6c872f373c0d78d6a87174fb45ce4379985e39d422f8e5a85ab139c0689553028e15bc16a43518da20d4422f845119010d4663b84591eb90d16860919900350bfe07687a303b90ba62c1915e85ab1694a9a857f0b0e496a166c1ad00f10ace521809714c50ab62ae8b96853b297c36a8a68832b0da440a4079832a01e408141e787f23f5203cc079171a10240f3943b03060f3452a83cf1776168414e870316f10a7603c8b8d0812079ca1d8183079a2954aa886f30c362edc1d082ac83cf102403c8b8d079a2954aa886f3079e2eec5528195020651243c887e1122a2de430d8bb70b7a062c2e9419580f20f245c6416f87a6040a03cc16f14aa0f6c5dd8195176e01e4029896b074e4e6455283d721e6224c584818301ca2ec418383d30b760fd408186b30fee1fec3fc86d70dea1bdc7df877f0ab21d4438c87230b2e188c30886670d0a18020cac4090aba06545bc83a7176a4194261835325ee040c1f18397154906565da816f14aa54dc0ca416f83ce2eec0b78409098641945bc855d176a0e2c11741e782de10249f6855d176905be0f3816e845f0f5408141e7874e01e402984c30b421aa40f78b0882df2edc9cc8aa5074e01e402990fd0de605bc156810307aa2eec2d086a907a22c220b7d399154a038c20485c30306079c0b783d9177607be91b81d187a2040a0b7c1c300f2014c1f58b0901be2bdc05888ac80f3102403c8bb50aba2edc0b7840900f22ed41d38ba10aba2edc0e88fff0a2a43cc5998bb11776060c1f08435246e0fc408187f50ff220ec2ac847f189a1be456e809b16f101e6283807903a24cec3cd88a108122b7c5dd84c30a2a4194552818716f1074608883eb081229541eb8b0900e60e9c5db855d176a065456f88a10ffe555c0e892b7154906561ed8bba82df4e64552407980f22eda0b4c2fd27da48dc55881030aba2acc5568a9f074e14d42dd843502d2026c54887fd279a1be42ea409b875a026a0b4ca9f14e653e4338808b1cd234c4617409b9c8e11242978378812f0444039c073012e4e6417e409780e614d41f58097126e06a43fe838d0df2065450583d302060ed46f5937d07b62adc85586d71bd1025e039805302d20f6c1d383d3020607bc9cc83d302060f6c1eb83eb14f62adc36b809702b638ec867816f080202a444d889d11ee1f743a887c505ee08bc26c829d0e321d6411382b30cbe04c4934409787a6040c1ed8ab70dae170c1eb85a907d6025c71d90cf0d4e05bc20080bf013636f417b822f09b2120c28d9275040b4ac4237409787a6) (ReplayFast.packedGroup 6 0x56c2d59359084614420acc019077104be1eb84da81f3029428e401982ee040c00c82fd015e034c07c8053083e4ef47dd87f5132900660578019022a05dc08180d307c204bc0b383531fde0ef40bc84da825f006408a81770206034c1d587f90ea215641cc812f02b20ef491e81650de649740dc415980a60cf40e083db02b107c60df820a803304bc0f885cb0032237c02941f183420bb49f44019803209240ac401980320f3402992a902b1071e5ee82d682ef137402980f9816e03e20b8c3a1020505660ac8089065d056626e81030742056424b84db09ba040c0b08481025e358c61380410de205dc6e3801d002e062c99c82fd022205c20acc4db09ba040c0b08111025e08ec1ce80870a6504be09780d3015f02bc0f88052815f086c3a280ae825f0e0c097805302b20bf41f192b70fea3eec0e3415982b243ca105c0b1053d071e9b4841e82b304bc029821b07d61d2426e81030306056426d81610afa1e243c981c701620f64203415987d60922097c15905fa02dc1f58749273204ba0acd0f3016e0fac1ba93aa81f302bc069874905b2395407c82fd292204be832848081f31a1c87e40af86de03e41e480ae81f30dbc91b812e81971d1c00f40a7814e485406587ef004d0126273852b0951007e18c8fff0032007c1db8229041601242d284e72a6a49ac17485850352129c0ac80ca80930da402440e1a04640a2024c20b063200641db8229003e0f241ff83cb079a0f3c1f5823f009240cc40a82310ebd01260a6823901f203840248fff2196044416d90db06a21a9c1e2824120e215743af42419b9237146e1830f1b9d08fe18c83ff00320edc11c801f1ffe02442ba823f0aba06a4924423f87fe158c941912f2aa108e617782730295082e18c8019076e08a400f8fff041608e405385a509ce54d4013926b0b0a521211cc20b003210b421585f50be2157438495508417006418c83b70122012c1b4814c8267062c0c78a8c803f0c6400c83b706320f341e4817b0b460ffc45385c322a254d400f874b05de0bcc1398ce30289007e28e817a803304b418c81f1079e3ffc00f83c9079a1d1c38283cb0b8604cc1ff953506e60dd435382ef003229cc07e820b1c06062c50b401987961d1c00c813901b1082e35381611d2238c47218d7301fa08f41058e1a846b1b5c1a741f182ce0f241e681f109b504ce1d794ae803f554405b813306dd00661309225003e3abc11e8018826704cc0f9c3c903e348dc0574133aaa204be1e684da825b0f240814113892a337a07ec07915721a3c57440d18c8645d205ec10302c203f2049d3ef2365023611d809280cf167c301401f803e3b7202cc3e1053214f4aab405786ee228c3a040259e9e3d0c23d8ce88043380464b81af1b7500460028a5a800f07c41bd40038022000c18d8313063a0ad400384968023000c18d8313063a0bdc06980110746125a008c02507da1fd47dd81f305f9001e0c9841d049a0b0c071938d07ce41b40974003863619c4001400591520fb43fa87f71f761e4c99d8ab1167a41845de400382260c7418d80210022000c1d48006800700440018005026e04f4089928f063a0c6c010811117120e8c02c4003800a170c08983130636008400186ad0cfe46e402b869d04264dba02cc079035a204402c844b08fe3922003c059000d004618e831b15b22b44089831d0636008402c83a7000f3924725845d1c89001600186ad063a0c4c18d83d70042044c2e18011251e00140038ad880230c6c189831d026602340a3865b0e81001e1bc8765000e4304a7c802d10722b4450c8ae90e161c3c7e640078eca19740994005849a171418e83130636008400186ad032643cc9b18239089e19c41a88ad911d604b41a583ba8007170c010831b06260444002800300ce001c12080bd1d0608d488b862b1c2a478c12988071866004441881372a0a124a05ec4c7251e0c6c189831d053604449c6906d01a246147408477011a0f9c662803729b2201c80780bd013e08fc68e406780ce090672f869b1cb5019e22f845100224e34033906d185d019e431918b1cd100467418c3322ba39b2003c31b15b1000e002831b06260a6c008845d0482000c1278ad880071174088813d00ce332400180072021093e6198253056a3852120c45d06362b64263865f08ba0904189938d251e03448c28079082211dc15b8c3104b6384a068c31b01a20f9c02b424186264e349478021063604f46ee826b15b201e402bc02106360c748dc82b900ad08fe09b813380b2491a046c31b063a04f415b8059217d015e02c823e802300140108e5f098e4a3c010831b00220234614805715b10236189938d098e044409e8137032637741358d171c42095c8dc92e51cae12cc266401188c6115c614918b1cad00162e1802106360c4c0028e5f1cb24e340a1906d1852396c02b8ad90eca178c8cc85470bbe4ac4008405784b60ad470540058042090402b928f06264e3418d800520da39d2002c00508c2114c616918b1ccd0016189938d06360a6c088813319860f9c01b8e2504d64c2c403880b201e1dbc05e8005013e346c09b8c2d049e0232135c471230a06b2099c29b022204f415b8133185a383c68d825b0af5015e27380790482139c1268313271a45140a1831b20da04441eb81410276015c13582bf15b2096c19d82b5196d)) (q (ReplayFast.packedGroup 6 0xcee1ea8b14865f0f545ce432d8542392a158c16305610ca63bd8387217d0c9e2e1801886471b545ce423d9e2e3bb411e8ec2803f119400f431d88c2007a042c085003d0c6e26b801e8627134400f430f8992007a180c45f003d0bfe22e801e85fb105c00f40818102007a17ac45b003d0bce22c801e85db115c00f42d788aa007a162c453003d0b0e228801e857f10e400f42b9886e007a15bc463003d0ad6330801e8543199400f4177a04605da103c003040d0a7e2df82fe84930f341244237a3fa08da0ebc03103ad034609884ec80c301840684271800616ca135c6290a3d098634f869683970e340e5425b87320e3456042578b52433c0208fca84a7298c7e98bce849f005c1a4424193261bc211fc32300060ca211cc3670cd908d6153861d059e0c343e987d110e20434a8040898112007a115c5a500310866048808f004d069e03690a7034d08362ba82f48407003c00b809883fb1bbc81441f18ce2041a00ec01d002e043a033c0790566019c08141df9532062c5cc41d58b3e0fec0e441cd803e1ee473241778a5e45a41774159886a007a093c3a903f9022e045801e820f0d4400f40b9882a007a05ac5450ae6150a00fc0b517120f3c00f80b9149a041ca248bae820f0f2400f8019017229340ac85a3020e49ec4eb410787922d5c1e480b9149a007c99680b107962bca041c1770031007e1e780190e8e073454f81d500321e447dd8127020e007c04191f700a5041e3c88fbb20c2041c1e48b16824f041c09341d58032157408381d507922d5a0eacba70172498452641cd820e1e4400c943b2aa207342ab874701b20da427541cd83021ab4aa886f3214e0394a1d81830b4a05dc8a88557098e020c2bc812787922d3a083c1270f2a156408383cf003202e45268bab116a060c0c5943b1541049e00c8747066a08c405c817b03be35ca083c79b114202e47f28a4c82031d1c00c40b9816a0f345c440b582022cac1f58019020e02d405c8101264e049c2f1822b0b8616941629473274a1bf2093c3eb020e02d40809327024d02d60808b2b07c202d4526810713e608e45d785a127760f4458340b5949a041c08083eb07b207541f0932713e62c1c0e687f7266e0e6c05a41cd87b22c1c0f880b587aa02d205cc1cd149a041c08083eb264e2cac03c83e107b60f4c5d784af0171073608381cd00a507560808b2a839b040403c93290f2e1e6c40e88a1039a0d645968b271fca2c5c1e8926d15d907361ec810702020fac1ea80b5264e2cac583839b1d6d041e08381cd020200642e1874307aa0e9c5958515016a2a7c36281d50e7a08d45d44107841a041c0e6810104062ebc1f987f70ff21564595895b160e1ca403c821904572a7c1388ba484330e9c00c84e705323efc3c9871b287601448538183149a0394aae857d037606fc99692eb1f924a24019815d0fae02ac342868b0d96016c10c8754841b080c1068bae84530e9c291420d839a4e145d3420382020f8459541cd82022cac17d8228820f0f5c526810116560f841e8823882030064114829b0202080c08383db039a3fac2738baf07a601e420580b4839b2e940808229039a08ac02941cd8032041c1ed8baf040604041f1822909ce1d9c03c4107949a09045d783d516aa041c114805302020f8c1cd823f266d041e5d28a4d0406006411484e7020e02ec03c41078032080c2738a4d020e167c03c4107949a04042df8229039a1e447dd934f01ca1e5c40e80190406139c12084c70b862ebc03c87430b4e0f5423484850e7e1cf405a86810ca61adc1068731020e2b643648ba70eb251f45ba42418406131c00c82290b42090402984e700f22e9434792b3017648fa120c203098e040411483070162179c0748ba4846b1c145ba420380324a3c0809399175e0e9c00c810107c64bdc10141b7a51e0062080ca9f003208a47ff823504822934aa690a702022ebc14d8feb00320f4c1d383f50fee3efc3fa883b24e22b7c05a880100f22e9c2b4856b0aba12e45d480d50a2606dc5ba4241846a00641148fff00a62ebc2d083a70d5108d600c822905363ffc7f58234847f1fd47dd93bd174908e65d78fef16a908c62ae8018845308c45838a4d04520f6491b8bae846b1d0c696423187ae2c1a114c3d10169086e1eb832a841715242b14203975215745d341df879a0a820e3d0790f7e12720e0c391168d05e61ca9252814f0c5c05341778b4a139c8a841678aba10aa0acc1c305423f4c5ab412f84be014a090d0cf27de01ac8534115846a040a07dd4c52721038e2e480fb279502be0e181610c3d006605780e3022a04bc02994c5025e014c0b3812101a600640ef83890bee0bf2097c0d3024200640ef838902ee101c18381cb0492136a071c0e301a60564180805302ce00640ef83df02423fbc097415981c600640ef80d307be04840bc805302b2059a0bcc0e302ef511410d415987ae128c26d40e381a600640ef8121080e0e24aab87f50f921fdc069801903be048420382fb03aa0bf42e583df07120cb419a80e3269a42ba071c2cb27221ab407183b50e9202dc1938bdf038d048608183c90206137402980b70032077c069838d278a040c090848109ba014c0b380d30032077c1c683df016e0f4c26d85a102b21d24a9b93cd1fc23f34a4b83bd0fee1a0436480a909f61e4c1018fd309c2) (ReplayFast.packedGroup 6 0x64c236802700ea05640368df2856303645ce86d707420fec03c87230b3a225419b8fbb05422b4418b8b2303bb07745ca4293874e1b1213cc1c3012e08b2126c6810093033c0248e3a845b03640098a9880eb12a480484fd0bd611ac223830900e908a611482c305e631f2114cc8706023d8a03ec07d1f06323c16b8f6a838b3e5c1808c94836b0bfc18e8c8a832746649118740829f0d1400c413798723994096c2d71ce5038e7079499007a31d203ec07d1ec20bcc63d407d86020e32009c01900264aa4071807d00060bdc1268193083a4a3c2ae80790d4e04b428b81ad04da04dc05d934517c606d4658413784522c32096c019002609342ae928f01b2000c0a78b02815f0eb41ad4013849a038c03e8019000601e420e8013078640ac8538137025a02ec5858b11061e0dba009d0f300fa2f540e28013020605c405741c5a06a2f5420e80d9298a08fc07180190b8a0a1c14281472a7e041c2b1842d0b46101c49a4013a06a2f5420e80e3003217142b185a30326051ca9f8013126a162429486e70862041a0dcc3a30679053e03e80e300f202ec2cf94c501b20bdc5918b9707f60a64158412d9982330c1798be281c704b400c85c509ce01f4a6280d900060bdc1718325029e038c2ae8193112643cc20e928f10fe03940c185570e821ab49c686b1086212a48fa8293070606e45ce8b7316462e5c56f83e50f9506e6a62851707e6531c3fa85d91679053e00c84e7251e0c94171807d025a00642e284e70b4a531406c800305ee4fc40c9889321e6107420180e5071e060c25484ab09be119c2b1822d029e0d9c1c182790822145c1f987f90ab206e40dd831f015607141f987f90ab206ec04081b902be1fd441d8417082a2c7c5be83ef02b20adc2c7441787e61fd43e48b41130a2f045e783ef215e17e49b386d30d960ad43578606882b1be470e82f5016910465ce8b7317322e540ac86f90b7602d441e884110763efc3b0888725d612fc38b82b718820aac5f443678032171406c90f3064a53142738003071e107425484df0ac614a40c1840305ee10445b98b99172a0e541b344118a2e0fcc3fc8559074e500472582b703750e3e2f584fd0e12127a192c01909ce4aa420690a7026e03dc19285c50806158c21285af020d0b8e06c94c5047d04b600c84e700fa531406c800305ee2c0c57783e121e64a3c5858183162a08a40968b0d0d021574588840d02b20e3c57f407d80060b8c514824d0032531406c82f716062bbc1f0841100f24a3c5818b150b3a0f4c03e810288230b8c06c80031606531457783e11452093417b83d307b601440818b1527fa2c32206c5c50786078c2b1819704590e96150880d074a3812171c41d21e6064c1268019081a1044356889301ca531406c82f714860e9c519829907c20b8a208c019049a4a3c20e90f3032603649b186f3081a0acc5218a69074e15749298a5e881b0fdc44980f727e217141e984b9219e438c2b181070aae22bc91687410cfa52c21f7c3e1074e0fbc70e87f50de61f24370874088130bd461644078be6108c237426d809e09b21fdc0d90006098e581826300f10fe60b3901687e30e1c61643eb94c205841f3cb6702c628ea1dbcf7f206237da1a5c34b19290bae05c8e5c820b0bac08243339cca39fc1618e7280bb017408742a39cca3a2417f8e7e83db508c337827706f506fe8fe95270299017e1db805f1cb60b0c734405f85fe0bb472b404d9c8e39141628e4a8013017c0e283f10fee1fd40df871b1fc23f340f686190d9601342fc800910de0ccc27c87e70fd219dc15184750d250f7e0ac80b4878f02240dd43478dae0d1a1decf131e360b5c63143b79cce39641628e748757324c16b8f86873f1b5c1cd8fd907e90e3e1c786f90eb6128405a43098c4a041a182d1a9020d07be83e85d6824b18ac3148cd281a707bc18480d3060a07bc04383d1022202741cf840f077604920f7c1ef060a0f6457441ef860a0f5c0f78a18873f0eec20785e318e10e7605c8c28824b39240928c268713391c72482f3184d07060e08acd07122b0a0e0c39d03810e46338835086333db47c282d71921028e0518318870f39d418e8e5886a30d441c3438d990a0b0c6474387985230bc1628c2a86f30a8461743779f86470a1bac31306df0564733436782b2391a182c36706120c14581436795720c1c568435985420564734435186a2396c16b8e6886a30bd418e8e56863f330417a8cc48633123423742f98b8240fa157c5e3003107de005842e839334c4a9f814a825b168492840d9800604b406c83cf1629036609680830032036418f81c8825b020c03c80d9063e006417b871f025a0a643479271113a1f1493f83cd24f60abc2d1829c825b0064001831f157255441e6927b0de628a42d18b0d0daa1d4c1cf812c839301e41e783cd24f62ba4534858d0b4602ec18c81c90f2e1f140fb82f886330f3c5e583cd02c629a2157c59d0d1e0a6493182af01760f3450c81f783ee04b206cc0190e8e006418c83cd01b2157483284b514fe28cc59e8187163d036600c836901b10d3e5b9818915310d2e644847b17d90d260b1841a867b022c8c9432f8032531417b832f07aa2adc53494790fea1fdc3c98fbb07c64cc499d8bcf0aba2f2a197c319065d0cee18c832f05ee000ca62833b07aa2adc53483e31d59)))) (q (q (q (ReplayFast.packedGroup 6 0x382c71a8e57054e0bcc5858c290966034468b40298476075c1618c2b1c1a38dc13b80d11c4608d468c40258c4a18a42f88003098e1cd4009ce5d058639aa008c7431bb500262f1805e800b00140b783cd17322acc1f183db179e0f5c588800900220c0c5728013081601e2009c4e71c76029c0b6856280230e6c1eb8b111f9e1e04340868f178e012403c4009873616a41eb8b1100062d0417d805909ee1a0403c84e7019e07ba002c3cd07b60f5ca6283d317322c440b88bcf1682040c17d8059068e13dc340812b081a01e2001c011004a0e9c001801300ce0014014801905ee298c55983e3268a01e4004874307aa040c5e081cb09ea2e040c68b40801300440148025074e0bdc033800500262acc22187f70f261fd47dd8a6300060f8c2838bcf04a63fbc996815d02be02ac5e085bf03b2418c00481da8007000c0028067162100a600883a705ee00441fa87f71f7e0f6c00c802507a60014033801300062f3c5598103033e0f8c7e7824d00f1009600285628023001403380d91731001600980d900320bdc2ae802509ce050c0148075015a0f4c002831702d22b42002c01301b200a403c800305ee0044002846907aa02ea056c0190aba00940a18075005204ec273801301b2000c17b80ad062e03fc0bd80bd002200146818a9901da2c8a07fc019004a00a427380790bc605040a184c70aba000c2d683db0d4e1bb408a80b525f2328ca85831d1f5102d64468e8c815b00a403c80d9003203fc57083bb0b5a02e47224075847619c40458378804b00a400c855d0026036417b802507a602b405a81dd077205a403a81b914160f8c1ea81ac80eb0064150808b0aba004c00182f715622c3422183e30ff61fe43e0855904ca01d410a818307021bcc1d240b5815a006401283d301b21574009800305ee0c5c1d680b5000b001400840b595322e5c521818716e500460088b94800b00145148a0b09ea28ca056c019004a0f4c2ae80b5062e4a3c05640b58026036417b867103ba0cb40b440ad803200941e9855d05ee004c06c80ad1c9239440ce93731c960bb415b8e470896309a056c29d000a0c8c5cb4025803200942ae80ad07b6033c3558e3b0dda045435f8e51002603641dd8285062e4c12056c0190aba03640bd80bd015a358c34a828504f102b606c83bb1ac500960128029875202d2012c0190aba03640018025015a01e4353871f027a00a4142820322620cec11f4029800602b4876802902e70fc40b9814798520bfc617413d8032000c05686a70b4e49aa056c13d07a6006409e85a9015a00a401280d9076a1a5441f8107240a47bc8fc814682e70adc0b9413d815a009409e801903aa0a1c2ae80d903d20f541da41e9875a05ec05e827883ab1c7c06c83bb065e08fa0d6d3850a4629a205dc0d900062c0c5cb8a4307f602e405d816303a904f601480790032157400980d900060bdc0d680a9027a0c5c0f48b9707f60baa0f4c8a907da1fdc3c98fbf0e9a28a49388a68827b01e401480ad035a02a400c855d00060bdc09e83f50fee1e4c7df874d145249c450d8a6101160e7209ec0190aba03640ee40ad80f200a409e81ac805301e400c855d085229b412b91f523d60cd42d685f10c1e10ac01491fd2a4e41340018279049e383c158808b010206bc0ff87a9206e21a40f4830b19ee02b47cb41e9876e02b465a855519e102b60f482ab145202b40ae860a8563549c616424f849e0adc17682b10aaa2f8c23d83c485632fa423d8c82849f093c1a5429998160bb460342799ad235ac15b8bfc84af00642ae85ad085218cc8f591f52a4e413408180bd04ae35ac15b90ba84af02f48f58d68804b00642ae8257209a549c8f58a6d23fa01e4012829918d2558417a827885330adc5f3847b18d9095e12b8e491c8a0bfc1618e4b22ba391a149c29905260c0417f8c6a85333ccc634831d1e85095e61382571c910a4e63282b71e6909e62aa8f3a84af0c04722424f9cea0e5c17985551cd108b66fa83011bdd080e00c813d0406095a0b4cae1143205a453941dd95a22e5c52182d5067905a61f18522816b0e9c03380d917320e541d380d916e605a405a41bb85ae0c047c041739cb60c041c34169862e0e9c1c18705107e0dec1be821502d203640018b0282d3060c1d380d90d5a004c17b8a9916460fa414c82e10f9e1e940ee40b5874e0e0c03380d9047e049c5678705278e20fa03ac3a90375019e00980d9016a2a6405a806700ea004c55b8169141502d617b829300ce03640018019173a05cc58180b5062e2b445ca85c30a6a19c40c98358816b170c2d0818b16463a643cf87a11f7e40043938b950b6a0564356928b016906ee04581ba82e701d4127406782e6062c03a853500321d0c2e180d92a6a0f540334173845a01d40b9824f81b214d41594173874e0bdc00180750d8a14d4009866b07ea2ac43fb87f90f2615640b983d514ea0584374824e82e70f5403a82f7074e0fd43fb879325661fe42ac86c5002619ac558853502e6093e0de807f01b200643a18d73056209e412742b18032139c03c424f849e1d0c7a6852b216e1a5418242798e86170c2d382b7060214ac2968f730b5e1cc20b9c161020501d61ed816f05ee09e4149818b07a600642d4853501b2000c5ce86d724ca2e5c2e182b109ce033c71d86fd245605b40b9852b172a) (ReplayFast.packedGroup 6 0x1ec4404803d010200942f18c86804b02043078024804f020405b8275051618ac312860f0476009c01d8c3b18aa00f430487b11012009414582750102178c62c40258ace141c27780250841009e40187a90052020405b828b0c5618942f9860f0476025c054803d0c1207fc8e28421066a2fbc28386bf02f651b402380a30ac6159c2d480270bb6503a054c28b0032178c625403b847618ac14580b700d2043431a90e105964e34623803d010202dc14586250c1e08ec9c68c990c121ec440480970842141c2b385e3194100a605b8275051618ac3128627047602ac01d80a90052321462b8c9b0d4242443d4810d0c6a4384165938d193d02ae6038c0117fe3034034803d0d421ea4086863521c20b2c9c68c0e815302ac2878081016e0a2c31586251882320c1a182a701520802055c50f007602dc13a828b0c56183c11d80970842200c405810d205a4ad461d80690c6a4384165938d188d02a6238802509d5029e034885e810302dc13a828b000218ac31486250476383c07180a700b21a843d4810d0101029e0538001051618a489580a918ea367c0d78dec815310cc05380010c4a17c405580a9076e06bc6d740a9800209d489580ab014e18ac145862901c6383c05b86270c1e08ec35082a70f62202404b84210a0e158c2a980d70a1e02a206bcd7f1ab20d5c6d940ab814e18ac000828b1c1e02dc31286271916323c60482a70686143c1008097812e0062053c0ab0c560004707823b016e0a2c31480e30c4a016435087a9021a029a02cc0591ecd029e05b827505160004314823b0103029c000828b0c5202dc13a823b0102036c4a680d7271a0b2c110864701b20c6206dcee705ae3baa06cc94d01ae4e3439982cb0c6a3e1a06bc1bb1ed1029e63a8c7f18a2029c068c63505964e32055c00101a244ac3158001051618a470780b7050e18942f880ab0952430ca5190290032005c023815b0aba50d48a6817d019e3aac1d683b11cee3a8c15389c51362270c4e085bf0bdd034629385670bc239fa05bc287000238e405b94a32182153405d938d0e81019e6ed806709dd02ee8ed8275050e0bba05bc287051618a400c85e3077902b68609206815306bc6fc4097804a11c413a828705160004315823b09d6383c04b829b26261ea408683d9015202b405580a7271a03241e583d1076902ae2f985f1015502b62f985f118be0b5c78a80aba94640a4a6891ee815300041458287004a025c1ec85a90b4611c401284eb0c4e18a414585f1050e210c06d902900fa0f4408a40a7814e31fc62891b51919029e16b81bb129a3baa04bc62b08e213ac70780b90c4a189c2f88097002211c427580b92996029c05482a718be0b5c78a40a988e2532c2758b0b0b2a157411c8159011231fa053d0c3205250cc5f040979e3a322c02c94a3218640a42ae8d492866046410789c680eb17c439a4067816e178c6ed40599efe0b5c6454049985a0b5c7334025851618a43138019004a01241b483cf076201f40ca81148093006405c83830c4a189c32f8049075a040c008805900ea025c2ae806702e9025e558840b179501d65ce80678b3a0b9a02cc5c30be617c4a588a268093009414580010c52189431385f10bea012402c87090032004400c920700ce2e645b986f90bc60c62033d4c500320e0c03a800514c62f3c091806680eb53141c1809700ea524455b4075a98a0e0c1da949107a21b9202cc049298a006405c855d172e2dfc55882df1779012601286270c520a2c17e80b9009201f431580011c1e00641c186250be217d4307823b002201642ae8709076a0c6419a83d30d7a07fc15987af11021b7c03a8b990df22dca03ac0670a2e22a2033cfe108fa232202ccb97167a0e0c5e5811509ee0f4458640498032178c9c688a7003100a676482d71891009623880190be617c40129033088e005423794ce804b0a1c39a40018c4a17c4263802500f20c6c0298003000211dc16187351cd50006314802900020a2c02c40018c5200a4000827700b1000601280790636014c31586250c5200a41878001000618a431280491e2211ec67040498006210c31586290c4a012423d8125054e2c2a024cebf19de0a9458540019cba38840298003051a04c411d8e351cae382c68b8649059e43ec0008266805317c401280790636014c00184c70e69009631485f1004a014c0148049089602246144049805218a40248e350512016661482f31cad0126014802500a60c4c31286290c5639740248b0b054e382a024c02500a6189431484c7062612a405480d707b2296c5e2932d0f3622847f281d08053189431484c7004a014c18984a90c5617c4307823b06020b0c014811d00b20124033844b1cd5019e1808c3080b3383422590c317e501260548471007a0a9c3048b0b0f62035c1ec880914b62f1421093b70fe500a616183010c4a18a4263802500a60c4c25484710c56189c2f8860f009200a470382891881012618083130032112c22390db225615745de8049050e3092024c04902061b6c1d08c6e80930f5421e8bc516fa1b546378c5706c23072014c03d047600a4143828918ce01f419f91e102061ec41ea8809178a1b5421040299e3231741458277007e41fc7828ed71bc60cfc1b08103087a2df2012c6290c4a131c25484710c5617c40888003297e09c401287350052)) (q (ReplayFast.packedGroup 6 0x1ccc7474031804a00040138625005e3d143138f9d0c56383c11d86291ece00f48f087a9021a3bcc02c8f7f051201a431a80a921c2024a017c029004e0094000862b0c52189c04b8031271a1ccc165803b005e00dc035402f9e0e3ccc79d8289005d00de02a823b00ca0a2401b83190f520d8c323938a80cb1c3479140559e420a2403e403b80624e3416580290e6618ac00080271c1e009431486270be2183c11d844b294640a489580e30a6a015405680650f6e1eec81b883303fe00ec7a48de71e96191c35e83650df5019610e82210c8e3d2c1b08dfa8063025c3158001004e383c01286290c4e17c4307823b0062112c861912b01c6019405280611a7e352c2ff8d0e814b3b7c77b90c1015501860308c8d1e8e44448608f9e80cb1edc81b81ff00763d2476f8f471a7e379c33a82dd00ca43047a5403b867e39ea018c62b0002383c01286290c4a189c11d80310f6e40dc01b828900763c3a018c025000218a411d80a9051202dc0528030816f036c62840a5816e31fc7c0805b2222190c1118319237e0d740528df0816f01a442790ff21320d7418c937d0aae305c16b8dec81533c1c76c8f1500d2213c87f90991bca0d7479180a58aae4df204bc0290c5600040138e0f004a18a431286270be2183c11d82f7054e0a3422580970f5204340548111014a02dc16583c1046502de11d82f7054e025c3d4810d016e3b7c31a8f3a816f044411d82f7054e025c3d688730f5221d408680b70c6a3d6c7c18f81067e01848ad912d1a8a040c678847107a233e205bc1111dee3bac77a833f0d6a34dc081877d297902962f8844b014902b676f8ef701571c3477c40a98476183c31386250c52000401280270c56383c17b82a7012e1eb43ea87a9021a17c4146844b00520294465830c814b4e3439982cb1c4a18d47c28f3b0e1a3e0a04bc03b03f652dc799409385964e347cd40298002009c3148019005209dc86d808187563dba014c027004a000411d802880d73b6406d828918a100ee01e93130336478479082a71f3900de70780e300fa4784018cf331e7600be16b8c68805318ac70786290c4e183c7b78efb295600f40ff87a9021a481c453938d059618d48608f86804f00a40138052805300a408080290bc60a52014c029027200c42f8844b04ee4564012862b0c5252a401782d91e1a3ce40408f40805f00a40129159027e210c09c80310be2112c13b80270c5618a431286270c1e08ec273803b005e01ac01b8e0719ce34f423e82ab03e900de04080931d4e335c69a864908fa0aa401b94c081270cfc15381fb00f22c2c3d4847d0572043466e871d195d02067728ebb0c0a3502035c07908fa33d2017c4e71bb604fc7898f63005e0a9c1548cd2805f2c2c0ac8b110aba00bc2ca403b80f23de423e8cdb195a33cc672860519a900c63128627003200c42f18fae8063189401280190062178c7a940318c4a00a48ac82770032178c0188f011e5a0b2c168938d1f5900c631286290c5600a413b85f1089608ec7808f751f1e3b4401d8634805300642f1802921b618a4018402f8daa2c52014c0250be21ecc00184ef0bc617c401287b3000613bc27585a50c5618a43128627047600bc861809300d600a463e8c8718e2312c62c803d23c21ea4086884f0c6a025c60f402f8be200943d9800309de18ac314862704760294017806b8102328a017c02918fa321c6388c4b17f6316401e91e1005e01aa052c5f1004a1ecc00180ad09dd009e31480270422029408884ef1c62436c01840a58422009c13b8e30804f044427785e3004d025e16593768127029405084ac81033de416b8f9280d731c46508ca318fa312c030803b807a5442013c027007645647214047932641fa01dc11109de481c314811109de4304018cc39005304b42af4027842a009417b802704220ffc08884ef0c4a189c1088ddb004a18ac17b828d1a4e01aca5e878322821df4049812107b9009e16780e5042a0bdc08884ef05de039408890a70ac100960138625004a09d471440278c4e18940128e8d005208ec30786270c4a18ac1458027004a44ac04b80b70076020401880a90842200c086871d0c8e011a054c625004e00a4012912b0be240a4283850f015202ec6ae40a98052143c283823b0c1e189c312862b0516009c012912b012e17c48148081015602a46be80bb869a1afa055c7a9021a008c02340a98062183ca8c4081988a306c64d803d21823a3c01187b7200e40dca8c8420804b00ec0148027016e09d4145862b047600946108c230c123f0c0544025810218ac01282af1c35009605b8029006208ec30487a90f620434404803b0052009c04080b704ea08ec0548e310bc60092054c5f10bea1c74140864706ba40bc016403b8076009a023d0c11d1d00ee8ed828b17e200a40188081004e476c05b862b0c4a08ec6888d1f0c121ec440480250bc6349a014c029051618a463e802723b602dc31485250076009c05b82750c5618a47748ec1054e53b47bb80bb271900ee31486251ee9009e0138029855e0202013c027051618a463e8f630c4a18a401380291ee900be3d4810d01a100a6013862b0c523b0431480b70102009c014823b005e1a843d4810d0c6a2534165938d1eed00a613a82af1dd1009e01382d701020abc7394027851618ac0138c41016e08ec3128c830c12) (ReplayFast.packedGroup 6 0x4fc01480372072011403280a9023201e4a628043030201ac50c83e117ea20640e88ab8830303841488297299a407a079c0a30006016401b9039085a10ac8a185f301c60b2491380f314f60384449873b22521012079c003006e016481c80a322860b24913842b016f0464581939904622c42054c037001610ac0718015085a101c0be4059805204fc02c8069855e073202cc0a3015100a601b80790146000c2fd80d701da0abc0c381930052436c2a885470d9a06042c580590e761e643ef8e648053035c01b80d301da061c09f8079014602dc001811106a200a409c8195058a01a468b8e35197e397c169806301e61ad20caccc108fa395a034c2c500d2345a0c9c0a3000608c42a8803701ae03b40c382af01a604fc03c818d816e39cc1628e64830303b406b8180830f17ec2f88429085a14640c0c00d246504fe01d864d055e006a051c0ed01ae063405185fb055e00ec0c0813f1d12061c61c418d80da060409f82af06a247bc0a74187863a39920c0c03710fa47f42f980e3014605f6076908082f308c4160402180fe219c15b802082af14e40ab415f9d0239dc1768e6a81b313fc2b140b9982e305417f8c18801302e407b80d9055e00240bc815e80131dac05c800902f300ec396881082bf041c53691430a3200340af40b9855e02e41578179088e06dc408417981260abc1188a6d02f201c4222803b07e105e61188a6d0a8e024c07b82af206640a440892cb07e2505c130417780fa450a0bacefd1a9e0b747d2416f8bda1edc112416d960602c4521416b8c9e00ea0b4c31300a5059e1158fe882bf4a442c5415d80061f6207ec003083203f20adc327032502e600180d30e6900665cb80b900f10046008801882af0fe400c4153881a00620a1cddb0031001600280188013002400c405180a200620a0c2f9003104f60d380188277059c00c412182420062065c0cb003104b6935801882570ba400c41258b5a0062091c55f0031006e00d8018823b554400c411baa6a006208cc36900310426867801881ff060400c40f98b82006207bc5dd003103b62ed801881c7168c00c40e18b8a006206dc5e5003103662f0801881af177c00c40d58b520062069d2cb07b22042068d2670031033600c85c300d9031e0b59258818b021c01e936281770064273855d0b4a4024255807d24b1010e00c80a521e606845cc8b950b7603145ce871b1126065c20280f701ca4fc41af81830b8a01b40ac804300ae131c273807908d2167495284bf172e209c2d19001066202ea02bc07d020d010e001821900862b4402b82a1047902ee00c81590b7603942e2807908d20c3c25f8825104e1fa480084f307be162c379874b0e81029600c8b73018a2e7405d80a526c61bcc0bc82ac818b145400c40bb972a2e64201889301ca43cc0c193f1298a2dcc5918003018a4d8c37981ab02f20e545cb80bb02b20f7c42287e506da0b4471b40c580321ab444980f727e243cc2e28bd5023606ac0628157148616a471d82051fb5029600c94c5272217145b986ad018e2e742ae8395112603dc879817f01ca060ca628b2307ca000c5cb86c102060f4c52187f30a62225432f87c90fc20294568820905b5031e1c28018818b43cc9f88b73173206ac5ca85bb1126039487981830df202ec5cb81e7069102ee00c85bb0b8a168c7ed815907be119c28640b79d02331423e8e5a816b12a416640ada40e0062055c655015340a400180710a9d029610b82e5057501f6001804500f9025e001809100f9024e0128052810f19c40008ff2810308a4040407d80960532036c431000219c2034c4bb1cbe0b1474140658116308461782551849018617882ee80b3000c10640558f1215643ed87f924dd01462d1852b0a3214a4a4440498032019402880490b8a16c48538ca903c60154062806128c606647ed849100d205dc0f840558b8a078c03280511d7a054c0348059001a015202cc3d3079a0eec0328051079a0164069805280b30f3403280510092429c1e985c503c632a408480e100ae19c402c82452191014600184e7019e014471d814d0d560104121406587a60192035d4c5157d01a61e6821a80cb0194034811100920f3406983d707b601aa034c24900cb014c034807f00ca0f3406680c72172006428983b3018e144ca628329017e16a42e280cd07b6073c0fc89350d3203f4188406980ca01b400c80cd2172031ca6283cd0a2601a41d98c270652096c0e0406d87ae006402483db0d4e532c618406580da0f5c03283db079a1a9ca6583bb081e3932036c01907ae019402483db079a034c035c32b0d4e309471e808701f9019600c83d7079a01ac95483b300c901ae00190cf0b8a079407b82430082013c2a8839080d309f485340658b8a43cc449805701ee0f3420783db0b521a9c9f88003077e433c25c826d00f21bb405a8259090d01862d485c501aa03142468513033224d202ccf0518b60bd478440558b8a16a40f290cf048603e47e54049a87601b474e87ab219d00f6325803b8ce20004334403789ce0062018c2af1ee900be00c85e31f4d00a672e8e81058a39aa013c0030299009618d8078800300040138629004a436c13b80491cb10096014862b0002009c70780250c52189431385f1047600bc7a28f671f3a3bcc01e91e10f520434018844b2186322c6a4911100c2))) (q (q (ReplayFast.packedGroup 6 0x155405a8027015610fc00490cb00920ee41fe812e8093013c8fa80b900a6012406490bf14290326044806681730f240938388816f00242b140b58156002405a4027815610fc0048027016b012c21785f5211647f419391208157112402f4061817208b418e82b71bd90026030800900a501863388009013a02240308c2904620d4461782ff07e20abc0a74085855e30e2039c0e3226e0f5c2c5804b0911018603982af001202740308093015630b2030c00901560024338809d185e01cc07b8009055e027402985190a56059c2128061046230b404282ed194e54fc61540858a32038c2c5896d1ff101ce039817880f730bc1768c2a80e703b45f2800909d5010e03d804300e60bcc64b407b9f323e1c17a8c9280e70bb4021405b9ec60bb47b9400980b20024006800300b605244b68073001a19c402f405b80120034039867100f6016c03e805e80f70164006813112da041a039c00d0006015e11881c8807f0034001814b029201c483b4009801a01640718009007e146403e842d0be63f042c5403f807e015c338809900e2003402f4057801a000c11881c9001a07c201fc009007e19c400680030462072402b400980b6003403e8179001202d202dc00d000618c202cc00d00b100e6841865103d900c6006807d085d00be00680d501b5008e37681151821001608881c3000a0f341ed83d71c7601cc131400b8016008c61882f31ced002e0058e6a8057008c005802b1906322c1768c94805700ac15b82f31f1100ae7cb82f51efd003e06b80ed23d614ac24c848b001e162a011c2af1d21003e02781551f964372005c00b02d6003c1578c9d063a00ba007c16b001606d40e2400b8016003c01890db016e032477e81eb00b6008c11d8247010a06141258f2723ea01eca5d82311b6e33f4223921d2a7e466491186391bfe353c0ba8e8f06ca054404f816e8047436c77e8449218237fc74780230f6e40dc01c80f90a8e08c40d7912123ea36dc67e8ecd220600ac30785f103fe40a419a86be807311246ff80390a5606bc6db40c9a29e02de007816b1ee1002e0058e5c81470034275400b89c604ec00590290be208c421440359f864ad2018c00f18f23254314864f00624c7421640318c9e18a4a51903321b6430c0058c5517f210bc0a0848b0922322c5f78117257e445404f8c9904760642007c00f18f200c42aa80b7006208c48fa8c450c2e155460d85531d1e151c07c865f22422fbc86d803518aa061401187b7206e07fc19a870b193643c40fe4031807214a40518c9a801f0adc01880c909c6003c01c852b1b5e06bc2248df681930adc2aa80b7001e39da05bd1eb078902ae044805281474304a704039a056111c2f881f6801f035c076848b001e162c2a3902b088e005c2824031856e00c47b34013878a004c11880391cee028c6db8d2f230236a41618da281470bfc1768da300d636a201cc2af1b7d004e1e282311ba206c472680651c7a004c006913d04720274740818f047609cc13f8e291c26431c01c87b7206e47ec4258cc7053651d2009c3c51cee004c740815f05fe01ac72e40139a5e4604009406b80e201140ab4001813a10cc0518d8b1b1a01ac000828b21b236146c7870d1fe63642051c433013a08ec144826f04f60a146bd8dad1b02365c051864921b2011483f835b1b7252f46ad833f1a0e46fc25987bd1026029c75c818b150502a616282ed1b3e362c86c90f71b621c446ca40a381460bb417f8d9c8147369c1618da080d7361c1618d8880cf0a646044065800643da030c3d7226e448406e405981ee05e2026c2f505da3022021cf8b056e321a01bc381077100a627f9120803301bc8c1400f81c605f2006c029006e0034a9385930006003c05190390592489c05b8a7a801b00dc014800d01ae03b40c38019271a1aec2148519256100660518003028a003401b80292072006407682af0086228c00792d300ce0b2408882cb01fa38f46638e1322763a02021c291052e41bc1b9873c8053003401e800d001e028c01b8079055e00a40c64019807a0032007c00d006e034c88480430d4e0f540818009015a4b3c8a4800f00060062021c037001200340699109015a003c00183d907a215c48c281030c5e006600c8399009a0d44886813905dd006686d8060801f00dc03c8119172a11a40218a990b7e003435684c7001e2e640ac84bd104e400415781df07be1bcc056400f80b2002c00b80370232003c1188019172e028c06b8fcb148650d41634059806e0464021800f0462006407c80d7055e01642f986cd20ca0d3c0d28dc880b304641578043001a00dc03c8b9508d21ab42638a9920ca142c1a7829f164500a605180aa801f00a401b90390232028c0018231046e0c840074029806e40e408c8b9500862a642df84c7006e01e4234800d0d5a2e640ac84bd10561e9c05180030aa204441c98cc11c6e38349a48b2322760a945b98e69160619c41ec80c8801f489c581400d827e016405480372072028c00180f3001a0114027814500ca00a4087800f00d6040c0ae922707aa1a9a0aec11900062c0c5858ab914f60a4411385bf09822bfa035c0a3021200dc81c811900f2000c0359227160628a453d83e3103101ae01b903900d5003e054804f001e00dc81c83d102ba040c035c00925aa42f2014c0a300b203cc02781090006) (ReplayFast.packedGroup 6 0xf8c7ef401b802a059c00c8009043200a4118848f0026033400d94c50196001a00dc003001a052403f8015023600740a9810121e6060c052888b0a2e1e3200cc00d0026033403d401581f201642b14013801a000c02b800d000601d4018400f813200042ab801b0042003c1618413001a03748e08ecb046203e40178f9500060b0c78d8413001a0374000803b227a19c401e86390ca2012c11d80911f223bc483382d106c6087c1bb8daa801f0084000801b0026003c02d4013801e000400d8021002a004c0888f631a86018c259843b105a043401d913d0ce2021c328804b04763dec84c8ee8802b00048e08021003600340018471061e46047b18f1301aa3b042b185350aae3dec89e804b04a2005400c8ee906c6022a010c00d1cfd006e2aa8098802700340bc952b0ac604ac05d95270665000600d8043002600040108dd7013a00d4a8b803904e6027411d81cd231601c4a818e891c62390c70d8e950c76333a01ac01b0026000401080350082126c0e64035806a375a025cf4105863ce2021c013004200046eb8333054601c48629141006b39540d88d7280270034009800102d60a8a009c00d066600060108001001f026407c82310236549a000c0130042003c0468045013a14dc04a94bd00de0004142828b008600d402591ea8087008402290f1012900d60218ecb1b563bc46a38f931f1600d478d404380860bb46a68db51df63e847078f25006b00d48d540439f52354477f8ecf1b763ca495a8649239500060108045012a01bc29b809d0026003c6eb805100ca08c41358fc5051e0bdc0218067096e0002033c0211bae0bb41a080a880cb01440108045012a01bca5e85370026003c0468dd701e2436411c875d031e062c0328d091b56360c0ac82bf05da03d4000406583623d047ab80771dc901468f5800f009708ac096916a80873d047c587111f25004e01091f5007214ac009403984fe0272009c021013a0a0c29b800f21b2004ca2d8f4c8027375c27282ed1b5606c47a0400f80424b1c0228dd721b203b429b800f028602ac01c80f31d8e10ac11c80070026062c1e58400807302b424580d701da2f94105858a8043008401c80431d1205ac09b4043804230e418e81228073003c015c1351bad0086010865f008600ac0288c9305fe31f432f80430096158c2a98ca5205243c401c4051863a0adc7b790c11f461c2c98d8fa0809708c4223402b8042197c021865900960c7415b8f6f1f4600ac42d404b8cbe010c32c8c93194a0bfc63e802b00731c2c651402b8be217f429492110ddd00866eb80211926325c01c86510c96193c326802b18b232841148c8701de12c4826853b06ca002411d808a8073008401d8c968057324c328864b0c9e193401b8c591942321c0778365096214ec045402180423e6401c915310cd0086010802b007305ac040402b9bae454c08f40218602034c01591eb004100ae18080d30086375c0a7804301f208c42a98547224247d47d5848f19fe3b3c86d802b1dfe18741558356806712d407082af046203e4036875721e60f4c083804b03324112013c045282100561c1800307fe02440138127081e00e41bd40078066029c00a8069016e158c02c80e30a56146403d858b05660194003810302c235ac6b382ed1ad1001e2958529075a02bc02882690c6e11ac0034065835202d40334033814e005403480b7012e158c02c80e30a56146471d91370b1610b405f8406805b44dc8908072802b029c06480f70ac6038c05380db00d219b403d8047008a52f404a80150126108c03380b7047614ac29485190b1651842358033005a01948348052806752f404a806f0e6600cc0b4821301f900ce7338e251ad2346c6618e7902a200cc04f82dd1725024e2b180e30a32024c2168e7f0be603dc91940a78ac601a400680ed17ca13aa034c06900bd026606a8562811743fc87580a680ef00d487f4037806e022c1578076806f458c045803700f5022e11d86710476022c01b823b00120274001805f008a47d404c806f0831023611d809c8117003404e4037821e00da03bc08b187100de11d8037011a05ac08290db00ed0236038922080ef01dc860844906fe049c14982af06a901de224823b0772436c8608380806f05ac86d823b02124304224810f00ee00dc04640778a8e112411d80f921b6000c76283b92552059c01f805da18601dc02e410fa1820472084c23b016d041611d91150476480486d823b11d601c48be401b810e00f400d40fd82662aa2070c121008251aca5e8eb8802f0384a5e809503c2005c09e40d98a020362079c2312a4d0356006817880f701ec06a40ef9f2a3e8c1798ca481bb3e1c7c582ff1ec501ee03d82f3056e39a206ace67081239d2069cc7d056e3dca064ce7f1d120bb473940b9852606cc0a38c2c816b1ff45c08189156502ae02286c6805b00b4033853b1cce39a40b482b71856011404a806f06fe04ca033cdcb1b9e0bb46e6404f87ce0cd40b283ea80970354092804b02110136033804d1b4e0bcc6d6404b8096124421785f501dd0136033804d056e3692024c049064e009c055843f001202dc2a581a1107e013c0d181670855013e0258053194e041412f4049815610fc05b8555008602dc2a580f9016a009c055843f00120124215816702fe013c7f38ca6809f009c0294049816e)) (q (ReplayFast.packedGroup 5 0x8bc1d38015161a0ce47ef401780222e5c0b181c3008a26043ca8559009a0f540b8401580520084a284011801600741d3803f0022009403c80a3003600b43cb87950efe156400a802701ca060c75c803b155900460088231080603140348425002e00f403d4011802208c40284011803a104c118800b155a010c01f83a7006a056400f881b0f1e009c0de87fd02c20044081403b808608c461680351a62010200ec00b046200d454c8b9502b2007415784031ce5007601a8159008600746988e66803b010c01f8c2c8017014c0058043007e012c029800b003a074c021803b009d014e01f800b003a074c61c803b1a4d0146066815b00d1013e1578d1a80970abc616400b8016296c1e68b9507c6012c1b88bbd273208c401a404b978a002c1ed8a5a8017012c5e281f30015013601f81bc80970f3c005c04b001600d2025c231172a0f8c7ef8bbc80174e645ca400580160012013c3c70009000e0018026802f000c00b40478006011a024c32712d901160b680048087000c0b44025804a0012020c375000900fe0448004807b0c9c5f2403b80061e0a01cc25d000900de00184d2806b000c336403381ce0012018c6a9000900be76d8004805b4ca4002402981620012010c307000900760748004803702cc00240198006037a00ac1290009004e00180328023026c05b400f864e000c28c852b005900360078335001a013c376817b0db635ba007cbcb001b48dc52f86dd02ca0cd4376817b02023702005c31301d61d8a003c003021500160298003800e0014047800b2312000c00681c9230e3aa2002c005001a05cc0058003001a476c0a5400b819a002a003c671000a0034001800f0296041c90280ff000d003e005803f230e4814068400b801a001402f4007801a00140248061017202dc0838003029a052c05083b925520172002c013001a000c0028009037d0016008801323d600640078007046200140054011802600340bb4007802640e40668003003208c40078291052e004429783d107960b241da80c1000d003e00c85190462038c00980cd002a003c022806b020210b400385f30b161cec4494011803208c400992d3002240e48f580cd001a000c1488297001614bc1b5804d02c2548c1d883ad01f6001a00cc013001a000c0df401388260054006807d0032004c279851901b2031c01b85810186033c10c8a1908822b82009c0150026003403e81670036158c0fc8003091e081c8fa801921b2046c1158083003a0f6c06783d3216204540b8855b107e0ed40898f3f1eaa4b847a4401d819a0054009800d0006123c00d91f50106081c0af912112422c345818a7b1452) (q (ReplayFast.packedGroup 4 0x561e6800480270f240024011a47630ba007c1010009000e0018005001e08c402381010001003e00283cd000a0f3c00580031562002c0018a0b27da2ada001c00521e604742ab8002800b004c0028011001e03341fb80688023001400b803f0022000c00d801480070334001937100d246a42269362802f08c4009400580162a64005801114160f6c005801114160f4c0058ab70022282c1d3801302061b5c1eb803914f60fd41a387f70ff224dc7df85590e461a2c342803f004e223c1cf86f3054248ec15a8231000a00d453f86f50a760344113861500a21ae422391551ddd001600580051559004e005801700260074558801f00162adc1a98102803f002c0098a98803b002c009801107a6282a009c01d0026158a00ec01d002228a400b80111486297c53483a700424e7456f401d803a005c00883d714be29a41a981d0803b00441eb8a428037010c52d401787b6005c0088a42802f00441ec801707b628a401083a707aa040c05e86db00aa013200bc01107b6297a00ac04b18710046008801500360e9c00b801d17962c342d08030803b0e9c2cd933b0f36228456f80311629006e00a801107162e5a00bc0170022070c1d383d1017a013200bc01500221e242ac87930ff24cec5cb8bcb246e4ccc08183d1006d00561ec8011002e) (ReplayFast.packedGroup 3 0xe224c001803f000254fc066808500f5000601f8005079e000400182310012004c0114009800a08c41e683c90179001e0058007000a0f340048019001a2ac4118804900a100360058001000600fc5fe8005079a058c505400987960012003c0030002002400688bf000a071c97c803f001e0c54003803317e1003e0058003007e0042006c0010006002401782af0055002600280090352155c08e4009801a0004001800500120ebc007868c801b004c00283cf079a00340814001800a0404009801502f600048798231057a0142000c013002a005c1208000802f004c00a823102f5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30618 : (runProg 6 (evenMask 217) (s30618,get4 s30618 0) p30618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h56 h60 h64 h76 h80 h94 h100 h103 h108 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s30618 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z908,(R (R Z4890 u56 56) u120 120),Z908,Z908⟩,⟨Z1659,Z6751,Z1659,Z1659⟩,⟨(R u113 Z2514 113),(R Z7387 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u12 Z150 12),Z3847,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1030,Z5235,Z1030,Z1030⟩,⟨Z1946,Z6850,Z1946,Z1946⟩,⟨Z2734,(R (R Z7474 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z340,(R Z4275 u100 100),Z340,Z340⟩,⟨Z1209,Z5455,Z1209,Z1209⟩,⟨(R u109 Z2122 109),(R Z7033 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z3042 127),(R Z7626 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z511 u76 76),Z4666,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R Z1412 u89 89) u95 95),(R (R Z5694 u56 56) u120 120),(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,⟨(R u109 Z2314 109),Z7221,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3397,Z7772,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3679,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z959,Z5091,Z959,Z959⟩,⟨Z1737,(R (R Z6779 u16 16) u80 80),Z1737,Z1737⟩,⟨(R u49 Z2531 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1102,(R Z5275 u100 100),Z1102,Z1102⟩,⟨Z1968,(R Z6880 u64 64),Z1968,Z1968⟩,⟨(R Z2781 u120 120),Z7492,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z366,Z4374,Z366,Z366⟩,⟨Z1248,Z5530,Z1248,Z1248⟩,⟨Z2171,(R (R Z7078 u16 16) u80 80),Z2171,Z2171⟩,⟨(R Z3179 u64 64),Z7664,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z557,Z4755,Z557,Z557⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R (R Z5757 u56 56) u100 100) u120 120),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2339 45),Z7251,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3463,(R Z7816 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3721,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z992,Z5141,Z992,Z992⟩,⟨Z1789,Z6797,Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R (R Z7432 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z276,Z4126,Z276,Z276⟩,⟨(R u94 Z1138 94),Z5340,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2001,(R (R Z6937 u16 16) u80 80),Z2001,Z2001⟩,⟨Z2916,(R Z7530 u64 64),Z2916,Z2916⟩⟩,⟨⟨Z395,Z4462,Z395,Z395⟩,⟨Z1323,(R (R Z5573 u56 56) u120 120),Z1323,Z1323⟩,⟨(R Z2212 u44 44),(R Z7127 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),(R Z7704 u64 64),(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4801,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1475 29),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2409 109),(R Z7291 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1008,Z5176,Z1008,Z1008⟩,⟨Z1834,Z6823,Z1834,Z1834⟩,⟨(R u60 Z2636 60),(R (R Z7450 u16 16) u80 80),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z298,Z4182,Z298,Z298⟩,⟨Z1170,(R (R Z5399 u56 56) u120 120),Z1170,Z1170⟩,⟨(R Z2054 u56 56),Z6972,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2978,Z7582,Z2978,Z2978⟩⟩,⟨⟨(R u12 Z471 12),(R (R (R Z4576 u56 56) u100 100) u120 120),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1368,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1368,Z1368⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R Z7190 u16 16) u80 80),(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨Z3335,Z7738,Z3335,Z3335⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4839 u100 100),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1555 29),Z6713,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 Z2473 108),Z7314,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z923,(R Z5065 u103 103),Z923,Z923⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6756,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3859,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1034,Z5247,Z1034,Z1034⟩,⟨Z1950,Z6857,Z1950,Z1950⟩,⟨Z2751,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2751,Z2751⟩⟩,⟨⟨(R Z349 u103 103),Z4318,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1218,(R (R Z5477 u56 56) u120 120),Z1218,Z1218⟩,⟨Z2144,(R Z7052 u64 64),Z2144,Z2144⟩,⟨(R Z3049 u124 124),Z7637,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4679 u56 56) u120 120),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u12 Z1416 12),(R (R (R Z5713 u56 56) u100 100) u120 120),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2322 109),Z7229,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3433,Z7782,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z35,Z3684,Z35,Z35⟩,⟨Z968,(R (R Z5098 u56 56) u120 120),Z968,Z968⟩,⟨(R Z1759 u100 100),(R (R Z6783 u16 16) u80 80),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2551 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z3990,Z247,Z247⟩,⟨Z1111,(R Z5286 u103 103),Z1111,Z1111⟩,⟨Z1973,Z6889,Z1973,Z1973⟩,⟨Z2785,Z7501,Z2785,Z2785⟩⟩,⟨⟨(R Z375 u16 16),Z4422,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1252 u120 120),(R Z5544 u100 100),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2176 108),Z7082,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3195,(R Z7677 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R Z561 u76 76),Z4759,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R (R (R Z5775 u56 56) u100 100) u120 120),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2359 109),Z7260,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3488,(R Z7841 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z996,(R (R Z5149 u100 100) u103 103),Z996,Z996⟩,⟨(R (R Z1813 u100 100) u103 103),Z6803,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z7436 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z285,Z4142,Z285,Z285⟩,⟨(R Z1144 u85 85),(R (R Z5348 u56 56) u120 120),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2031,(R (R Z6942 u16 16) u80 80),Z2031,Z2031⟩,⟨Z2946,Z7536,Z2946,Z2946⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4498 u56 56) u120 120),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1330 u30 30),(R (R Z5594 u56 56) u120 120),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2218 108),Z7147,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7709,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4809 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u94 (R u93 Z1527 93) 94),(R (R Z5843 u56 56) u120 120),(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,⟨(R u109 Z2421 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1018,(R (R Z5188 u56 56) u120 120),Z1018,Z1018⟩,⟨(R u45 Z1873 45),Z6831,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z7455 u16 16) u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z309,Z4210,Z309,Z309⟩,⟨Z1181,(R (R Z5413 u56 56) u120 120),Z1181,Z1181⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6986,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R Z2993 u124 124),(R Z7596 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z484,Z4604,Z484,Z484⟩,⟨Z1382,(R (R Z5639 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u45 Z2297 45),(R (R Z7194 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3351,Z7744,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4850,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),Z6722,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2494 49),Z7350,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,Z5076,Z933,Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6761,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z179,Z3866,Z179,Z179⟩,⟨Z1038,(R (R Z5254 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1957,Z6861,Z1957,Z1957⟩,⟨(R Z2756 u56 56),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z353,Z4342,Z353,Z353⟩,⟨Z1228,(R (R Z5495 u56 56) u120 120),Z1228,Z1228⟩,⟨(R Z2157 u44 44),(R (R Z7068 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z3067 60),Z7647,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z524,(R (R Z4695 u56 56) u120 120),Z524,Z524⟩,⟨(R u12 Z1421 12),(R Z5725 u103 103),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2331 45),Z7236,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3451,(R Z7793 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z983,Z5109,Z983,Z983⟩,⟨Z1763,(R (R Z6788 u16 16) u80 80),Z1763,Z1763⟩,⟨(R u113 Z2555 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z261,Z4015,Z261,Z261⟩,⟨(R Z1119 u30 30),(R (R Z5294 u56 56) u120 120),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1983,(R (R Z6902 u16 16) u80 80),Z1983,Z1983⟩,⟨Z2806,Z7512,Z2806,Z2806⟩⟩,⟨⟨Z380,Z4442,Z380,Z380⟩,⟨(R u29 Z1266 29),Z5552,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2182,Z7089,Z2182,Z2182⟩,⟨(R Z3205 u125 125),Z7688,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u12 Z568 12),Z4769,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1450,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1450,Z1450⟩,⟨(R u109 Z2364 109),Z7269,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1000,(R Z5157 u103 103),Z1000,Z1000⟩,⟨Z1819,Z6810,Z1819,Z1819⟩,⟨(R u113 Z2605 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z289,(R Z4159 u103 103),Z289,Z289⟩,⟨Z1155,(R (R Z5369 u56 56) u120 120),Z1155,Z1155⟩,⟨Z2037,Z6948,Z2037,Z2037⟩,⟨Z2956,(R Z7560 u64 64),Z2956,Z2956⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4538 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,(R Z5610 u100 100),Z1347,Z1347⟩,⟨(R u108 Z2222 108),(R Z7162 u64 64),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3320,(R Z7722 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4824,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u94 (R u93 Z1531 93) 94),(R (R Z5864 u56 56) u120 120),(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7302 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1022,(R Z5198 u100 100),Z1022,Z1022⟩,⟨Z1924,(R Z6838 u64 64),Z1924,Z1924⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R Z7459 u16 16) u80 80),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z322,(R (R Z4239 u56 56) u120 120),Z322,Z322⟩,⟨(R (R Z1196 u85 85) u95 95),Z5432,(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,⟨(R (R Z2082 u100 100) u120 120),Z7001,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R Z2998 u124 124),(R Z7604 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z502,Z4615,Z502,Z502⟩,⟨Z1394,(R Z5655 u103 103),Z1394,Z1394⟩,⟨(R u45 Z2301 45),(R (R Z7200 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3372,Z7754,Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4860 u100 100) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R Z6733 u16 16) u80 80),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),Z7362,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z953,(R (R Z5084 u56 56) u120 120),Z953,Z953⟩,⟨Z1733,Z6773,Z1733,Z1733⟩,⟨(R u49 Z2527 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3875,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u29 Z1044 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1963,Z6874,Z1963,Z1963⟩,⟨Z2770,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z359,(R (R Z4354 u56 56) u120 120),Z359,Z359⟩,⟨Z1235,(R (R Z5517 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u108 Z2164 108),(R (R Z7073 u16 16) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7657,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z551,(R (R Z4715 u56 56) u120 120),Z551,Z551⟩,⟨(R u12 Z1425 12),(R (R Z5739 u56 56) u120 120),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2335 45),Z7245,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3456,(R Z7807 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z988,(R (R Z5123 u56 56) u120 120),Z988,Z988⟩,⟨Z1773,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1773,Z1773⟩,⟨Z2575,(R (R Z7426 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z265,(R (R Z4034 u56 56) u120 120),Z265,Z265⟩,⟨Z1134,(R (R Z5323 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1995,(R (R Z6933 u16 16) u80 80),Z1995,Z1995⟩,⟨(R u127 Z2831 127),Z7518,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z386,Z4452,Z386,Z386⟩,⟨Z1315,(R Z5561 u103 103),Z1315,Z1315⟩,⟨Z2207,(R Z7106 u64 64),Z2207,Z2207⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7696 u64 64),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z4780 u56 56) u120 120),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z5807 u56 56) u120 120),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2386 45),Z7280,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1004,(R Z5165 u103 103),Z1004,Z1004⟩,⟨Z1825,(R Z6817 u64 64),Z1825,Z1825⟩,⟨(R u113 Z2615 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z294,Z4170,Z294,Z294⟩,⟨Z1165,(R (R (R Z5378 u56 56) u100 100) u120 120),Z1165,Z1165⟩,⟨Z2045,Z6963,Z2045,Z2045⟩,⟨(R u60 Z2961 60),Z7570,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z4559 u100 100) u103 103),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1353,(R Z5617 u103 103),Z1353,Z1353⟩,⟨Z2235,Z7180,Z2235,Z2235⟩,⟨Z3327,(R Z7732 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R Z747 u16 16),(R Z4830 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u94 (R u93 Z1535 93) 94),(R (R Z6341 u16 16) u80 80),(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z7307,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1026,(R Z5214 u103 103),Z1026,Z1026⟩,⟨Z1937,Z6843,Z1937,Z1937⟩,⟨(R u113 Z2708 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z329,Z4258,Z329,Z329⟩,⟨Z1202,(R (R Z5439 u56 56) u120 120),Z1202,Z1202⟩,⟨Z2107,Z7011,Z2107,Z2107⟩,⟨(R u60 Z3009 60),Z7610,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4642 u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1407 u89 89) u95 95),(R (R Z5676 u56 56) u120 120),(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,⟨(R u45 Z2306 45),Z7204,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3385,(R Z7767 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z901,(R Z4876 u103 103),Z901,Z901⟩,⟨(R u94 Z1645 94),Z6743,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2510 113),Z7374,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z920,(R (R Z4894 u56 56) u120 120),Z920,Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6753,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),(R Z7391 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u12 Z152 12),Z3854,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1031,(R Z5239 u103 103),Z1031,Z1031⟩,⟨Z1947,Z6851,Z1947,Z1947⟩,⟨Z2742,(R (R Z7475 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z343,(R (R Z4298 u56 56) u120 120),Z343,Z343⟩,⟨Z1212,(R (R Z5460 u56 56) u120 120),Z1212,Z1212⟩,⟨(R u109 Z2128 109),(R (R Z7038 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u127 Z3043 127),(R Z7629 u64 64),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z512,Z4667,Z512,Z512⟩,⟨Z1413,(R (R Z5698 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u109 Z2315 109),(R Z7226 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3399,Z7773,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,Z5093,Z960,Z960⟩,⟨Z1755,(R (R Z6780 u16 16) u80 80),Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3881,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1105,(R Z5277 u103 103),Z1105,Z1105⟩,⟨Z1969,(R Z6882 u64 64),Z1969,Z1969⟩,⟨(R Z2782 u120 120),Z7495,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z369,Z4378,Z369,Z369⟩,⟨(R Z1249 u120 120),(R (R Z5538 u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2173 108),(R (R Z7079 u16 16) u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7665,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z558,Z4756,Z558,Z558⟩,⟨(R u12 Z1430 12),(R (R Z5762 u100 100) u103 103),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2356 109),Z7252,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3464,(R Z7817 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z993,(R (R Z5144 u56 56) u120 120),Z993,Z993⟩,⟨Z1791,Z6800,Z1791,Z1791⟩,⟨(R u49 Z2588 49),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z277,Z4130,Z277,Z277⟩,⟨(R u94 Z1139 94),Z5341,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2002,(R (R Z6938 u16 16) u80 80),Z2002,Z2002⟩,⟨(R u113 Z2921 113),Z7533,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z398,Z4470,Z398,Z398⟩,⟨Z1327,(R (R Z5577 u56 56) u120 120),Z1327,Z1327⟩,⟨(R Z2213 u44 44),(R Z7136 u64 64),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 Z3293 127),Z7706,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z671,Z4802,Z671,Z671⟩,⟨(R u29 Z1476 29),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7293 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1009,(R (R Z5179 u56 56) u120 120),Z1009,Z1009⟩,⟨Z1837,(R Z6828 u64 64),Z1837,Z1837⟩,⟨(R u60 Z2637 60),(R (R Z7451 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z299,Z4198,Z299,Z299⟩,⟨Z1172,Z5401,Z1172,Z1172⟩,⟨(R Z2055 u56 56),Z6974,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2982,Z7583,Z2982,Z2982⟩⟩,⟨⟨(R u12 Z472 12),(R Z4582 u100 100),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1369,(R Z5630 u103 103),Z1369,Z1369⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R Z7191 u16 16) u80 80),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨Z3337,(R Z7740 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u95 95),Z4840,(R (R (R Z773 u77 77) u80 80) u95 95),(R (R (R Z773 u77 77) u80 80) u95 95)⟩,⟨(R u29 Z1556 29),(R (R Z6716 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u108 Z2478 108),Z7334,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z930,(R (R Z5069 u56 56) u120 120),Z930,Z930⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6758,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3860,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1035,Z5249,Z1035,Z1035⟩,⟨Z1951,Z6858,Z1951,Z1951⟩,⟨Z2752,(R (R Z7479 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨(R Z350 u103 103),Z4322,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1223 u56 56),(R (R (R Z5484 u56 56) u103 103) u120 120),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2145,(R (R Z7053 u16 16) u80 80),Z2145,Z2145⟩,⟨(R u60 Z3054 60),Z7638,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u12 Z519 12),Z4687,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u60 Z1417 60),(R Z5717 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7230,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3434,(R Z7786 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,Z5100,Z969,Z969⟩,⟨(R Z1760 u100 100),(R (R Z6784 u16 16) u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2552 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z255,Z3991,Z255,Z255⟩,⟨Z1114,(R Z5287 u103 103),Z1114,Z1114⟩,⟨Z1974,Z6893,Z1974,Z1974⟩,⟨(R Z2786 u120 120),Z7503,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4426,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1253 u120 120),(R (R (R Z5547 u56 56) u100 100) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2177 108),Z7084,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3198,Z7679,Z3198,Z3198⟩⟩,⟨⟨(R Z562 u76 76),(R Z4760 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1440,(R Z5777 u100 100),Z1440,Z1440⟩,⟨(R u109 Z2360 109),(R Z7264 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3489,(R Z7842 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z997,(R Z5150 u100 100),Z997,Z997⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6805 u64 64),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2602 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z286,Z4146,Z286,Z286⟩,⟨Z1148,Z5350,Z1148,Z1148⟩,⟨Z2032,(R (R Z6943 u16 16) u80 80),Z2032,Z2032⟩,⟨(R u60 Z2947 60),(R Z7538 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4499 u56 56) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u94 Z1344 94),Z5599,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 Z2219 108),Z7148,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3317,Z7710,Z3317,Z3317⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4813,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u94 (R u93 Z1528 93) 94),(R (R Z5848 u56 56) u120 120),(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7298 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1019,Z5194,Z1019,Z1019⟩,⟨(R u109 Z1905 109),Z6833,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7456 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z310,(R Z4222 u103 103),Z310,Z310⟩,⟨Z1184,Z5419,Z1184,Z1184⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6987,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R Z2994 u124 124),Z7597,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z491,(R (R Z4605 u56 56) u120 120),Z491,Z491⟩,⟨Z1383,(R (R Z5643 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u45 Z2298 45),(R (R Z7196 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3352,Z7745,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4851 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,Z6723,Z1606,Z1606⟩,⟨(R u49 Z2495 49),Z7351,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z934,(R Z5080 u103 103),Z934,Z934⟩,⟨Z1712,(R (R Z6764 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3868,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1039,Z5259,Z1039,Z1039⟩,⟨Z1960,(R Z6862 u64 64),Z1960,Z1960⟩,⟨(R Z2757 u56 56),(R (R Z7484 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z354,Z4346,Z354,Z354⟩,⟨Z1230,(R (R Z5499 u56 56) u120 120),Z1230,Z1230⟩,⟨(R Z2158 u44 44),(R (R Z7070 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7651 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z525,(R (R Z4696 u56 56) u120 120),Z525,Z525⟩,⟨(R u60 Z1422 60),(R Z5727 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2332 45),Z7239,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3452,(R Z7795 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3703,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z984,(R (R Z5111 u56 56) u120 120),Z984,Z984⟩,⟨Z1765,(R (R Z6789 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2556 113),(R (R Z7423 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z262,(R Z4019 u103 103),Z262,Z262⟩,⟨(R Z1120 u30 30),(R (R Z5299 u56 56) u120 120),(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z1984,Z6918,Z1984,Z1984⟩,⟨(R (R Z2809 u56 56) u63 63),Z7513,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z382,Z4443,Z382,Z382⟩,⟨Z1278,(R (R Z5555 u56 56) u120 120),Z1278,Z1278⟩,⟨Z2187,Z7091,Z2187,Z2187⟩,⟨(R u127 Z3242 127),Z7689,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u12 Z573 12),Z4771,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R Z1460 u76 76),(R Z5794 u103 103),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2382,Z7270,Z2382,Z2382⟩,Z3496⟩⟩,⟨⟨⟨Z87,Z3758,Z87,Z87⟩,⟨Z1001,Z5158,Z1001,Z1001⟩,⟨Z1821,Z6812,Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z290,Z4162,Z290,Z290⟩,⟨Z1158,(R (R Z5374 u100 100) u103 103),Z1158,Z1158⟩,⟨Z2039,Z6949,Z2039,Z2039⟩,⟨(R u60 Z2957 60),(R Z7563 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4539 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,(R Z5611 u100 100),Z1348,Z1348⟩,⟨(R u108 Z2223 108),(R Z7166 u64 64),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3322,(R Z7726 u64 64),Z3322,Z3322⟩⟩,⟨⟨Z724,Z4826,Z724,Z724⟩,⟨(R u94 (R u93 Z1532 93) 94),(R (R Z6301 u16 16) u80 80),(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7303 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1023,(R (R Z5204 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1931,Z6839,Z1931,Z1931⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z323,Z4246,Z323,Z323⟩,⟨(R (R Z1198 u85 85) u95 95),(R Z5433 u100 100),(R (R Z1198 u85 85) u95 95),(R (R Z1198 u85 85) u95 95)⟩,⟨Z2083,Z7006,Z2083,Z2083⟩,⟨Z2999,Z7607,Z2999,Z2999⟩⟩,⟨⟨Z503,(R Z4627 u103 103),Z503,Z503⟩,⟨Z1395,(R (R Z5659 u56 56) u120 120),Z1395,Z1395⟩,⟨(R u45 Z2302 45),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3373,(R Z7758 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4864 u56 56) u100 100) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z6734,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),Z7367,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3660,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z954,Z5086,Z954,Z954⟩,⟨Z1734,Z6774,Z1734,Z1734⟩,⟨(R u49 Z2528 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3876,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1095,(R Z5268 u100 100),Z1095,Z1095⟩,⟨Z1965,Z6875,Z1965,Z1965⟩,⟨Z2777,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z360,(R (R Z4355 u56 56) u120 120),Z360,Z360⟩,⟨Z1239,(R Z5522 u100 100),Z1239,Z1239⟩,⟨(R u108 Z2165 108),(R (R Z7074 u16 16) u80 80),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7659 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z554,(R (R Z4716 u56 56) u120 120),Z554,Z554⟩,⟨(R u60 Z1426 60),(R (R Z5743 u56 56) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2336 45),Z7246,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3458,Z7808,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,Z5125,Z989,Z989⟩,⟨Z1782,Z6793,Z1782,Z1782⟩,⟨(R u49 Z2576 49),(R (R Z7428 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z267,(R (R Z4035 u56 56) u120 120),Z267,Z267⟩,⟨(R u94 Z1135 94),Z5328,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1996,(R (R Z6934 u16 16) u80 80),Z1996,Z1996⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7521 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z389,(R (R Z4453 u56 56) u120 120),Z389,Z389⟩,⟨Z1316,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1316,Z1316⟩,⟨Z2209,Z7110,Z2209,Z2209⟩,⟨(R u127 (R (R Z3259 u95 95) u125 125) 127),Z7697,(R u127 (R (R Z3259 u95 95) u125 125) 127),(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4786,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z5812 u56 56) u120 120),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2393 45),(R Z7282 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1005,Z1005⟩,⟨Z1828,Z6818,Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z295,(R (R Z4174 u56 56) u120 120),Z295,Z295⟩,⟨Z1166,(R Z5380 u100 100),Z1166,Z1166⟩,⟨Z2048,Z6968,Z2048,Z2048⟩,⟨(R u60 Z2962 60),Z7572,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z459,(R (R (R Z4573 u56 56) u100 100) u120 120),Z459,Z459⟩,⟨(R Z1357 u89 89),(R (R Z5621 u56 56) u120 120),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2241,Z7182,Z2241,Z2241⟩,⟨Z3328,Z7733,Z3328,Z3328⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4834 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u94 (R u93 Z1536 93) 94),(R (R Z6343 u16 16) u80 80),(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,⟨(R u108 Z2466 108),Z7308,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3825,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1027,(R (R Z5218 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1940,Z6845,Z1940,Z1940⟩,⟨(R u113 Z2713 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z331,Z4262,Z331,Z331⟩,⟨Z1203,Z5445,Z1203,Z1203⟩,⟨(R u109 Z2110 109),Z7012,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3025 u63 63),(R Z7611 u64 64),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4643 u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R (R Z1408 u89 89) u95 95),(R Z5681 u103 103),(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,⟨(R u45 Z2308 45),Z7209,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3390,(R Z7768 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z905,(R (R (R Z4879 u56 56) u103 103) u120 120),Z905,Z905⟩,⟨(R u94 Z1647 94),(R Z6747 u64 64),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u113 Z2511 113),Z7375,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z921,(R (R Z4899 u56 56) u120 120),Z921,Z921⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6754,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z157,Z3855,Z157,Z157⟩,⟨Z1032,(R (R Z5243 u56 56) u120 120),Z1032,Z1032⟩,⟨Z1948,Z6853,Z1948,Z1948⟩,⟨Z2743,(R (R Z7476 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z347,Z4306,Z347,Z347⟩,⟨Z1213,(R Z5467 u100 100),Z1213,Z1213⟩,⟨Z2133,Z7039,Z2133,Z2133⟩,⟨(R u127 Z3044 127),Z7634,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4677 u56 56) u120 120),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1414,(R (R Z5703 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z7227,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3417,Z7774,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z962,(R Z5094 u103 103),Z962,Z962⟩,⟨Z1756,(R (R Z6781 u16 16) u80 80),Z1756,Z1756⟩,⟨(R u113 Z2549 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3954,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1107,(R (R Z5281 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1971,(R Z6883 u64 64),Z1971,Z1971⟩,⟨(R Z2783 u120 120),Z7496,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z372,(R Z4390 u103 103),Z372,Z372⟩,⟨(R Z1250 u120 120),(R Z5542 u100 100),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2174 108),(R (R Z7080 u16 16) u80 80),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7666 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z559 u76 76),Z4757,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u60 Z1431 60),(R (R (R (R Z5764 u56 56) u100 100) u103 103) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2357 109),Z7257,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3465,Z7833,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z994,Z5146,Z994,Z994⟩,⟨Z1811,Z6801,Z1811,Z1811⟩,⟨(R u49 Z2589 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z282,Z4134,Z282,Z282⟩,⟨Z1140,(R Z5342 u100 100),Z1140,Z1140⟩,⟨Z2003,(R (R Z6940 u16 16) u80 80),Z2003,Z2003⟩,⟨(R u113 Z2927 113),Z7534,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4482 u103 103),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1328 u30 30),(R (R Z5582 u56 56) u120 120),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R Z2214 u44 44),Z7137,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3294 127),Z7707,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z689,(R Z4805 u103 103),Z689,Z689⟩,⟨(R u29 Z1477 29),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2412 109),(R (R Z7295 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1014,Z5181,Z1014,Z1014⟩,⟨(R Z1840 u44 44),Z6829,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u60 Z2648 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z300,Z4202,Z300,Z300⟩,⟨Z1174,(R (R Z5404 u56 56) u120 120),Z1174,Z1174⟩,⟨(R Z2056 u56 56),Z6979,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2989,(R Z7587 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u12 Z475 12),(R Z4584 u100 100),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1380,(R (R Z5634 u56 56) u120 120),Z1380,Z1380⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R Z7192 u16 16) u80 80),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨Z3339,Z7742,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u95 95),(R (R Z4845 u56 56) u120 120),(R (R (R Z774 u77 77) u80 80) u95 95),(R (R (R Z774 u77 77) u80 80) u95 95)⟩,⟨(R u29 Z1564 29),Z6719,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2485 u80 80),Z7335,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z931,Z5071,Z931,Z931⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6759,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z164,Z3861,Z164,Z164⟩,⟨Z1036,(R Z5250 u103 103),Z1036,Z1036⟩,⟨Z1954,Z6859,Z1954,Z1954⟩,⟨Z2753,(R (R Z7480 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R Z351 u103 103),Z4326,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1224 u56 56),(R (R Z5490 u56 56) u120 120),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2154,Z7054,Z2154,Z2154⟩,⟨(R u60 Z3056 60),(R Z7642 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u12 Z521 12),(R (R Z4693 u56 56) u120 120),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u12 Z1419 12),(R (R Z5721 u56 56) u120 120),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2329,Z7232,Z2329,Z2329⟩,⟨Z3437,Z7788,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,Z5102,Z970,Z970⟩,⟨(R Z1761 u100 100),(R (R Z6785 u16 16) u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2553 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z256,Z3994,Z256,Z256⟩,⟨(R Z1116 u30 30),(R (R (R Z5288 u56 56) u103 103) u120 120),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z1975,Z6898,Z1975,Z1975⟩,⟨Z2787,Z7506,Z2787,Z2787⟩⟩,⟨⟨(R Z378 u16 16),Z4427,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u29 Z1255 29),(R Z5549 u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2178 108),Z7085,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u94 Z3199 94),(R Z7681 u64 64),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4764 u56 56) u120 120),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1441,(R (R (R Z5779 u56 56) u100 100) u120 120),Z1441,Z1441⟩,⟨(R u109 Z2361 109),Z7266,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3491,(R Z7845 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z998,(R (R (R Z5153 u56 56) u100 100) u120 120),Z998,Z998⟩,⟨(R Z1815 u100 100),Z6806,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2603 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z287,Z4147,Z287,Z287⟩,⟨Z1153,Z5352,Z1153,Z1153⟩,⟨Z2034,(R (R Z6944 u16 16) u80 80),Z2034,Z2034⟩,⟨(R u60 Z2949 60),Z7552,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z405 u80 80),Z4506,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u94 Z1345 94),(R (R Z5604 u56 56) u120 120),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u108 Z2220 108),(R Z7151 u64 64),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3318,(R Z7711 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4818 u103 103),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u94 (R u93 Z1529 93) 94),(R (R Z5853 u56 56) u120 120),(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,⟨Z2435,(R (R Z7299 u16 16) u80 80),Z2435,Z2435⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1020,Z5196,Z1020,Z1020⟩,⟨(R u109 Z1906 109),Z6834,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2677 u100 100) u120 120),(R (R Z7457 u16 16) u80 80),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z320,(R Z4223 u103 103),Z320,Z320⟩,⟨Z1193,(R Z5421 u100 100),Z1193,Z1193⟩,⟨(R (R Z2080 u103 103) u120 120),Z6989,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z2995 u124 124),Z7599,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z492,(R (R Z4606 u56 56) u120 120),Z492,Z492⟩,⟨Z1384,(R (R Z5648 u56 56) u120 120),Z1384,Z1384⟩,⟨(R u45 Z2299 45),(R (R Z7197 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3357,Z7746,Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4855 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1627 u16 16) u30 30),Z6725,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u49 Z2497 49),Z7354,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,Z5081,Z936,Z936⟩,⟨Z1723,Z6769,Z1723,Z1723⟩,⟨(R u49 Z2525 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3873,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1040,(R Z5260 u103 103),Z1040,Z1040⟩,⟨Z1961,Z6869,Z1961,Z1961⟩,⟨Z2768,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z356,Z4350,Z356,Z356⟩,⟨Z1232,(R (R Z5504 u56 56) u120 120),Z1232,Z1232⟩,⟨(R Z2159 u44 44),(R (R Z7071 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 (R Z3076 u44 44) 60),Z7652,(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨Z531,Z4702,Z531,Z531⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2333 45),Z7240,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3454,(R Z7796 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z985,Z5113,Z985,Z985⟩,⟨Z1770,(R (R Z6790 u16 16) u80 80),Z1770,Z1770⟩,⟨(R u113 Z2557 113),(R (R Z7424 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z263,Z4023,Z263,Z263⟩,⟨(R u94 Z1132 94),(R (R Z5303 u56 56) u120 120),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1987,Z6924,Z1987,Z1987⟩,⟨(R Z2810 u56 56),Z7516,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z383,Z4446,Z383,Z383⟩,⟨Z1307,Z5557,Z1307,Z1307⟩,⟨Z2189,(R Z7094 u64 64),Z2189,Z2189⟩,⟨(R u127 Z3243 127),Z7691,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u12 Z579 12),Z4772,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5798 u56 56) u120 120),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2383 45),(R Z7271 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3498⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,⟨Z1002,(R (R Z5161 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1822,Z6813,Z1822,Z1822⟩,⟨(R u113 Z2613 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z291,Z4166,Z291,Z291⟩,⟨Z1160,(R Z5375 u100 100),Z1160,Z1160⟩,⟨Z2041,Z6956,Z2041,Z2041⟩,⟨(R u60 Z2958 60),Z7567,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4546,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1350 94),(R (R (R Z5613 u56 56) u100 100) u120 120),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u108 Z2224 108),(R Z7169 u64 64),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3323,Z7727,Z3323,Z3323⟩⟩,⟨⟨(R Z745 u16 16),Z4827,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u94 (R u93 Z1533 93) 94),(R (R Z6303 u16 16) u80 80),(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7305 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3818,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1024,Z5209,Z1024,Z1024⟩,⟨Z1934,Z6840,Z1934,Z1934⟩,⟨(R u49 Z2682 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z325,Z4247,Z325,Z325⟩,⟨(R Z1199 u95 95),(R Z5435 u103 103),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u45 Z2084 45),(R Z7008 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3002 60),Z7608,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z505,(R (R (R Z4634 u56 56) u103 103) u120 120),Z505,Z505⟩,⟨Z1396,(R (R (R Z5668 u56 56) u100 100) u120 120),Z1396,Z1396⟩,⟨(R u45 Z2303 45),Z7202,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3375,(R Z7762 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z883,(R Z4868 u103 103),Z883,Z883⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),Z6736,(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2508 113),Z7371,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z957,Z5089,Z957,Z957⟩,⟨Z1735,Z6776,Z1735,Z1735⟩,⟨(R u49 Z2529 49),(R (R Z7411 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3877,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1096,(R (R Z5269 u100 100) u103 103),Z1096,Z1096⟩,⟨Z1966,(R Z6877 u64 64),Z1966,Z1966⟩,⟨Z2779,Z7489,Z2779,Z2779⟩⟩,⟨⟨Z363,Z4362,Z363,Z363⟩,⟨Z1241,Z5523,Z1241,Z1241⟩,⟨(R u108 Z2166 108),(R (R Z7076 u16 16) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7662,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z555,Z4751,Z555,Z555⟩,⟨(R u12 Z1427 12),(R (R Z5748 u56 56) u120 120),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2337 45),Z7248,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3460,Z7809,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z990,(R (R Z5134 u56 56) u120 120),Z990,Z990⟩,⟨Z1783,Z6794,Z1783,Z1783⟩,⟨(R u49 Z2578 49),(R (R Z7429 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z270,Z4043,Z270,Z270⟩,⟨(R u94 Z1136 94),Z5329,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1998,(R (R Z6935 u16 16) u80 80),Z1998,Z1998⟩,⟨(R u49 Z2895 49),Z7522,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z391,(R (R Z4454 u56 56) u120 120),Z391,Z391⟩,⟨Z1321,(R (R Z5568 u56 56) u120 120),Z1321,Z1321⟩,⟨(R Z2210 u44 44),(R Z7117 u64 64),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 (R (R Z3260 u95 95) u125 125) 127),Z7699,(R u127 (R (R Z3260 u95 95) u125 125) 127),(R u127 (R (R Z3260 u95 95) u125 125) 127)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4789 u100 100),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1473 29),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2395 45),Z7284,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1006,(R Z5170 u103 103),Z1006,Z1006⟩,⟨Z1830,Z6820,Z1830,Z1830⟩,⟨(R u113 Z2617 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z296,(R (R Z4175 u56 56) u120 120),Z296,Z296⟩,⟨Z1167,(R (R Z5386 u56 56) u120 120),Z1167,Z1167⟩,⟨Z2052,(R Z6970 u64 64),Z2052,Z2052⟩,⟨Z2965,(R Z7577 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u12 Z460 12),(R (R (R Z4574 u56 56) u100 100) u120 120),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1360,Z5623,Z1360,Z1360⟩,⟨(R u108 Z2269 108),Z7183,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3331,Z7735,Z3331,Z3331⟩⟩,⟨⟨Z750,Z4836,Z750,Z750⟩,⟨(R u94 Z1552 94),Z6449,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u108 Z2467 108),Z7310,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1028,Z5230,Z1028,Z1028⟩,⟨Z1943,(R Z6847 u64 64),Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z332,Z4270,Z332,Z332⟩,⟨Z1204,(R Z5446 u103 103),Z1204,Z1204⟩,⟨(R u109 Z2115 109),Z7022,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 Z3037 127),Z7618,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4658 u56 56) u120 120),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1409 u89 89) u95 95),(R (R (R Z5683 u56 56) u103 103) u120 120),(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,⟨(R u45 Z2312 45),Z7210,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3393,Z7770,Z3393,Z3393⟩⟩,⟨⟨Z906,(R Z4881 u103 103),Z906,Z906⟩,⟨Z1650,(R (R Z6749 u16 16) u80 80),Z1650,Z1650⟩,⟨(R u113 Z2512 113),(R Z7376 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,Z5062,Z922,Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6755,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u12 Z158 12),Z3858,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1033,Z5245,Z1033,Z1033⟩,⟨Z1949,(R Z6855 u64 64),Z1949,Z1949⟩,⟨Z2744,(R (R Z7477 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R Z348 u103 103),Z4314,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1215,(R (R (R Z5469 u56 56) u100 100) u120 120),Z1215,Z1215⟩,⟨Z2136,Z7047,Z2136,Z2136⟩,⟨Z3045,Z7635,Z3045,Z3045⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4678 u56 56) u120 120),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1415,(R (R Z5709 u100 100) u103 103),Z1415,Z1415⟩,⟨(R u109 Z2319 109),Z7228,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3432,(R Z7775 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z967,Z5097,Z967,Z967⟩,⟨Z1757,(R (R Z6782 u16 16) u80 80),Z1757,Z1757⟩,⟨(R u113 Z2550 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3986,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1108,Z5283,Z1108,Z1108⟩,⟨Z1972,(R (R Z6886 u16 16) u80 80),Z1972,Z1972⟩,⟨(R Z2784 u120 120),(R Z7500 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4406 u56 56) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1251 u120 120),(R (R Z5543 u100 100) u103 103),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2175 108),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7673,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4758 u100 100),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R (R Z5770 u56 56) u100 100) u120 120),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2358 109),Z7259,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3467,(R Z7836 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z995,(R Z5148 u100 100),Z995,Z995⟩,⟨(R (R Z1812 u100 100) u103 103),Z6802,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2590 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z284,Z4138,Z284,Z284⟩,⟨(R u94 Z1141 94),Z5345,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2030,(R (R Z6941 u16 16) u80 80),Z2030,Z2030⟩,⟨(R (R Z2942 u89 89) u125 125),Z7535,(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4483 u103 103),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1329 u30 30),Z5587,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2217 108),(R Z7144 u64 64),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3300 127),Z7708,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4806,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R u29 Z1483 29) u30 30),(R (R Z5839 u56 56) u120 120),(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7296 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1017,(R (R Z5183 u56 56) u120 120),Z1017,Z1017⟩,⟨Z1871,Z6830,Z1871,Z1871⟩,⟨(R Z2651 u56 56),(R (R Z7453 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z308,Z4206,Z308,Z308⟩,⟨Z1180,(R (R Z5408 u56 56) u120 120),Z1180,Z1180⟩,⟨Z2071,(R Z6981 u64 64),Z2071,Z2071⟩,⟨Z2992,Z7589,Z2992,Z2992⟩⟩,⟨⟨Z478,Z4602,Z478,Z478⟩,⟨Z1381,Z5636,Z1381,Z1381⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R Z7193 u16 16) u80 80),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨Z3341,Z7743,Z3341,Z3341⟩⟩,⟨⟨(R (R Z776 u77 77) u95 95),(R Z4849 u100 100),(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨(R u29 Z1565 29),Z6720,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),Z7345,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,Z5075,Z932,Z932⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6760,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,(R (R Z7403 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z173,Z3864,Z173,Z173⟩,⟨Z1037,Z5252,Z1037,Z1037⟩,⟨Z1956,Z6860,Z1956,Z1956⟩,⟨Z2754,(R (R Z7481 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R Z352 u103 103),(R Z4338 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1227 u56 56),Z5492,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2156,Z7060,Z2156,Z2156⟩,⟨(R u60 Z3061 60),Z7644,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4694 u56 56) u120 120),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u60 Z1420 60),Z5723,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2330 45),Z7235,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3439,(R Z7790 u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,Z5103,Z980,Z980⟩,⟨(R Z1762 u100 100),(R (R Z6787 u16 16) u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2554 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z259,Z4002,Z259,Z259⟩,⟨(R Z1117 u30 30),(R Z5290 u103 103),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1976,(R Z6900 u64 64),Z1976,Z1976⟩,⟨Z2803,(R Z7511 u64 64),Z2803,Z2803⟩⟩,⟨⟨(R Z379 u16 16),(R Z4430 u100 100),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1261 29),(R Z5551 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2180,Z7086,Z2180,Z2180⟩,⟨(R u94 Z3202 94),(R Z7684 u64 64),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u12 Z567 12),Z4766,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1444,(R (R (R Z5784 u56 56) u100 100) u120 120),Z1444,Z1444⟩,⟨(R u109 Z2362 109),Z7267,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3493,(R Z7847 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z999,(R Z5155 u100 100),Z999,Z999⟩,⟨(R Z1817 u103 103),Z6807,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z288,(R Z4158 u103 103),Z288,Z288⟩,⟨Z1154,Z5367,Z1154,Z1154⟩,⟨Z2035,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2035,Z2035⟩,⟨(R u60 Z2950 60),(R Z7556 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z406,(R Z4522 u103 103),Z406,Z406⟩,⟨(R u94 Z1346 94),(R (R Z5609 u100 100) u103 103),(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u108 Z2221 108),Z7158,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3319,Z7718,Z3319,Z3319⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4822 u56 56) u120 120),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 (R u93 Z1530 93) 94),(R (R Z5858 u56 56) u120 120),(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7301 u16 16) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1021,Z5197,Z1021,Z1021⟩,⟨(R Z1920 u103 103),Z6836,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z7458 u16 16) u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z321,(R (R Z4238 u56 56) u120 120),Z321,Z321⟩,⟨(R (R Z1195 u85 85) u95 95),(R (R Z5427 u56 56) u120 120),(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6996,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R Z2996 u124 124),Z7602,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z495,(R (R Z4607 u56 56) u120 120),Z495,Z495⟩,⟨Z1385,Z5654,Z1385,Z1385⟩,⟨(R u45 Z2300 45),(R (R Z7199 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3359,(R Z7747 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4859 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1628 u30 30) u64 64),Z6726,(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨(R u49 Z2505 49),Z7356,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,Z5082,Z941,Z941⟩,⟨Z1725,Z6771,Z1725,Z1725⟩,⟨(R u49 Z2526 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3874,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1041,Z5263,Z1041,Z1041⟩,⟨Z1962,(R Z6873 u64 64),Z1962,Z1962⟩,⟨Z2769,(R (R Z7486 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z357,Z4352,Z357,Z357⟩,⟨Z1233,(R Z5511 u100 100),Z1233,Z1233⟩,⟨(R Z2162 u44 44),(R (R Z7072 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7654,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z550,(R (R Z4714 u56 56) u120 120),Z550,Z550⟩,⟨Z1424,(R (R Z5734 u56 56) u120 120),Z1424,Z1424⟩,⟨(R u45 Z2334 45),Z7242,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3455,Z7803,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z986,(R Z5117 u100 100),Z986,Z986⟩,⟨Z1771,(R (R Z6791 u16 16) u80 80),Z1771,Z1771⟩,⟨(R u113 Z2558 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z264,Z4032,Z264,Z264⟩,⟨Z1133,(R (R Z5308 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1990,(R (R Z6932 u16 16) u80 80),Z1990,Z1990⟩,⟨(R u127 Z2828 127),Z7517,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z385,Z4450,Z385,Z385⟩,⟨Z1309,(R Z5560 u103 103),Z1309,Z1309⟩,⟨Z2204,Z7099,Z2204,Z2204⟩,⟨(R u127 Z3245 127),Z7694,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4775,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5803 u56 56) u120 120),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2384 45),Z7278,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1003,Z5163,Z1003,Z1003⟩,⟨Z1824,Z6815,Z1824,Z1824⟩,⟨(R u113 Z2614 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z293,Z4167,Z293,Z293⟩,⟨Z1161,(R Z5376 u100 100),Z1161,Z1161⟩,⟨Z2043,(R Z6958 u64 64),Z2043,Z2043⟩,⟨(R u60 Z2959 60),Z7569,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4547,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1351 94),(R Z5615 u100 100),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u108 Z2225 108),(R (R Z7173 u16 16) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3325,(R Z7731 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R Z746 u16 16),(R Z4828 u100 100),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u94 (R u93 Z1534 93) 94),(R (R Z6337 u16 16) u80 80),(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3821,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1025,Z5213,Z1025,Z1025⟩,⟨Z1936,Z6842,Z1936,Z1936⟩,⟨(R u49 Z2688 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z328,Z4254,Z328,Z328⟩,⟨Z1201,Z5438,Z1201,Z1201⟩,⟨(R u45 Z2089 45),Z7010,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z3007 60),Z7609,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4635 u56 56) u103 103) u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1406,(R Z5672 u103 103),Z1406,Z1406⟩,⟨(R u45 Z2304 45),Z7203,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3382,(R Z7765 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z894,(R (R Z4872 u56 56) u120 120),Z894,Z894⟩,⟨(R u94 Z1643 94),Z6740,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u113 Z2509 113),Z7372,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3677,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,Z5090,Z958,Z958⟩,⟨Z1736,(R Z6778 u64 64),Z1736,Z1736⟩,⟨(R u49 Z2530 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1101,(R (R (R Z5273 u56 56) u100 100) u120 120),Z1101,Z1101⟩,⟨Z1967,Z6878,Z1967,Z1967⟩,⟨Z2780,Z7490,Z2780,Z2780⟩⟩,⟨⟨Z365,Z4370,Z365,Z365⟩,⟨Z1244,(R (R Z5528 u56 56) u120 120),Z1244,Z1244⟩,⟨Z2170,(R (R Z7077 u16 16) u80 80),Z2170,Z2170⟩,⟨Z3158,Z7663,Z3158,Z3158⟩⟩,⟨⟨Z556,Z4753,Z556,Z556⟩,⟨(R u60 Z1428 60),(R (R Z5753 u100 100) u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2338 45),Z7249,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3462,Z7813,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z991,Z5139,Z991,Z991⟩,⟨Z1788,Z6795,Z1788,Z1788⟩,⟨(R u49 Z2579 49),(R (R Z7431 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z275,Z4122,Z275,Z275⟩,⟨Z1137,(R (R Z5336 u56 56) u120 120),Z1137,Z1137⟩,⟨Z1999,(R (R Z6936 u16 16) u80 80),Z1999,Z1999⟩,⟨(R u49 Z2902 49),Z7526,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z392,(R (R Z4455 u56 56) u120 120),Z392,Z392⟩,⟨Z1322,Z5570,Z1322,Z1322⟩,⟨(R Z2211 u44 44),Z7120,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 (R (R Z3261 u95 95) u125 125) 127),Z7702,(R u127 (R (R Z3261 u95 95) u125 125) 127),(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4795 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1474 29),(R Z5821 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2397 45),(R Z7286 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3765,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1007,(R (R Z5174 u56 56) u120 120),Z1007,Z1007⟩,⟨Z1831,Z6821,Z1831,Z1831⟩,⟨Z2628,(R (R Z7449 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z297,(R (R Z4176 u56 56) u120 120),Z297,Z297⟩,⟨Z1169,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1169,Z1169⟩,⟨(R Z2053 u56 56),Z6971,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2971,Z7580,Z2971,Z2971⟩⟩,⟨⟨(R u12 Z470 12),(R (R (R Z4575 u56 56) u100 100) u120 120),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1365,(R Z5626 u103 103),Z1365,Z1365⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z7188 u16 16) u80 80),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3333,Z7736,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z771 u77 77) u80 80) u95 95),Z4838,(R (R (R Z771 u77 77) u80 80) u95 95),(R (R (R Z771 u77 77) u80 80) u95 95)⟩,⟨(R u29 Z1554 29),Z6451,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2472 108),Z7311,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3569⟩⟩,⟨⟨⟨Z141,Z3841,Z141,Z141⟩,⟨Z1029,(R (R Z5231 u56 56) u120 120),Z1029,Z1029⟩,⟨Z1945,Z6848,Z1945,Z1945⟩,⟨(R (R Z2731 u85 85) u125 125),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩⟩,⟨⟨Z334,(R Z4274 u100 100),Z334,Z334⟩,⟨Z1206,(R (R Z5450 u56 56) u120 120),Z1206,Z1206⟩,⟨(R u109 Z2116 109),(R Z7026 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z3038 127),(R Z7622 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z510,(R (R Z4659 u56 56) u120 120),Z510,Z510⟩,⟨(R Z1410 u89 89),(R (R Z5689 u56 56) u120 120),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u109 Z2313 109),Z7219,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3395,Z7771,Z3395,Z3395⟩⟩,⟨⟨Z907,(R (R Z4885 u56 56) u120 120),Z907,Z907⟩,⟨(R (R Z1657 u80 80) u95 95),Z6750,(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨(R u113 Z2513 113),Z7383,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30618 ok30618)
