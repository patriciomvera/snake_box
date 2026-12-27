import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s33215 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391789) (lf 1099009161364930670) (lf 57349)) (node (lf 352291) (lf 954875282128011340) (lf 134155988795496) (lf 352291)) (node (lf 1630279) (lf 1080950779504345118) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 1008923970718318670) (lf 1925351) (lf 1925351))) (node (node (lf 1122313) (lf 3293529) (lf 9076897037348888281096) (lf 1122313)) (node (lf 16040452267) (lf 702645107438092312) (lf 9076870042139403075640) (lf 16040452267)) (node (lf 8707854107422429315212) (lf 117656200593448) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1925227) (lf 1130522262853320712) (lf 1925227) (lf 1925227))) (node (node (lf 7748434236364146507923) (lf 810737553593761820) (lf 134149948997646) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 7896125281440327368728) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254343) (lf 7527091332868290822190) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175177961) (lf 1130494775867523092) (lf 16175177961) (lf 16175177961))) (node (node (lf 31337759301641) (lf 1597480) (lf 6789149499130388987926) (lf 31337759301641)) (node (lf 2056383) (lf 7896161312436369653788) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 116560447045686) (lf 1663131) (lf 1663131)) (node (lf 8523751489) (lf 747687708499165220) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 1335435) (lf 3424567) (lf 8781289765007005958152) (lf 1335435)) (node (lf 30239724216359) (lf 131952334995534) (lf 8707691955289546227748) (lf 30239724216359)) (node (lf 15638143175) (lf 10604232734) (lf 15638143175) (lf 15638143175)) (node (lf 7315693637) (lf 9298239993616737894484) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3195235) (lf 101164465455116) (lf 13624270987)) (node (lf 7717969971) (lf 8264852997332330070040) (lf 7717969971) (lf 7717969971)) (node (lf 6510223439) (lf 11677319212) (lf 6510223439) (lf 6510223439)) (node (lf 110016824881924623630630988) (lf 10403020812) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 99516339658901) (lf 1080949679992627228) (lf 8781587005880947834894) (lf 99516339658901)) (node (lf 135801968320663) (lf 1008889887871205400) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 1080959575597367342) (lf 122609976533143) (lf 122609976533143)) (node (lf 13724936101522781798452) (lf 10403102742) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 119307280507017) (lf 131954482479148) (lf 118758262374436) (lf 119307280507017)) (node (lf 8389107741) (lf 86866653413406) (lf 8389107741) (lf 8389107741)) (node (lf 15101304989) (lf 112163071557696) (lf 15101304989) (lf 15101304989)) (node (lf 3482023) (lf 1130534359494672422) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 130851011411976) (lf 10000343173)) (node (lf 31338833174537) (lf 1135023662652096579) (lf 9076870031144286797860) (lf 31338833174537)) (node (lf 1044953874094915720) (lf 819754091852234792) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7449944167) (lf 1135030259856408672) (lf 7449944167) (lf 7449944167))) (node (node (lf 918820095354028164) (lf 3162487) (lf 8781397853597086302220) (lf 918820095354028164)) (node (lf 93091568025198314593337364) (lf 819738698689380376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 1008918473160097836) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574767) (lf 1130534357749841932) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 17044108140551) (lf 864777994370547742) (lf 134150351650836) (lf 17044108140551)) (node (lf 31339638497305) (lf 85767141785628) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709622509781) (lf 100067638165556) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975260759) (lf 11006148635) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1302683) (lf 864790088998453300) (lf 107764488110136) (lf 1302683)) (node (lf 4228243487) (lf 86869874671646) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 1008911878103760960) (lf 6375989279) (lf 6375989279)) (node (lf 3162391) (lf 1130522266879852612) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617368583) (lf 3539279) (lf 9002758780282980319240) (lf 2617368583)) (node (lf 59927477723173) (lf 123158389571680) (lf 9076870032243798425638) (lf 59927477723173)) (node (lf 100344827885064449117683724) (lf 954875276826345512) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911015) (lf 1130485978969063432) (lf 16040911015) (lf 16040911015))) (node (node (lf 783713206178758790) (lf 89620398571544) (lf 81373390077966) (lf 783713206178758790)) (node (lf 134702322458773) (lf 8855220865286147522584) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007239381) (lf 116556688949292) (lf 134705007239381) (lf 134705007239381)) (node (lf 1974385) (lf 1130512367651176462) (lf 1974385) (lf 1974385))) (node (node (lf 118209782161559) (lf 86869874860062) (lf 91269531746326) (lf 118209782161559)) (node (lf 499739) (lf 100066027552796) (lf 499739) (lf 499739)) (node (lf 1007711) (lf 138550545711156) (lf 1007711) (lf 1007711)) (node (lf 2056427) (lf 13959913552) (lf 2056427) (lf 2056427))) (node (node (lf 1302559) (lf 107215269249088) (lf 114362497499206) (lf 1302559)) (node (lf 614467) (lf 8855256897381701435422) (lf 614467) (lf 614467)) (node (lf 123709958095056) (lf 117661435084876) (lf 123709958095056) (lf 123709958095056)) (node (lf 3473695) (lf 1130531063778312272) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 548871) (lf 3359023) (lf 1130538762775740532) (lf 548871)) (node (lf 1400995) (lf 1080976068271767619) (lf 135256305746036) (lf 1400995)) (node (lf 12027736550504384708614) (lf 7896161313535881281566) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990891) (lf 15033172046) (lf 1990891) (lf 1990891))) (node (node (lf 9740061028098481635332) (lf 3440987) (lf 7674485122781442850828) (lf 9740061028098481635332)) (node (lf 12819226767) (lf 6715317487938654404632) (lf 8560262135479863541828) (lf 12819226767)) (node (lf 61028331806735) (lf 123153758814248) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726059) (lf 1071941932593037320) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801155093) (lf 864776894858919964) (lf 8560027918612425900046) (lf 46732801155093)) (node (lf 93696104730989123407757334) (lf 1008889885857792024) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003799) (lf 100067235512366) (lf 65426781003799) (lf 65426781003799)) (node (lf 1990771) (lf 1130512368053829652) (lf 1990771) (lf 1990771))) (node (node (lf 48929945329673) (lf 98966985670700) (lf 7969822184643240591382) (lf 48929945329673)) (node (lf 1400987) (lf 8855401011470265925660) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 117659958689846) (lf 6510321741) (lf 6510321741)) (node (lf 8389402689) (lf 1071946881670430756) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 82472499068936) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 639043) (lf 7305793448880598712356) (lf 88859811120685952352403462)) (node (lf 15638077637) (lf 5234851880) (lf 15638077637) (lf 15638077637)) (node (lf 6778560549) (lf 1135023662786642004) (lf 6778560549) (lf 6778560549))) (node (node (lf 3020005387) (lf 3228009) (lf 118756651761676) (lf 3020005387)) (node (lf 12282388627) (lf 711652312464211992) (lf 12282388627) (lf 12282388627)) (node (lf 7583965261) (lf 98964502642732) (lf 7583965261) (lf 7583965261)) (node (lf 139104396091621) (lf 828747552983023628) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136316053) (lf 13087506460) (lf 8781713106670514438158) (lf 117110136316053)) (node (lf 9076626847213796245654) (lf 10201579544) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 8265096203806836424750) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664576213) (lf 882790749182656534) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 119309428007061) (lf 138546787147820) (lf 134151425392676) (lf 119309428007061)) (node (lf 12685058205) (lf 1134993975837786142) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 963875879145553984) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 1130512370469748792) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 6789140484234552836104) (lf 11074117765)) (node (lf 57728185999397) (lf 14362894422) (lf 7674674288259443916838) (lf 57728185999397)) (node (lf 15772262603) (lf 1008905279020367912) (lf 15772262603) (lf 15772262603)) (node (lf 7986864231) (lf 16912466044) (lf 7986864231) (lf 7986864231))) (node (node (lf 3154370575) (lf 3187075) (lf 8560117989505461846028) (lf 3154370575)) (node (lf 101716973740181) (lf 954846689523761176) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369477) (lf 112158642372652) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826438094895) (lf 1130538755796418572) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 30238650327059) (lf 86866653634590) (lf 7305649324896429572116) (lf 30238650327059)) (node (lf 101717107974297) (lf 783712100156801052) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564384921) (lf 112162266251316) (lf 14564384921) (lf 14564384921)) (node (lf 13798700558169410289718) (lf 11140382747) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10478020865789331144716) (lf 1008905283517022260) (lf 127555697705016) (lf 10478020865789331144716)) (node (lf 12953575599) (lf 7895990176750040891422) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 963882476215320652) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 1130534361507938372) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4765048839) (lf 3375445) (lf 8560117987306438590472) (lf 4765048839)) (node (lf 11068532857727317475340) (lf 1135039060579942512) (lf 7674737348549831868472) (lf 11068532857727317475340)) (node (lf 114912724082829) (lf 1135019264605519912) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266164902) (lf 738675560167014408) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5435924489) (lf 864780748853870616) (lf 8559964868217642598414) (lf 5435924489)) (node (lf 9002839869819446395028) (lf 98966247473176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206549) (lf 117656200593452) (lf 134705007206549) (lf 134705007206549)) (node (lf 7584211049) (lf 1044920335231418382) (lf 7584211049) (lf 7584211049))) (node (node (lf 118208171532423) (lf 95668450738216) (lf 114359276273686) (lf 118208171532423)) (node (lf 1007679) (lf 105563585773596) (lf 1007679) (lf 1007679)) (node (lf 1810643) (lf 105565330604086) (lf 1810643) (lf 1810643)) (node (lf 114852565098911132447113276) (lf 15570526312) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10551960982613777399830) (lf 1080969471201927232) (lf 134153707094086) (lf 10551960982613777399830)) (node (lf 1663171) (lf 7527136360068471586846) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 9298167931624653324364) (lf 942181) (lf 942181)) (node (lf 3195173) (lf 1130531064315183192) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3506479) (lf 6789032397843495747592) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1135019264605519939) (lf 7969741127546529169444) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 963857190132301854) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 1135039055815114830) (lf 1990819) (lf 1990819))) (node (node (lf 1138699) (lf 3318163) (lf 7969660049559096819724) (lf 1138699)) (node (lf 8781505959233624260750) (lf 85772107743256) (lf 8781695128555888640080) (lf 8781505959233624260750)) (node (lf 100948774286038799349235726) (lf 16912449576) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 1107970729612066824) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840614172431630340) (lf 918841536836894748) (lf 8781397854696597929998) (lf 83418980840614172431630340)) (node (lf 105015777091751) (lf 83571340066840) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151126) (lf 7896071250339426730030) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662547) (lf 1130531059751780372) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330573011789929414664) (lf 112161125400620) (lf 8560226081394077073430) (lf 10330573011789929414664)) (node (lf 4362575925) (lf 131951865233436) (lf 4362575925) (lf 4362575925)) (node (lf 8389369941) (lf 1008906380545622070) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 1130511269750145062) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 90169080578056) (lf 2483101701)) (node (lf 819750800901554310) (lf 8456355907) (lf 9076680879959936892964) (lf 819750800901554310)) (node (lf 15637979273) (lf 360488) (lf 15637979273) (lf 15637979273)) (node (lf 15638241445) (lf 1080981566769725526) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167751181) (lf 3195245) (lf 134149814779916) (lf 5167751181)) (node (lf 31339638579237) (lf 83568118530072) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948557) (lf 954868679756480556) (lf 16174948557) (lf 16174948557)) (node (lf 9298240007368016167116) (lf 1130512367516958732) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 6641530511650192507012) (lf 85770363232284) (lf 7674521155976508391444) (lf 6641530511650192507012)) (node (lf 35737953558581) (lf 711654508266242076) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 963865986225324078) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664330421) (lf 1044920335768289302) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 972878684850667668) (lf 95668451000366) (lf 108862791794726) (lf 972878684850667668)) (node (lf 1564735) (lf 864777994169057310) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 105561572622400) (lf 6510338135) (lf 6510338135)) (node (lf 3408145) (lf 1130531062167699512) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 8707601867903835865096) (lf 13221798021)) (node (lf 10920940896786378424328) (lf 1080987068958376032) (lf 8781478932684030279718) (lf 10920940896786378424328)) (node (lf 44535388921925) (lf 963870381587218472) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798631) (lf 138005084799003) (lf 7986798631) (lf 7986798631))) (node (node (lf 43433863667727) (lf 3473789) (lf 8707754992490189996044) (lf 43433863667727)) (node (lf 134702322573461) (lf 10200907800) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610133) (lf 639020) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192090799) (lf 9530466318) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 87421443301523) (lf 1080953531370700830) (lf 7305658332095684329492) (lf 87421443301523)) (node (lf 105565532897460) (lf 85770363043868) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101272217) (lf 7896161325630509187124) (lf 15101272217) (lf 15101272217)) (node (lf 1112522164304265398) (lf 16845832248) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 85837127663780156267462668) (lf 864791194952532022) (lf 135252279214136) (lf 85837127663780156267462668)) (node (lf 12819226783) (lf 9297942726354516951070) (lf 12819226783) (lf 12819226783)) (node (lf 6510321745) (lf 1135019264605536332) (lf 6510321745) (lf 6510321745)) (node (lf 3391773) (lf 1130517868967493702) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 7969876220142187741192) (lf 13355786375)) (node (lf 61026049810471) (lf 16912449603) (lf 9076689898154307928120) (lf 61026049810471)) (node (lf 130306155323589) (lf 639016) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282160193960349040680) (lf 1130504670667014152) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 149538950184968) (lf 13087473688) (lf 101164599672846) (lf 149538950184968)) (node (lf 31339772796967) (lf 100065759117336) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406036) (lf 123153758814252) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695761) (lf 1130534357884059662) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7896026205551489900690) (lf 112155286634531) (lf 134150485868566) (lf 7896026205551489900690)) (node (lf 1564861) (lf 8265060165114212745244) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 112162400469046) (lf 1827027) (lf 1827027)) (node (lf 1139548160517701820) (lf 15973179502) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 122606218043535) (lf 1135012667535679552) (lf 129756331606096) (lf 122606218043535)) (node (lf 11953868503918561476612) (lf 105563719991326) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 942187) (lf 1080976069211586636) (lf 942187) (lf 942187)) (node (lf 3211559) (lf 1130538760896692312) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 6051171642093026263048) (lf 1204359)) (node (lf 125355399856260) (lf 112163273293900) (lf 7231952429390097743908) (lf 125355399856260)) (node (lf 13356277897) (lf 131951999451166) (lf 13356277897) (lf 13356277897)) (node (lf 7852597349) (lf 963886876946251860) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3490145) (lf 8559964867118130970636) (lf 9597722763)) (node (lf 16107700398) (lf 6420178589958019465240) (lf 9076843038133824847960) (lf 16107700398)) (node (lf 53331750412365) (lf 918829986595848236) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930637) (lf 666609712476880908) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108257235091) (lf 954870333855924252) (lf 8560117990604973473806) (lf 117108257235091)) (node (lf 135802102669463) (lf 117657945423896) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 864786794422992942) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 1098963531162615828) (lf 2007157) (lf 2007157))) (node (node (lf 84122774184073) (lf 117653515894819) (lf 101166076067876) (lf 84122774184073)) (node (lf 4094074909) (lf 10470015004) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 12214845494) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 1044926383417786406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 114358336749576) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1080980466318344259) (lf 8707908128071660404772) (lf 8486322024707295297670)) (node (lf 15638143113) (lf 1008901980485435432) (lf 15638143113) (lf 15638143113)) (node (lf 16443547845) (lf 9298240000213807661152) (lf 16443547845) (lf 16443547845))) (node (node (lf 85771370446980) (lf 3482023) (lf 8781388846397831544844) (lf 85771370446980)) (node (lf 64325255864341) (lf 1134990677302902808) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 1135012667535654956) (lf 5839167571) (lf 5839167571)) (node (lf 1135037413930598604) (lf 1130522263121756172) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7822230220957683957892) (lf 783715955963707422) (lf 108861583835156) (lf 7822230220957683957892)) (node (lf 35737953558553) (lf 85764860084252) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549291054346977364) (lf 131953073193006) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1103514964915290292) (lf 1098963531296833558) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 237595) (lf 13087653934) (lf 129753513033766) (lf 237595)) (node (lf 8523358271) (lf 1008893184392396830) (lf 8523358271) (lf 8523358271)) (node (lf 6376054863) (lf 963875881829974080) (lf 6376054863) (lf 6376054863)) (node (lf 3522833) (lf 1130537659237564472) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1543577607) (lf 3539277) (lf 7674593206973476683784) (lf 1543577607)) (node (lf 15772016811) (lf 15033983072) (lf 8560226090190170095654) (lf 15772016811)) (node (lf 59928820162573) (lf 1008911876090232872) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257863) (lf 1130481580922486792) (lf 15638257863) (lf 15638257863))) (node (node (lf 86871016292486) (lf 3473791) (lf 9076770938758344933388) (lf 86871016292486)) (node (lf 134702591025317) (lf 7527055291976643887128) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 1008922871206674476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1080995317913796782) (lf 828747553117241358) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615985504407) (lf 13087522846) (lf 8707754996888236507156) (lf 100615985504407)) (node (lf 105565532881048) (lf 7896017197248293535772) (lf 105565532881048) (lf 105565532881048)) (node (lf 1007709) (lf 963869284760207412) (lf 1007709) (lf 1007709)) (node (lf 1024123) (lf 16845930564) (lf 1024123) (lf 1024123))) (node (node (lf 990878240020267148) (lf 918839888039215168) (lf 127556503011396) (lf 990878240020267148)) (node (lf 12953559225) (lf 98966650126366) (lf 12953559225) (lf 12953559225)) (node (lf 123709890961617) (lf 8855392030659290234956) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522845) (lf 1130537660177088582) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3539287) (lf 9076734907762302648328) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 1597566) (lf 8560262128882793775160) (lf 11142328850567594852366)) (node (lf 8707854109071898132676) (lf 14227767336) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1621357445551783976) (lf 1130512367248523272) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 12013707411) (lf 89620666974236) (lf 118756785979406) (lf 12013707411)) (node (lf 65424767508503) (lf 8265006119719660945432) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 1032236) (lf 1761367) (lf 1761367)) (node (lf 132507192107217) (lf 698140415546802196) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1253401) (lf 123156241842216) (lf 7231862349700968775702) (lf 1253401)) (node (lf 2056381) (lf 918820094346887196) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 12214452278) (lf 1728715) (lf 1728715)) (node (lf 8523849841) (lf 16509747227) (lf 8523849841) (lf 8523849841))) (node (node (lf 999903581552459918) (lf 107215269642304) (lf 130856380121176) (lf 999903581552459918)) (node (lf 14295867589) (lf 112160789856286) (lf 14295867589) (lf 14295867589)) (node (lf 1925349) (lf 1008922871206674510) (lf 1925349) (lf 1925349)) (node (lf 3375401) (lf 1108013062084804712) (lf 3375401) (lf 3375401)))))) (node (node (node (node (node (lf 155653) (lf 3440941) (lf 1130537662861443182) (lf 155653)) (node (lf 417827) (lf 954875276826345539) (lf 135255500439656) (lf 417827)) (node (lf 12027736550504854511682) (lf 10603839518) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990887) (lf 1080981565829988430) (lf 1990887) (lf 1990887))) (node (node (lf 1677795335) (lf 3342681) (lf 78074720927756) (lf 1677795335)) (node (lf 12819226791) (lf 702645107706527768) (lf 7969885260326791331908) (lf 12819226791)) (node (lf 8707854109071898083468) (lf 1080987063388209192) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976939) (lf 1044920334828765192) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 878300893853155356) (lf 135249460641806) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 8855355973274968883224) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 819750794927980590) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175177937) (lf 1130504671472320532) (lf 16175177937) (lf 16175177937))) (node (node (lf 48929945346057) (lf 138549404860456) (lf 8560036930209727168534) (lf 48929945346057)) (node (lf 1466539) (lf 8265096193911231774748) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 9298113876334496874550) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523620417) (lf 828752501791981604) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 1597579) (lf 3178809) (lf 9076437670186895654920) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 131948912164931) (lf 8781478931584518651940) (lf 88858040197222780681601030)) (node (lf 14564253833) (lf 1134993975972691998) (lf 14564253833) (lf 14564253833)) (node (lf 7315693605) (lf 1080980467258097748) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3309923) (lf 107761535320076) (lf 13624500363)) (node (lf 12282405043) (lf 8855148807692109463576) (lf 12282405043) (lf 12282405043)) (node (lf 7583965263) (lf 963869282075574316) (lf 7583965263) (lf 7583965263)) (node (lf 139104396091627) (lf 9396248588) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108525703317) (lf 1080971123422527516) (lf 9076734911060837531662) (lf 117108525703317)) (node (lf 7010591510958326464662) (lf 131951596797976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 11677581358) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936101522781667380) (lf 10067337238) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 119309428007063) (lf 1335340) (lf 127554355527716) (lf 119309428007063)) (node (lf 12953559221) (lf 1008893184392364062) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 9298077853035035983936) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 1130537658029604902) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 134149546344456) (lf 11074084997)) (node (lf 57728185999399) (lf 1135023667417153620) (lf 9076897052742051069988) (lf 57728185999399)) (node (lf 1044953874766020744) (lf 98961281417256) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 7986815079) (lf 138554572243056) (lf 7986815079) (lf 7986815079))) (node (node (lf 112160656171140) (lf 3252619) (lf 9076545758776975998988) (lf 112160656171140)) (node (lf 93091568025196665124454420) (lf 864774695634173976) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309215443) (lf 1080976068271767596) (lf 16309215443) (lf 16309215443)) (node (lf 62129856700463) (lf 1098963530625744908) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 30238650343447) (lf 918823944785068062) (lf 135249863294996) (lf 30238650343447)) (node (lf 35737953443865) (lf 954848888546983964) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564384981) (lf 8265006135112823734324) (lf 14564384981) (lf 14564384981)) (node (lf 69826975260727) (lf 11007123492) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1269907) (lf 918833290969448500) (lf 108863999754296) (lf 1269907)) (node (lf 8523341871) (lf 6715398556030482104350) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 131954281152576) (lf 8523603999) (lf 8523603999)) (node (lf 3277079) (lf 1130531062973005892) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764852231) (lf 3178833) (lf 7231952413996934955016) (lf 4764852231)) (node (lf 59926403915789) (lf 16107462768) (lf 9076897053841562697766) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 1008918473160097832) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781959) (lf 10402988040) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739465) (lf 107212584615960) (lf 8559955861018387841038) (lf 1006739465)) (node (lf 6936804533563976614036) (lf 95667712540696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771141) (lf 1008923970718318636) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856946281) (lf 936833944174329870) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985488019) (lf 107212987940894) (lf 101165136543766) (lf 100615985488019)) (node (lf 1007677) (lf 864776895597117468) (lf 1007677) (lf 1007677)) (node (lf 680011) (lf 12080627764) (lf 680011) (lf 680011)) (node (lf 2072701) (lf 16846028880) (lf 2072701) (lf 2072701))) (node (node (lf 34636696838159) (lf 954868679756505152) (lf 118760544075846) (lf 34636696838159)) (node (lf 680003) (lf 100066161770526) (lf 680003) (lf 680003)) (node (lf 123709958062288) (lf 963882478899740748) (lf 123709958062288) (lf 123709958062288)) (node (lf 3490079) (lf 1130533262801600592) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408175) (lf 76974940848136) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 1080976073842098252) (lf 6789149506826970382372) (lf 1466531)) (node (lf 98531217821735768159698950) (lf 116558836432926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925315) (lf 1135030259721961550) (lf 1925315) (lf 1925315))) (node (node (lf 10268778631) (lf 3473755) (lf 9076437672385918910476) (lf 10268778631)) (node (lf 16040583343) (lf 702645109988229144) (lf 8560262136579375169606) (lf 16040583343)) (node (lf 43435743043599) (lf 16107044904) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943787) (lf 1130534357481406472) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801187861) (lf 878307490923020316) (lf 9002749776382260445198) (lf 46732801187861)) (node (lf 93696104730988573316399126) (lf 1080947480969461784) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65427317907527) (lf 7527136368864564609070) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986913395) (lf 1130517865612050452) (lf 7986913395) (lf 7986913395))) (node (node (lf 48932092846101) (lf 107214463729708) (lf 8560117995003019984918) (lf 48932092846101)) (node (lf 2056363) (lf 117658213859356) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 963870384271835190) (lf 8389402717) (lf 8389402717)) (node (lf 7584096321) (lf 1098968476816801819) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1089541) (lf 3440955) (lf 6789077433839769534472) (lf 1089541)) (node (lf 100617059360903) (lf 1597518) (lf 7969876235535350530084) (lf 100617059360903)) (node (lf 14027366537) (lf 116553870049320) (lf 14027366537) (lf 14027366537)) (node (lf 15906709733) (lf 8855446079352376918102) (lf 15906709733) (lf 15906709733))) (node (node (lf 3020005381) (lf 3260777) (lf 127552744914956) (lf 3020005381)) (node (lf 16308953267) (lf 783709901133512728) (lf 16308953267) (lf 16308953267)) (node (lf 7584096337) (lf 1008906378532012076) (lf 7584096337) (lf 7584096337)) (node (lf 132507057823949) (lf 1130504670935449612) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516339626117) (lf 1134992876326379548) (lf 9076870019049658892302) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 1134990677437808664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 116559910174766) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664576181) (lf 1130511268676403222) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 119309428007049) (lf 10939777068) (lf 135250937036836) (lf 119309428007049)) (node (lf 16980091061) (lf 86869874638878) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 1008911876090347584) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 1130517868027969592) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 7231862342004387381256) (lf 13221601413)) (node (lf 57727112224777) (lf 1135024762163740739) (lf 7969822193439333613606) (lf 57727112224777)) (node (lf 13758980235) (lf 12080021544) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 137998641618964) (lf 7449927751) (lf 7449927751))) (node (node (lf 5301854223) (lf 3219847) (lf 9076626823570268815372) (lf 5301854223)) (node (lf 134702591025331) (lf 963853888912719896) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135158341) (lf 117653516173356) (lf 64327135158341) (lf 64327135158341)) (node (lf 110621361578709332567834702) (lf 698139315632504846) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 47832447049751) (lf 107212987547678) (lf 8560027921910960783380) (lf 47832447049751)) (node (lf 106115288719513) (lf 963856087935975452) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272277) (lf 963869282075787316) (lf 15101272277) (lf 15101272277)) (node (lf 135805928259798) (lf 11141341222) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10478164980977407000588) (lf 1008905279020490804) (lf 129754720993336) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 8264925058224903012382) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 1008918473160114252) (lf 1843297) (lf 1843297)) (node (lf 3473689) (lf 1130537660042870852) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 8707691939896383438856) (lf 9597689991)) (node (lf 11068532865973856059404) (lf 131952335110256) (lf 7969885253729721565240) (lf 11068532865973856059404)) (node (lf 130305886871749) (lf 112158642372648) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908841) (lf 747682759421771784) (lf 1908841) (lf 1908841))) (node (node (lf 149534520999944) (lf 918823944382414872) (lf 9076473702282449567758) (lf 149534520999944)) (node (lf 9002857884217955877012) (lf 9297969744653746339864) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 1080987063388209196) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856913489) (lf 1130531059349127182) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782210711) (lf 98966985670696) (lf 118757322850326) (lf 118209782210711)) (node (lf 417835) (lf 918820091125661724) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 7822338321638029361206) (lf 1810635) (lf 1810635)) (node (lf 1139548161054703836) (lf 16846225512) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10551960982613777399822) (lf 12886237248) (lf 135253218738246) (lf 10551960982613777399822)) (node (lf 1728707) (lf 864777995108745246) (lf 1728707) (lf 1728707)) (node (lf 827459) (lf 1008918475173527628) (lf 827459) (lf 827459)) (node (lf 3309861) (lf 1130533263338471512) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3522863) (lf 8559919828922833928200) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 1135019269370642508) (lf 8560036937906308562980) (lf 88255274414891845003001860)) (node (lf 14027382981) (lf 123155906297886) (lf 14027382981) (lf 14027382981)) (node (lf 8929278100447367282850) (lf 16912449614) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739467) (lf 3375457) (lf 9076464693983683182604) (lf 1006739467)) (node (lf 16174817455) (lf 9297861658262689251352) (lf 9076843033735778336848) (lf 16174817455)) (node (lf 100949364581849158054887438) (lf 1032232) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 68727060930667) (lf 1130538755527983112) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 83418980840616371656237060) (lf 89620667285532) (lf 7231952417295469838350) (lf 83418980840616371656237060)) (node (lf 105015777091735) (lf 7896161310237346398232) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748119) (lf 8265006131814288850990) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662515) (lf 1130533258775068692) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560988180) (lf 112163272884268) (lf 8560262110191096102934) (lf 10330573028832560988180)) (node (lf 4362575917) (lf 9298239962830412316700) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 131953610063926) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 1130512369261789222) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 91268592222216) (lf 4630585349)) (node (lf 1035927981531652258) (lf 13087260750) (lf 8560181053094384680996) (lf 1035927981531652258)) (node (lf 15638143185) (lf 138546786959400) (lf 15638143185) (lf 15638143185)) (node (lf 16443613413) (lf 138552827412566) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 3342701) (lf 135249326424076) (lf 42334217805837)) (node (lf 64324987412517) (lf 963853888912687128) (lf 64324987412517) (lf 64324987412517)) (node (lf 132506252353741) (lf 963875879145439276) (lf 132506252353741) (lf 132506252353741)) (node (lf 1135039063399416036) (lf 936833944040112140) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7822122132367603810436) (lf 107212853723164) (lf 90169885884436) (lf 7822122132367603810436)) (node (lf 31339772813353) (lf 7895918118056491204636) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106603545) (lf 123156980039726) (lf 48934106603545) (lf 48934106603545)) (node (lf 1135041812513980628) (lf 1130531059885998102) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 972878684850667656) (lf 107214061289518) (lf 114360350015526) (lf 972878684850667656)) (node (lf 4362592311) (lf 918821190502809630) (lf 4362592311) (lf 4362592311)) (node (lf 6510338127) (lf 116561118134336) (lf 6510338127) (lf 6510338127)) (node (lf 3440913) (lf 1130533261190987832) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7231862348606289805445) (lf 3440973) (lf 9002749773083725561864) (lf 7231862348606289805445)) (node (lf 1400875) (lf 15033172003) (lf 9002839861568947552294) (lf 1400875)) (node (lf 42336231399437) (lf 1008906378532012072) (lf 42336231399437) (lf 42336231399437)) (node (lf 6912794663) (lf 698134917183275016) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911371) (lf 3539325) (lf 8560226075896518934540) (lf 96217938911371)) (node (lf 103916265447589) (lf 83571339788312) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 138546787237932) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192058031) (lf 16845488142) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615582834835) (lf 1080950779504255006) (lf 7305739396888977145876) (lf 100615582834835)) (node (lf 864792845495992472) (lf 7527055294175667142684) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1008925627905638552) (lf 8265096207105371308084) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 135805122822326) (lf 13153894427) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 103914386137229) (lf 954863182198366262) (lf 108864805060676) (lf 103914386137229)) (node (lf 1581121) (lf 783713205037154334) (lf 1581121) (lf 1581121)) (node (lf 6510288977) (lf 112158642389068) (lf 6510288977) (lf 6510288977)) (node (lf 3440925) (lf 1130522267014070342) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134610055) (lf 3408215) (lf 7969885227341442498568) (lf 10134610055)) (node (lf 61027123585063) (lf 16913031292) (lf 8560226100085774745656) (lf 61027123585063)) (node (lf 114912724033677) (lf 8456355880) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282160193960349040680) (lf 882790748243132424) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1543675923) (lf 1134990677303123992) (lf 107761669537806) (lf 1543675923)) (node (lf 34638441930791) (lf 9297978751853001097240) (lf 34638441930791) (lf 34638441930791)) (node (lf 9002984002601856041108) (lf 16107044908) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584194641) (lf 1098963530759962638) (lf 7584194641) (lf 7584194641))) (node (node (lf 7896026202252887867526) (lf 112163272884264) (lf 135249997512726) (lf 7896026202252887867526)) (node (lf 1548467) (lf 8855355975473992138780) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 9298077847537477845046) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 16846274670) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 855771350710796430) (lf 1135014321366990912) (lf 130855843250256) (lf 855771350710796430)) (node (lf 11953940561512599404548) (lf 918821190637289502) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 942147) (lf 138552156323916) (lf 942147) (lf 942147)) (node (lf 3260711) (lf 1130533264412213352) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335431) (lf 3473717) (lf 6124958618387998687240) (lf 1335431)) (node (lf 1026919682161262724) (lf 116561319460942) (lf 7305739405685070168100) (lf 1026919682161262724)) (node (lf 14564335815) (lf 9298239963929923944478) (lf 14564335815) (lf 14564335815)) (node (lf 7047258181) (lf 123159530176596) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3514795) (lf 8707538819708075819020) (lf 11476770955)) (node (lf 1966272) (lf 7526983234382605828120) (lf 9076870068527682142312) (lf 1966272)) (node (lf 62127843434573) (lf 95662746484780) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930605) (lf 698139315498287116) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339626131) (lf 963856087935901724) (lf 8781478919489890746382) (lf 99516339626131)) (node (lf 135801968418983) (lf 8855446045267516456984) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 112161863598126) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329415253) (lf 1130537656821645332) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 101715094462613) (lf 123156241842220) (lf 107763145932836) (lf 101715094462613)) (node (lf 8389107765) (lf 86864371712030) (lf 8389107765) (lf 8389107765)) (node (lf 15101305045) (lf 918839882334961728) (lf 15101305045) (lf 15101305045)) (node (lf 3326211) (lf 1130531060959739942) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 118756383326216) (lf 4630683653)) (node (lf 31338833174565) (lf 14228414548) (lf 8781695104366632828964) (lf 31338833174565)) (node (lf 1044953874766020804) (lf 11677319208) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16443547813) (lf 1080987064327864416) (lf 16443547813) (lf 16443547813))) (node (node (lf 918820095354028164) (lf 3195253) (lf 7305658327697637818380) (lf 918820095354028164)) (node (lf 64324987297813) (lf 83571339755544) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704933395) (lf 105561572507692) (lf 5704933395) (lf 5704933395)) (node (lf 1135039063399366860) (lf 1044920335097200652) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 7822230220957885309060) (lf 810737553727979550) (lf 114359142055956) (lf 7822230220957885309060)) (node (lf 31339772715033) (lf 783712100156768284) (lf 31339772715033) (lf 31339772715033)) (node (lf 1549287205854937112) (lf 138550143057966) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 9298262528114529304756) (lf 1130537656955863062) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 253979) (lf 95668451393582) (lf 130853024677926) (lf 253979)) (node (lf 4228309039) (lf 1080950779504066590) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 8855446067257749012544) (lf 8523604055) (lf 8523604055)) (node (lf 3522835) (lf 1130538758749208632) (lf 3522835) (lf 3522835)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 7969741112153366380552) (lf 2617319431)) (node (lf 1053937981793255562) (lf 1135030259721961539) (lf 8560262118987189125158) (lf 1053937981793255562)) (node (lf 59928551661581) (lf 12885426216) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 698139315229851656) (lf 15638257831) (lf 15638257831))) (node (node (lf 95667109314694) (lf 3506559) (lf 8707908114877520871436) (lf 95667109314694)) (node (lf 134702591025301) (lf 783709903281045528) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726246480931749908) (lf 1080980466318344236) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 131957436268718) (lf 1130504671069667342) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 118208171548823) (lf 1134993975838007326) (lf 8781541973183208931348) (lf 118208171548823)) (node (lf 516157) (lf 8264952078723155656732) (lf 516157) (lf 516157)) (node (lf 761883) (lf 123157382692916) (lf 761883) (lf 761883)) (node (lf 1040507) (lf 13288128539) (lf 1040507) (lf 1040507))) (node (node (lf 990895282651873428) (lf 918839882200670272) (lf 129755526299716) (lf 990895282651873428)) (node (lf 106115624304824) (lf 7527091324072197799966) (lf 106115624304824) (lf 106115624304824)) (node (lf 1013431976714764496) (lf 116561923440716) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359007) (lf 1130538759688732742) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3178841) (lf 8560262102494514708488) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 138546921832515) (lf 9076770962947600744504) (lf 11142328850567594819598)) (node (lf 8117504253868195217548) (lf 1135023662652096552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175145191) (lf 936833943771676680) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161191059) (lf 89620667007004) (lf 127552879132686) (lf 14161191059)) (node (lf 30239992635415) (lf 105563317338136) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587207) (lf 138546921832492) (lf 48934106587207) (lf 48934106587207)) (node (lf 16175194349) (lf 1130485979774369812) (lf 16175194349) (lf 16175194349))) (node (node (lf 13745439023113) (lf 131954482479144) (lf 7969732112650693017622) (lf 13745439023113)) (node (lf 1564851) (lf 963856087936253980) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 1135007169977630774) (lf 2056403) (lf 2056403)) (node (lf 8523849825) (lf 16510050422) (lf 8523849825) (lf 8523849825))) (node (node (lf 8191210140077751713934) (lf 112155421147171) (lf 134154915053656) (lf 8191210140077751713934)) (node (lf 15369609413) (lf 9298077834343338311710) (lf 15369609413) (lf 15369609413)) (node (lf 1990885) (lf 14227767374) (lf 1990885) (lf 1990885)) (node (lf 3424553) (lf 1130538761970434152) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 286725) (lf 3457325) (lf 1108016360619688046) (lf 286725)) (node (lf 1351843) (lf 954875284275494988) (lf 135255768875116) (lf 1351843)) (node (lf 12027664488512300269574) (lf 1134993975838097438) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892547) (lf 14362001486) (lf 1892547) (lf 1892547))) (node (node (lf 2751537159) (lf 3359067) (lf 6124958620587021942796) (lf 2751537159)) (node (lf 11745419407) (lf 6420169582758764707864) (lf 8707755023276515573828) (lf 11745419407)) (node (lf 61028331806791) (lf 15033172008) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040960235) (lf 1130531058946473992) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004497941) (lf 819744752848519196) (lf 6125057700878335901710) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 112160387203096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 7822239238048180518958) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175145169) (lf 882790749048438804) (lf 16175145169) (lf 16175145169))) (node (node (lf 48932092846103) (lf 10939777064) (lf 7305739397988488773654) (lf 48932092846103)) (node (lf 1466523) (lf 8855392004271011168284) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 8265105215404137693238) (lf 1810525) (lf 1810525)) (node (lf 8389533793) (lf 882795697320525860) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1335443) (lf 3277113) (lf 81372987424776) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 131954482479182) (lf 9002839860469435924516) (lf 88859811084653856798556166)) (node (lf 15637995657) (lf 95660598984744) (lf 15637995657) (lf 15637995657)) (node (lf 7852564549) (lf 138552693194836) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 108861046964236) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 86871619387416) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 1008905279020367916) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873101) (lf 16845471756) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 99516071190661) (lf 10940022812) (lf 8781623034677966864398) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 1080947481909264408) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 1135002771931119662) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724904574675183108148) (lf 1130494776001740822) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101715094446217) (lf 548908) (lf 129753378816036) (lf 101715094446217)) (node (lf 12953559197) (lf 1080950779504033822) (lf 12953559197) (lf 12953559197)) (node (lf 16980353237) (lf 918839885556187200) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 1130538757541249062) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 135249057988616) (lf 13221568645)) (node (lf 57727112241161) (lf 116556688949315) (lf 7231952430489609371686) (lf 57727112241161)) (node (lf 1044953874766004360) (lf 954862082686615592) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 7047274567) (lf 16107159664) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3277175) (lf 7305739392490930634764) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 918817891967926296) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8929188018558074372242) (lf 13690830892) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826438324271) (lf 1130537656284774412) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 47830836387863) (lf 918821190502998046) (lf 6789140490831622602772) (lf 47830836387863)) (node (lf 11511025036863824265240) (lf 1008892084880736284) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272279) (lf 105565196386356) (lf 15101272279) (lf 15101272279)) (node (lf 65428660084791) (lf 11006861348) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1269899) (lf 918841538447507508) (lf 114361557975096) (lf 1269899)) (node (lf 8523341855) (lf 7084333437505344225310) (lf 8523341855) (lf 8523341855)) (node (lf 15101321431) (lf 138551351017536) (lf 15101321431) (lf 15101321431)) (node (lf 3326231) (lf 1130533261996294212) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2617434119) (lf 3211601) (lf 7674674271766769500168) (lf 2617434119)) (node (lf 11068316684945203691532) (lf 16107044931) (lf 7305793459875714990136) (lf 11068316684945203691532)) (node (lf 100344827939107644646129676) (lf 1080976068271767592) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577781927) (lf 16845438984) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435940877) (lf 810737553325326360) (lf 82472901722126) (lf 5435940877)) (node (lf 9002857885867424759972) (lf 783709906502271000) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307415701) (lf 1080981565829988396) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584211053) (lf 972862741193359374) (lf 7584211053) (lf 7584211053))) (node (node (lf 118208171532435) (lf 2953117731) (lf 107762206408726) (lf 118208171532435)) (node (lf 516147) (lf 7896071240443822080028) (lf 516147) (lf 516147)) (node (lf 104576584825608356753915930) (lf 7896071254737473241142) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389566573) (lf 14496235547) (lf 8389566573) (lf 8389566573))) (node (node (lf 10551816850382935736334) (lf 1008911876090257472) (lf 127556637229126) (lf 10551816850382935736334)) (node (lf 1614019) (lf 9297978755151535980574) (lf 1614019) (lf 1614019)) (node (lf 123709823844560) (lf 8855446073854818779212) (lf 123709823844560) (lf 123709823844560)) (node (lf 3522847) (lf 1130537660848177232) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3440943) (lf 6051162634893771505672) (lf 1106053)) (node (lf 1351717) (lf 13690830915) (lf 7231871364596804927524) (lf 1351717)) (node (lf 15503909063) (lf 8855401012569777553438) (lf 15503909063) (lf 15503909063)) (node (lf 1925283) (lf 123153758814286) (lf 1925283) (lf 1925283))) (node (node (lf 10268778629) (lf 3490139) (lf 5534689831825006821388) (lf 10268778629)) (node (lf 16040452239) (lf 8264843990133075312664) (lf 9076843028238220197958) (lf 16040452239)) (node (lf 61028197523471) (lf 1135039055815114792) (lf 61028197523471) (lf 61028197523471)) (node (lf 15772246187) (lf 1098963530357309448) (lf 15772246187) (lf 15772246187))) (node (node (lf 83418980732527781374738436) (lf 918823944650850332) (lf 6789149494732342476814) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 10201186328) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 864786791201767470) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852679219) (lf 1130522263658627092) (lf 7852679219) (lf 7852679219))) (node (node (lf 48932092846089) (lf 100066497314860) (lf 9076626829067826954262) (lf 48932092846089)) (node (lf 2056347) (lf 123155772080156) (lf 2056347) (lf 2056347)) (node (lf 6510321693) (lf 123157516910646) (lf 6510321693) (lf 6510321693)) (node (lf 3162371) (lf 828753601303609382) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3506491) (lf 7674521149379438624776) (lf 872488965)) (node (lf 127005875364007) (lf 138546787237955) (lf 8560172045895129923620) (lf 127005875364007)) (node (lf 15638143173) (lf 123151745122344) (lf 15638143173) (lf 15638143173)) (node (lf 16443580645) (lf 123159664394326) (lf 16443580645) (lf 16443580645))) (node (node (lf 3020136461) (lf 3309929) (lf 129751768203276) (lf 3020136461)) (node (lf 8929043885775664726162) (lf 810731499300388888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473473078771788) (lf 12214255660) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 139104396091597) (lf 882790748511567884) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117108525670533) (lf 1135014318951071772) (lf 82473304375316) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 711654505984540700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 8855401021365870575662) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664461525) (lf 972862741730230294) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 828746454143238280) (lf 810743601377476654) (lf 101166210285606) (lf 828746454143238280)) (node (lf 16980091037) (lf 783713199668428830) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 12885540928) (lf 16980353181) (lf 16980353181)) (node (lf 3326217) (lf 1130522266074546232) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 7969732104954111623176) (lf 11074183301)) (node (lf 57728185999369) (lf 117656200593443) (lf 8560118003799113007142) (lf 57728185999369)) (node (lf 1053954476615417994) (lf 918834384642424872) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927719) (lf 138001057775643) (lf 7449927719) (lf 7449927719))) (node (node (lf 5301985295) (lf 3416479) (lf 8707745985290935238668) (lf 5301985295)) (node (lf 99517816152213) (lf 1008889885857513496) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327403610181) (lf 123151745400876) (lf 64327403610181) (lf 64327403610181)) (node (lf 110621361578709332567834670) (lf 1130485979371716622) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 84023517546404981246148614) (lf 954849988058832926) (lf 8707601874500905631764) (lf 84023517546404981246148614)) (node (lf 106115288703129) (lf 1008892084880769052) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622493337) (lf 1008905279020580916) (lf 123709622493337) (lf 123709622493337)) (node (lf 135805928259766) (lf 16845684774) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10478164998020038606868) (lf 1080962874132160564) (lf 130854232637496) (lf 10478164998020038606868)) (node (lf 12819292335) (lf 8855220868584682405918) (lf 12819292335) (lf 12819292335)) (node (lf 6510338137) (lf 1080976068271784012) (lf 6510338137) (lf 6510338137)) (node (lf 3522841) (lf 1107993270875504708) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 9002839845076273135624) (lf 10134560903)) (node (lf 11068532865973856010252) (lf 131954482593904) (lf 8560181064089500958776) (lf 11068532865973856010252)) (node (lf 130305886871693) (lf 117653516173352) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129454243881) (lf 1130494775062216712) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 149538950201356) (lf 107212584894488) (lf 90169483231246) (lf 149538950201356)) (node (lf 9002857885867424645268) (lf 810731504266543128) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406084) (lf 15033172012) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584211025) (lf 1130533258372415502) (lf 7584211025) (lf 7584211025))) (node (node (lf 6715326495144419672198) (lf 100066497314856) (lf 127553416003606) (lf 6715326495144419672198)) (node (lf 1007659) (lf 7822338307344378200092) (lf 1007659) (lf 1007659)) (node (lf 2056413) (lf 7896125297933001785398) (lf 2056413) (lf 2056413)) (node (lf 1139548161054703804) (lf 15838961772) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 86441664369572064459407374) (lf 12885450816) (lf 118761215164496) (lf 86441664369572064459407374)) (node (lf 55531042086981) (lf 7896071241543333707806) (lf 55531042086981) (lf 55531042086981)) (node (lf 942183) (lf 131955086458956) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 1130534362850115672) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 9076428662987640897544) (lf 1597573)) (node (lf 98967120789636) (lf 112161125810252) (lf 8707610890496253411364) (lf 98967120789636)) (node (lf 14564253893) (lf 9298167906335885885470) (lf 14564253893) (lf 14564253893)) (node (lf 1876069) (lf 1032270) (lf 1876069) (lf 1876069))) (node (node (lf 2885804043) (lf 3408225) (lf 82472767504396) (lf 2885804043)) (node (lf 1573038) (lf 702645113209454616) (lf 8781713142954398154832) (lf 1573038)) (node (lf 100949364644900102929465358) (lf 138546921832488) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792478797) (lf 698136016963354636) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 86321931657363) (lf 107212853329948) (lf 7305739393590442262542) (lf 86321931657363)) (node (lf 101717107859607) (lf 8265096191712208519192) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 105564793733166) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880275) (lf 1071941933398343700) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330573028832560988168) (lf 10939383852) (lf 9076843001849941131286) (lf 10330573028832560988168)) (node (lf 4362575901) (lf 1080949680932519964) (lf 4362575901) (lf 4362575901)) (node (lf 8389369933) (lf 9298239977124063477814) (lf 8389369933) (lf 8389369933)) (node (lf 3285391) (lf 1130517866820010022) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 101164197019656) (lf 2483134469)) (node (lf 1035923583015338118) (lf 963886874261880867) (lf 8560262117887677497380) (lf 1035923583015338118)) (node (lf 14564335753) (lf 918829986595848232) (lf 14564335753) (lf 14564335753)) (node (lf 15906676933) (lf 14362329174) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093899) (lf 3162479) (lf 6789140486433576091660) (lf 112710479093899)) (node (lf 33538930286629) (lf 1008889885857480728) (lf 33538930286629) (lf 33538930286629)) (node (lf 16175079633) (lf 1008911876090232876) (lf 16175079633) (lf 16175079633)) (node (lf 1080994218402152652) (lf 1130517865075179532) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7822230220957885309074) (lf 89620801191966) (lf 101165002326036) (lf 7822230220957885309074)) (node (lf 31339772813337) (lf 8264852999531353325596) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348761) (lf 9298167915131978907694) (lf 53332287348761) (lf 53332287348761)) (node (lf 1135041812513980596) (lf 1130533258909286422) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 972878684850651272) (lf 1080959579020197934) (lf 118758396592166) (lf 972878684850651272)) (node (lf 4362592303) (lf 86866653446174) (lf 4362592303) (lf 4362592303)) (node (lf 8523620447) (lf 954868682575216704) (lf 8523620447) (lf 8523620447)) (node (lf 3457297) (lf 1071957876786708536) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3457357) (lf 6789149491433807593480) (lf 1105927)) (node (lf 3154485291) (lf 15033720928) (lf 7305793449980110340134) (lf 3154485291)) (node (lf 59928820162629) (lf 1080963973643681832) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040927463) (lf 1130480481410842632) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 3383707) (lf 8707800028486463782924) (lf 96217938911367)) (node (lf 103916265447573) (lf 6641611576436974796824) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632900) (lf 8456355884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131957436268774) (lf 738675560569667598) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 118207768879251) (lf 10940039198) (lf 7674674278363839266836) (lf 118207768879251)) (node (lf 101717040857240) (lf 8264925057125391384604) (lf 101717040857240) (lf 101717040857240)) (node (lf 778333) (lf 116560312827956) (lf 778333) (lf 778333)) (node (lf 1112522164304265398) (lf 13154607172) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 121506572181645) (lf 12214362166) (lf 114362363281476) (lf 121506572181645)) (node (lf 1441187619047702584) (lf 6715425577628246376478) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 7896161338824648720460) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473693) (lf 1130531063107223622) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 8560181037701221892104) (lf 11208351879)) (node (lf 61026049777679) (lf 1335422) (lf 8781587028970692018232) (lf 61026049777679)) (node (lf 130306155323533) (lf 1008922871206674472) (lf 130306155323533) (lf 130306155323533)) (node (lf 1621353597059760168) (lf 1130511267736879112) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 82814444134824463330082835) (lf 734173611149213724) (lf 108861181181966) (lf 82814444134824463330082835)) (node (lf 31339772698647) (lf 819738703521300504) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 131949851967532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584161873) (lf 1130537656418992142) (lf 7584161873) (lf 7584161873))) (node (node (lf 7896026205551489900678) (lf 5234819107) (lf 6125057705276382412822) (lf 7896026205551489900678)) (node (lf 1548459) (lf 112160655638556) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 963870381587415094) (lf 2056415) (lf 2056415)) (node (lf 8523800687) (lf 16375832692) (lf 8523800687) (lf 8523800687))) (node (node (lf 999886538786652302) (lf 105564056043584) (lf 135253889826896) (lf 999886538786652302)) (node (lf 11953940565910645915652) (lf 7896125284738862252062) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 106994141370981130044981282) (lf 13691240524) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309863) (lf 1130534363923857512) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 6789041405042750504968) (lf 1597575)) (node (lf 1026919682161262724) (lf 117660831105102) (lf 7969822192339821985828) (lf 1026919682161262724)) (node (lf 15638077639) (lf 1080950780444147742) (lf 15638077639) (lf 15638077639)) (node (lf 7047258149) (lf 1008922873220038740) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3539297) (lf 90169349013516) (lf 13624254603)) (node (lf 1466419) (lf 711652309242986520) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 963865983540641836) (lf 5436465229) (lf 5436465229)) (node (lf 62129722466349) (lf 666609718919331852) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525670547) (lf 1008895937198424092) (lf 9076626824669780443150) (lf 117108525670547)) (node (lf 135801968418967) (lf 123155503644696) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 963865983540903982) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329169461) (lf 1107970730417373204) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119307280507029) (lf 123151745310764) (lf 108862657576996) (lf 119307280507029)) (node (lf 4094009373) (lf 783713199668396062) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 7896125303430559924288) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 1130533259983028262) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 127552476479496) (lf 4630814725)) (node (lf 22542605918217) (lf 14227767363) (lf 9076843009546522525732) (lf 22542605918217)) (node (lf 972891882010476680) (lf 1135002771930857512) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15369543845) (lf 138553498501216) (lf 15369543845) (lf 15369543845))) (node (node (lf 112159649513604) (lf 3277173) (lf 7674593209172499939340) (lf 112159649513604)) (node (lf 93089501971846011145191444) (lf 783709901133545496) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 112155421147180) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 1130531059214909452) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 810734798842003486) (lf 118757188632596) (lf 1237015)) (node (lf 35737953542185) (lf 810733698323644444) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549291054346977304) (lf 11677974574) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1135041811574325428) (lf 1107970730551590934) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 221203) (lf 819754099167117364) (lf 134151559610406) (lf 221203)) (node (lf 4228309023) (lf 10603560990) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 123158187999296) (lf 6376054815) (lf 6376054815)) (node (lf 3178773) (lf 1130512371275055172) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764803079) (lf 3408207) (lf 8560036922513145774088) (lf 4764803079)) (node (lf 24741897609229) (lf 1135030264486920288) (lf 8707908129171172032550) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 1135012667535654952) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577847527) (lf 1130484879457419272) (lf 16577847527) (lf 16577847527))) (node (node (lf 95668115988618) (lf 3539327) (lf 9076842996352382992396) (lf 95668115988618)) (node (lf 103915996881045) (lf 7895990173451506008088) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771155) (lf 14227767340) (lf 134704738771155) (lf 134704738771155)) (node (lf 131957436235950) (lf 882790748645785614) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 100615582834823) (lf 1135014319085289502) (lf 8560226080294565445652) (lf 100615582834823)) (node (lf 499763) (lf 98966515908636) (lf 499763) (lf 499763)) (node (lf 778323) (lf 1008905281033994292) (lf 778323) (lf 778323)) (node (lf 2072827) (lf 13288824902) (lf 2072827) (lf 2072827))) (node (node (lf 990895282651873420) (lf 918841539252813888) (lf 134153572876356) (lf 990895282651873420)) (node (lf 565315) (lf 819741998834958366) (lf 565315) (lf 565315)) (node (lf 1013431976714764496) (lf 9298113888429124780108) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408159) (lf 1130522267685158992) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3211609) (lf 8707908112678497615880) (lf 13356032135)) (node (lf 11745452199) (lf 138551552360572) (lf 8707908139066776682552) (lf 11745452199)) (node (lf 8707800064226900869260) (lf 1008923970718318632) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175145189) (lf 1130517864806744072) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013723795) (lf 107212853051420) (lf 129751902421006) (lf 12013723795)) (node (lf 34638307581975) (lf 864774699795087384) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587159) (lf 7896017207143898185774) (lf 48934106587159) (lf 48934106587159)) (node (lf 16175194345) (lf 10403086356) (lf 16175194345) (lf 16175194345))) (node (node (lf 31337759301653) (lf 1335336) (lf 8560027923010472411158) (lf 31337759301653)) (node (lf 1564843) (lf 1008892084881047580) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 100064014483510) (lf 1728667) (lf 1728667)) (node (lf 8523849793) (lf 16509788278) (lf 8523849793) (lf 8523849793))) (node (node (lf 303139) (lf 112155421147203) (lf 135254426697816) (lf 303139)) (node (lf 13758931077) (lf 963857187447881758) (lf 13758931077) (lf 13758931077)) (node (lf 1876163) (lf 1135023662652096590) (lf 1876163) (lf 1876163)) (node (lf 3457321) (lf 1130534364192292972) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 286727) (lf 3506477) (lf 1130538762373087342) (lf 286727)) (node (lf 1368227) (lf 1008918473160097859) (lf 135255903092846) (lf 1368227)) (node (lf 12027736546106338197510) (lf 86869874950174) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892515) (lf 117656200593486) (lf 1892515) (lf 1892515))) (node (node (lf 2751668233) (lf 3391835) (lf 6789041407241773760524) (lf 2751668233)) (node (lf 16040452263) (lf 6641530511643681980440) (lf 9076689904751377694788) (lf 16040452263)) (node (lf 44535523106831) (lf 1135030259721961512) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726091) (lf 1130533257969762312) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190542357) (lf 864780749122306076) (lf 6789140487533087719438) (lf 46731190542357)) (node (lf 93696104703966975552176150) (lf 963853888912998424) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426781003847) (lf 8264961095818015064110) (lf 65426781003847) (lf 65426781003847)) (node (lf 1085498367919587536) (lf 1130511268542185492) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 31337759285257) (lf 95668450738220) (lf 7674674279463350894614) (lf 31337759285257)) (node (lf 2056371) (lf 116558702215196) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 8855401025763917086774) (lf 6510321749) (lf 6510321749)) (node (lf 8389533761) (lf 1044925283906158628) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 1597587) (lf 3359035) (lf 7674512142180183867400) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 1335374) (lf 9076626836764408348708) (lf 88859811120682653817520134)) (node (lf 14564335813) (lf 112155286667304) (lf 14564335813) (lf 14564335813)) (node (lf 7852564517) (lf 14228111444) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3211625) (lf 114358605185036) (lf 1155085)) (node (lf 16308936883) (lf 9297870665461944008728) (lf 16308936883) (lf 16308936883)) (node (lf 6510223437) (lf 12080021548) (lf 6510223437) (lf 6510223437)) (node (lf 139104127639757) (lf 1130494775330652172) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117108257235077) (lf 10469531676) (lf 8781695092272004923406) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 138548666662936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 95665967972398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724936101521842143284) (lf 1130504671606538262) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 119307280490633) (lf 1597484) (lf 130852890460196) (lf 119307280490633)) (node (lf 16980123837) (lf 10603528222) (lf 16980123837) (lf 16980123837)) (node (lf 14832803997) (lf 954868679756595264) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 1130511270958104632) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 6125057697579801018376) (lf 10000375941)) (node (lf 31338833158153) (lf 14362001475) (lf 7305739406784581795878) (lf 31338833158153)) (node (lf 5302231115) (lf 963869282075574312) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 1135039055949430896) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154239499) (lf 3449251) (lf 7674674273965792755724) (lf 3154239499)) (node (lf 101716973740197) (lf 83568118562840) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 1135019264605519916) (lf 1744981) (lf 1744981)) (node (lf 69826438291503) (lf 1107970729880502284) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 47832447000599) (lf 89620801503262) (lf 7231862348601457147924) (lf 47832447000599)) (node (lf 106115288719541) (lf 10469310492) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509721) (lf 8265060178308352278580) (lf 123709622509721) (lf 123709622509721)) (node (lf 69826975031351) (lf 16845668388) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286173) (lf 98961281540148) (lf 118759604551736) (lf 1286173)) (node (lf 12953575607) (lf 783713201815928862) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 12885934144) (lf 15101321375) (lf 15101321375)) (node (lf 3375385) (lf 1071964473856475204) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764917767) (lf 3244369) (lf 7969822176946659196936) (lf 4764917767)) (node (lf 11068532865973856059428) (lf 16107724912) (lf 7674728341350577111096) (lf 11068532865973856059428)) (node (lf 100344827939109294114897932) (lf 13690830888) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15503777959) (lf 738665108095590408) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435940873) (lf 819744752580083736) (lf 6789077437138304417806) (lf 5435940873)) (node (lf 9002857885867424759956) (lf 8264952076524132401176) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771093) (lf 14362001452) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946257) (lf 1130522263255973902) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615985488007) (lf 10939105320) (lf 108861718052886) (lf 100615985488007)) (node (lf 516139) (lf 8265006121918684200988) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 8265006136212335362102) (lf 1827037) (lf 1827037)) (node (lf 8389566525) (lf 14496784472) (lf 8389566525) (lf 8389566525))) (node (node (lf 10551960965571011592206) (lf 1080969474624847936) (lf 130855172161606) (lf 10551960965571011592206)) (node (lf 1630403) (lf 819742002056183838) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 123158993305676) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 1130538760359821392) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 6124949611188743929864) (lf 1138821)) (node (lf 29140078370853) (lf 13691805772) (lf 7305658340891777351716) (lf 29140078370853)) (node (lf 14430036103) (lf 117658348077086) (lf 14430036103) (lf 14430036103)) (node (lf 1990851) (lf 16107044942) (lf 1990851) (lf 1990851))) (node (node (lf 83572078723204) (lf 3539291) (lf 81373255860236) (lf 83572078723204)) (node (lf 131403384938639) (lf 8855139800492854706200) (lf 8707908152260916215888) (lf 131403384938639)) (node (lf 100949364644900102929465414) (lf 131949851967528) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 1130537656016338952) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980840616371656237074) (lf 918820090991370268) (lf 8560036925811680657422) (lf 83418980840616371656237074)) (node (lf 101717107957911) (lf 1134990677303214104) (lf 101717107957911) (lf 101717107957911)) (node (lf 103366625961301253300994070) (lf 7822284274044454305838) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896691) (lf 1044920335634071572) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330428896601853558792) (lf 105564055535660) (lf 8560181045397803286550) (lf 10330428896601853558792)) (node (lf 9224227824150015983770) (lf 1008892086894460956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 9298167919530025418806) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 1130504672680280102) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 8781325793804024987656) (lf 1409359877)) (node (lf 127005875298439) (lf 138551552344142) (lf 8781532974780047196196) (lf 127005875298439)) (node (lf 14564237449) (lf 131948911886376) (lf 14564237449) (lf 14564237449)) (node (lf 15638241477) (lf 131955757547606) (lf 15638241477) (lf 15638241477))) (node (node (lf 5167620109) (lf 3342697) (lf 130851279847436) (lf 5167620109)) (node (lf 1482805) (lf 819738698689347608) (lf 1482805) (lf 1482805)) (node (lf 15101206733) (lf 105558351282220) (lf 15101206733) (lf 15101206733)) (node (lf 139104127590605) (lf 1130511268005314572) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136348821) (lf 89620667678748) (lf 6051207677487115059220) (lf 117110136348821)) (node (lf 1515577) (lf 7526983236581629083676) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 117659421818926) (lf 1777753) (lf 1777753)) (node (lf 139104664461493) (lf 1130522263792844822) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 972861642219094152) (lf 918829992434565166) (lf 107763280150566) (lf 972861642219094152)) (node (lf 1135012671898681500) (lf 819741997224263710) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1826911) (lf 1135012667535769664) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 1044936279022436408) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221666949) (lf 3375437) (lf 8560027915313891016712) (lf 13221666949)) (node (lf 10920724715757726105608) (lf 1080987066810892384) (lf 8707691956389057855526) (lf 10920724715757726105608)) (node (lf 1679437) (lf 100060793061416) (lf 1679437) (lf 1679437)) (node (lf 7986798663) (lf 138003205521435) (lf 7986798663) (lf 7986798663))) (node (node (lf 43433863536651) (lf 3441021) (lf 8560181039900245147660) (lf 43433863536651)) (node (lf 134702322573477) (lf 1080947480969183256) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972254741) (lf 131948912164908) (lf 48933972254741) (lf 48933972254741)) (node (lf 110620845065368920025317422) (lf 10403037198) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84023517546408279848181766) (lf 963857187447529502) (lf 9076536755975767752724) (lf 84023517546408279848181766)) (node (lf 864792845495992472) (lf 10469343260) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14564368537) (lf 12080234548) (lf 14564368537) (lf 14564368537)) (node (lf 135805928128694) (lf 12349300792) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10478164998020038606860) (lf 12080930868) (lf 134152767569976) (lf 10478164998020038606860)) (node (lf 12819292319) (lf 95668115193886) (lf 12819292319) (lf 12819292319)) (node (lf 6510321753) (lf 13690847308) (lf 6510321753) (lf 6510321753)) (node (lf 3375389) (lf 1130538759554515012) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3539285) (lf 9076626821371245559816) (lf 11208302727)) (node (lf 1433647) (lf 16912769148) (lf 8781541992974418231352) (lf 1433647)) (node (lf 121510062301381) (lf 123151745400872) (lf 121510062301381) (lf 121510062301381)) (node (lf 1621357445551800420) (lf 828747552714588168) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 149538950201352) (lf 10201096216) (lf 91268994875406) (lf 149538950201352)) (node (lf 1499191) (lf 8264961083723387158552) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 1135030259721961516) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584194665) (lf 1071934784021946382) (lf 7584194665) (lf 7584194665))) (node (node (lf 7895918115861830975622) (lf 105564055535656) (lf 130851950936086) (lf 7895918115861830975622)) (node (lf 94905178124558540946620442) (lf 7896125283639350624284) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 8265060179407863906358) (lf 1810587) (lf 1810587)) (node (lf 1139548161054572732) (lf 16846258284) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 105014031999119) (lf 13087801408) (lf 127557308317776) (lf 105014031999119)) (node (lf 11953940565911115702338) (lf 8265006123018195828766) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 843843) (lf 9298239989218691383372) (lf 843843) (lf 843843)) (node (lf 3162407) (lf 1130537661385048152) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 78074452492296) (lf 1138823)) (node (lf 125356406513826) (lf 112158642372675) (lf 9002758795676143108132) (lf 125356406513826)) (node (lf 15637995717) (lf 1008893186406088734) (lf 15637995717) (lf 15637995717)) (node (lf 7315726437) (lf 117661971955796) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033287691) (lf 3473761) (lf 6789077436038792790028) (lf 5033287691)) (node (lf 1966254) (lf 711652306961285144) (lf 9076870055333542608976) (lf 1966254)) (node (lf 1712209) (lf 819750793317302316) (lf 1712209) (lf 1712209)) (node (lf 68726792478765) (lf 1130481581190922252) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 99516071190675) (lf 954848888547205148) (lf 7674674275065304383502) (lf 99516071190675)) (node (lf 135802102669479) (lf 116558433779736) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 9298023799943902789678) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880243) (lf 1130534358286712852) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560971784) (lf 116561319460908) (lf 91270471270436) (lf 10330573028832560971784)) (node (lf 4094074925) (lf 138548935098396) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 138550679928886) (lf 6241755165) (lf 6241755165)) (node (lf 3293443) (lf 1130522264866586662) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 108860778528776) (lf 4630618117)) (node (lf 1035927981061849222) (lf 1008922871206674499) (lf 9076770951952484466724) (lf 1035927981061849222)) (node (lf 15638077577) (lf 95662746484776) (lf 15638077577) (lf 15638077577)) (node (lf 15906676901) (lf 131956428636256) (lf 15906676901) (lf 15906676901))) (node (node (lf 112710479093893) (lf 3285391) (lf 8560027917512914272268) (lf 112710479093893)) (node (lf 31339638464533) (lf 10200875032) (lf 31339638464533) (lf 31339638464533)) (node (lf 131956429430988) (lf 12885426220) (lf 131956429430988) (lf 131956429430988)) (node (lf 1135039063399416012) (lf 972862741059141644) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 7822230218758660702340) (lf 89620801224734) (lf 107762072190996) (lf 7822230218758660702340)) (node (lf 35737953558569) (lf 86871887822876) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287332377) (lf 1008901982499110958) (lf 53332287332377) (lf 53332287332377)) (node (lf 1135041812513849524) (lf 1130534358420930582) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1269787) (lf 11678277678) (lf 127554489745446) (lf 1269787)) (node (lf 4362592287) (lf 963857187447603230) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 117660629778496) (lf 6510338079) (lf 6510338079)) (node (lf 3490065) (lf 1130534360702631992) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1006706695) (lf 3490125) (lf 7231871349203642138632) (lf 1006706695)) (node (lf 11745452171) (lf 15033172035) (lf 8560181054193896308774) (lf 11745452171)) (node (lf 44535388872717) (lf 12214255656) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577798375) (lf 698136016694919176) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206178758790) (lf 3441023) (lf 9076734909961325903884) (lf 783713206178758790)) (node (lf 101716973625493) (lf 6715398552731947221016) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762089264516544363790356) (lf 963886874261880876) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1080995317913796782) (lf 1130494775464869902) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 87421443301511) (lf 10603749406) (lf 7305793440084505690132) (lf 87421443301511)) (node (lf 105565532897432) (lf 95667980976156) (lf 105565532897432) (lf 105565532897432)) (node (lf 761931) (lf 117659824472116) (lf 761931) (lf 761931)) (node (lf 2056315) (lf 13154345028) (lf 2056315) (lf 2056315))) (node (node (lf 846763051944411276) (lf 13087719478) (lf 118760409858116) (lf 846763051944411276)) (node (lf 12953575609) (lf 8264952079822667284510) (lf 12953575609) (lf 12953575609)) (node (lf 123710025179345) (lf 8265096220299510841420) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490077) (lf 1130534361642156102) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3473751) (lf 8560226073697495678984) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 1032259) (lf 9076734934150581715000) (lf 11142112669538808283150)) (node (lf 130305886822541) (lf 1080980466318344232) (lf 130305886822541) (lf 130305886822541)) (node (lf 1621357445551800360) (lf 891797947497889800) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 10134659219) (lf 711654507528044572) (lf 114358739402766) (lf 10134659219)) (node (lf 65424767508519) (lf 864774696573861912) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834291348) (lf 16912449580) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192107241) (lf 1130538755930636302) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026205551422750854) (lf 116561319460904) (lf 6789140491931134230550) (lf 7896026205551422750854)) (node (lf 1548443) (lf 9298077833243826683932) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 1008906378532208694) (lf 1826971) (lf 1826971)) (node (lf 115457101795695841518534718) (lf 16846323828) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 999903581552459926) (lf 105561572532288) (lf 127557845188696) (lf 999903581552459926)) (node (lf 97926681115943859833552900) (lf 8265060166213724373022) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 1135019264740130892) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 1130537662458789992) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 8559928836122088685576) (lf 1204363)) (node (lf 1368103) (lf 123151745400899) (lf 8560118002699601379364) (lf 1368103)) (node (lf 14027382921) (lf 138549069316126) (lf 14027382921) (lf 14027382921)) (node (lf 7852630117) (lf 131955623329876) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3162467) (lf 91268860657676) (lf 11476787339)) (node (lf 3691421747) (lf 7895918115857467949080) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192783) (lf 1008901980485435436) (lf 62128917192783) (lf 62128917192783)) (node (lf 68726792233005) (lf 1130484879725854732) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86321931657349) (lf 1080953531236483100) (lf 8560226076996030562318) (lf 86321931657349)) (node (lf 135802505322663) (lf 9298167903037351002136) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 1008901980485697582) (lf 135804653068487) (lf 135804653068487)) (node (lf 13724936101522781798484) (lf 10066550806) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 101715094462601) (lf 131952334995500) (lf 114360215797796) (lf 101715094462601)) (node (lf 8389107757) (lf 918821190502776862) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 8265060184905422045248) (lf 16980386013) (lf 16980386013)) (node (lf 3449251) (lf 1071947981182058534) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 129751499767816) (lf 9463472261)) (node (lf 57727112241189) (lf 14228676692) (lf 9003074047650059616292) (lf 57727112241189)) (node (lf 1044949476048404616) (lf 95665967710248) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1892455) (lf 15033417824) (lf 1892455) (lf 1892455))) (node (node (lf 112160656171146) (lf 3309941) (lf 8707610877302113878028) (lf 112160656171146)) (node (lf 93091568025198314593337380) (lf 810731499300421656) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 963882476215304236) (lf 16309199059) (lf 16309199059)) (node (lf 69826572574799) (lf 1130533258238197772) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 17044108140563) (lf 819744752982736926) (lf 130851816718356) (lf 17044108140563)) (node (lf 35737953542169) (lf 918820090991149084) (lf 35737953542169) (lf 35737953542169)) (node (lf 1549291054346960920) (lf 8264961099116549947444) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 2023543) (lf 1130538756467507222) (lf 2023543) (lf 2023543))) (node (node (lf 1286299) (lf 864790095440904244) (lf 135251071254566) (lf 1286299)) (node (lf 8523341879) (lf 1134993975837818910) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 9298167925027583557696) (lf 8523604047) (lf 8523604047)) (node (lf 3277077) (lf 1130517868833275972) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543626759) (lf 3457359) (lf 8707610875103090622472) (lf 1543626759)) (node (lf 59926403964965) (lf 123153758814275) (lf 8781695105466144456742) (lf 59926403964965)) (node (lf 100344237589254090412032012) (lf 112155421147176) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911047) (lf 698140414741495816) (lf 16040911047) (lf 16040911047))) (node (node (lf 95668115988614) (lf 734172511369134104) (lf 9003074034455920082956) (lf 95668115988614)) (node (lf 134702859460773) (lf 8264925054926368129048) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319253) (lf 1135023662652096556) (lf 134704470319253) (lf 134704470319253)) (node (lf 131407344877742) (lf 1130511268139532302) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118207768879239) (lf 89620801896478) (lf 90170020102166) (lf 118207768879239)) (node (lf 499755) (lf 8264961085922410414108) (lf 499755) (lf 499755)) (node (lf 778315) (lf 131953475846196) (lf 778315) (lf 778315)) (node (lf 2056435) (lf 16845946950) (lf 2056435) (lf 2056435))) (node (node (lf 8117414155484147122316) (lf 105558351306816) (lf 135253084520516) (lf 8117414155484147122316)) (node (lf 581699) (lf 8264961087021922041886) (lf 581699) (lf 581699)) (node (lf 123709958095064) (lf 954875279644983372) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440927) (lf 1044949473161969744) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3277145) (lf 9076870015751124008968) (lf 7305658333200028598407)) (node (lf 11745452175) (lf 5829873772398985314328) (lf 8781695115361749106744) (lf 11745452175)) (node (lf 8707854109071898132620) (lf 14362001448) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131957033582820) (lf 972862740790706184) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 14161207443) (lf 783715955829489692) (lf 130851414065166) (lf 14161207443)) (node (lf 65424633159703) (lf 918817892102406168) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775720983) (lf 98967723868206) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175194321) (lf 16845537300) (lf 16175194321) (lf 16175194321))) (node (node (lf 48929945346069) (lf 548904) (lf 9076536757075279380502) (lf 48929945346069)) (node (lf 1564827) (lf 10469621788) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 8265096208204882935862) (lf 2056395) (lf 2056395)) (node (lf 8523751521) (lf 16846340214) (lf 8523751521) (lf 8523751521))) (node (node (lf 319523) (lf 112163272900684) (lf 129757942218856) (lf 319523)) (node (lf 8412670172895966150788) (lf 1008893184392675358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 116556688949326) (lf 1876131) (lf 1876131)) (node (lf 3375405) (lf 1130537662727225452) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p33215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23464688805917220129c9c6450ce94e4612a8278843b18f410e538f813202e29c6c70f0c721cd29c5c3cd06454e2607b816ea243128c890538790a2233442e5121819a1b0c8905385894612ac2548dcaa70720c44575381893a379a108c1fd006a098c108537f81ee04da9bec09901b51d4e04c80d68e9f026405e45e58e9e180c3a941f98382159c0fc45e38bca159c2f148dd91ba0dbc41c882ea6f70c1446bc8d71043231c410537987ca18e41ff85a709d64a829bbc74d0e960c8429353758632149a0fcc0db03f107760df81dca6e7171c2ee5371813202ea45dc8cb11754dbe04c80d8a6db0b24098536b85ee089a9b4c26f0db14d9e00d8612a6cb194c203c3df080d4d8e1ef8069081122f645b88bca6c30a8c1c7535f809e04ca9aec2070cc2184a289c6dd0f4d03fe07f851309894d6e46587a8a6b31b744524863a69e218a9abc84511921e9a9aac019003e0362436c8c710d94d4e309875f0e2a160a9a8c6550cfd0fce1ee83f2a69f2324422534d8ade160423d534b83fa08429a3c75f268d4d261ee861b07e54d1e3888582a68b0adc30e803904254d0e30d867490470d143f788c910454d06398876ea67f03dc0995317888e162422f40c382b617240fd40bf817e003c06152ff894e03b244fc3cf113d46ee0dd83bd028607a2396c1bb078203440f544678e5a1ca430941f7838207da230c4610aae119a8d8c5111b771e7c3ef47c99c6e1de471f47938f2637046dd87791b7d1e4e3c98e3b0efa38e23c9c7810f0e39023b8c5a90ee104ee3ae876f0ee21c3c3198612826b04d4008813a8f230814021863b05b2086a234c00b0f261e42208c09d08d202f206fc07b01bd08c646387c881bf0f9c29186630821001e02c805b00ba015c0418085000e43d48b391b100aa0a1410391bb0cc2479c06f8230a5cb187410840df81be05645588aab0d922aea8ddc055235f081c11a400780b2016c02b805507ce001c79090e522c20a1433380df08224c0c2e483cf03ed1e5610392fe800f0f9c074805b00ae015400391af21ee46cc8dd86670f2a4c0a8d7c007010a020c02d8057237646bc02a866726764c0c98b832121f643fc88186ff0c861b64209868521e64b9487e51bba67e43bc14691baa67f0a1c14290fe800f03a402d805700aa001c87b91b3050a002610386670469001e02d805700aa001c99f800926764c5c87d533f883a46da004c285083a43ea003c0850106016c02b8009235e01540039317a606199c1f3879581be05ac2084009810a020c02d805700121e5498b52ff862a08da004c285000f081c20d841321f243cc00392ff001243b422d90e121fa013431b8218a67b139c2a9533b840e196c11a487f864221fa99cc62d0cfd4cde155838ea66b0a8c19253338eea1ba4722533191922292997d2a316ea02c45a7531981ee05ca412c8b7104946e61038230a35f1e5420991ae8f2b015420d91b5083a46dc1f391b92376197c20885230f2a190c8df531788264c5a8dcc055083a46dc32083e70f2a10442fb86010cc646fc98c844f08b646e438186b48f2b10748db861b09f2148c8df9319089e116c33a879523714cb61f2820500a200a2167c2cf05be0e3a45fd32d0ce922d646488b48f331e6445f532d8fd2229a995c89110811fa646587e8a65313e429d487f8e1e1d423cac8ab0e061e5425b887f0b9614f2993c0f9071d1fb602682e1026d001e320861b000e000497f8675016222bc108879d8f3a1fb2052c1c501490026267800885070a0c13e838e80130024000861b0c8219d497083f4a5cb116c972532591564c8e45b887ea643028406c530f8b6e170466647dba61e1f6a98fc491263b1e843f0531b8d0a1b5298cc64325c94c5e8798285235d4c5633282368473081c11c531381ee05b2988c4af0bb94c3e46a8892a61b04b408e8028824f0464093802883b7169c0ed530b8b4613ba984c663260f0f9c208530587ce199c20852ef837e4bba981c2070cce08e2980c59d095e11ea97fc64125c94bb60df92ec90b7235442d52fd907e1efe45b87bea5f71c3c399481d8b3a11ea3d2c7a510394be62cf92f787564bd63ae8770a5e7232c41e52f18cce08da438c8d510e1217e3db88948f431e8442f4801919a20023cfc79f10e94b760df92dca5df16ac976c3a503b94bae42088910fd54ba629d883d119621f2973c819118e1f4a96ec5ad25b94b9600480010c360fcc971c67525c320f446588a6a5bf07040e280d8a5bb0eb40ee52db8cba1b5296cc6030c121b5296bc5f70bf21b5296ac32d25a70e0c14852d1816e0772967c20904160e3a966c7a10f6a03b23e8c8350f6f23343e847a38f461eda965c2c1106a205e4668816a5930fa41f58582a58f0e7c2cc92a8a58b12e428852c3837216640e652c18206064a95fc3a902424a8295ec1dd03b20ea409b52bb825206d244fc1c102b207da36ec8c90fdd1b6e36d86010db9037606e801701bd20de3d2883690271e94409478f8f1e227c2fa52b982ba06ca95bc279256b2364407c8b9101d202646a8808a56703dc01452b1838207e2957c833255b23543ed52ab91b61f8e44d87e28faf1e8c3eb52a9837202b40e792a781da4a963e888cd0f614a8e05680af1989076e0df812303b54a860df81daa53f112423c449f893e4a766f684991c1d127e24f84a51b9d) (ReplayFast.packedGroup 6 0x6ec0f241eb837607aa41cc5ab25a11da63ac8768842707f410941cf8372073a0e8c1b903a107260dc81c8839706e40e543ef87ba0fba1f8c3dd07e10fde1ee83f683db06ec0f641e9837607a20f3c1bb03cd08a60ff8228844707fc111440987be1022112c1ff04491dde3ad8776880b0f7c202440b87be102a07ac83901e91f9641c87e48fb320e43ec47cd90721f323dcc8390f7120ae44d882a90af226c44c48319136215a3cdc8310f351eb641887ac8f2f22443cb488191222202425c8911095215645c88548ffb22e43fe47b591721ed240cc8c710311fee46387fa90532334414478d919a1e32428c8cd10a120b646a882c911322dc46248679186219a005c8c9001517d645185f48acb223c2b2488791121592442c88b0ac920b64428564905722342b24829910e15921b7c82d06dd1eee415836e8f1b20a41b740f58f7603d2005c78d00151e5e3cb800a8f371e6c00554198ca601a42438406a81306fca0c540180c6507a9ebc1a927ad4ece2a093b2a7cf01a49f3421d840a0872108c623042103fe1f580fea6cb01a49b240c38382030a3b8c75d0ee11cb62e0872ca68b09249a241018386040212dc20904b508ce1038232889b0fa422641d7837e075a0ecc1bf03b1077e0df81de8437081410d4217840a085a10cc20504310ffe1f283fe8d1f1d84347476f8eba1dba3b6c75d0ed91dae3ae876a855b082c15644c587d6131210ac205042907d60e081f483f707040fd41f3838207ca3b9c75d0ee50c8603c8320a7cb01e49f253d384125002981c075281120be03e9302880719141ef93cb080513fe0a88028844f191c0ff9359044d13f607b93d2846b01bc103828504690bf61cc82fb05fa0dbc4178839111e14ec29f84ff09fa16342b2544f80e24c1a3f9c6e30cdd1f0e2b2836f289e223228fc06503fe147c3e187f2a8ab00ec9e054538262514600f80b8915f190c9ac88aea663023c022843a8fdf19143f793312725513e44d882ca89b0abc09b544b80de4fca3fbc8310fed504e1219412908b15a429247ef83fe0f7c3f78845044e102417784f902e50c36186838ea89319743a5544780da05cc008808ea88b00ec9a192e1278121d62b288750a214dae121936b26b34d6433a5315811e003c06d4321840e0c8498a53c7a78e19ca9dcc2f9277108de1038237046a0c3414146bb8b561aea9f9c20727e5510e44a886b919a21aa9e0c3dd0c364f029c1c05b0cea4e0ca1c47d18fa20f52a1bc3df286d5106142937ca60b01f498243f587ba0fd2a1fc6190ce950f60ff8226a82707fc3239412a8031a24a00543b87560e3a9f1c1ff283e09d49f152f1840e4bc2a1cc02f03120222a1bc503081150d62b2887590ea231c44452f1862a4bc2a19c09d0b0550c603b9306a85f18649c953f38cca4fcaa16c7651c8550ae9709392a7074e0c3d648cb907a022228fc0f302fe053228dc51f0a3522c646588b0a853189426987249047090417b882326d5209e46a882706dd509e079817f099e00ec08854258c0219faa11c26f05295086387874aa83f192c2468406829f03240a7541d85ea4f9a43dc845119221ec29d541b840e4bc227bc041011d13ce279856909ed502e034940a91071e6439247c581e6133c0a6853b0f8a20c444154198b4e0762a0bc6570cfd505601d84cf01e60fd40a6883b0f8323243e0541385ea089aa08c2db09ce1ce2a07c2cb04fe0e3aa06c2d505920e3aa05d3e127a24dae0ff936aa8130a1499d54078c0a181c0145405861e0e3aa01c26f01b54f469e8884a8a37146c2c1540184fe027c12d53ff80ba4f8218fc713071d0c6e18d831f071d228646588a10be94ff63618e44a7f718ac32b93ec9083081c11b47998f322102460c8c911814fe63b28e48a7ef07fc02d936b8ca24daa9fac6850d694fce18b8236a7e30f7401983f4a633066c98c46d98dee195436c531b8dee4c6a9f7c65b0c564fb6380867ea7d71edc3ee535b84b20e3a41ed35b10794fa6019852ca7cf07fc3298226a7cb196c3ca53e390964f4411253e187be193c2808408a7bf0a1c99d53dd8e161d229edc8ad0ce919c633887f6a7b34bcc42353d7801a00649eac4e727a70b6c09b53d191221fd29e4c84b279219ba9e7c57308f14f3623b80bca7974f1c33a53c9912222b29e3d34f11494f160e9938ea7871824399452d87ba189426683f48a5714ac2b8852ca783133c1fa53b987ba019c28693bf27820532457c2ff277119c641888af0ce14f061768848a77f193c2868408a77b4e4c02e88ad0f570224195c8910f550ca6194837b06554eee01f874ea68b07f49a253b983fe1fca9dbc011001a05b29dac00d02dd1fce3238065044d1f0e3f982ed916e1f0a174c2ed06e60ba29d9c59b276317142ee52f180fa4bc29d7c15b0b9214a29d6c1230b4e13c29d5d3ab0f121e0c64a53ab990e1df464453a9807e023c00b80bc82eb05d489a8189238d05d60c3818d227905c60ba801902e14e9e19e93a0a74b4e949d391a3048e47229d3c24b049a46629d2d03d206a092481853a3840a012410a53a195d20d0c6a2539fa73e44f48e3817d22d54e7e9cf9135030a44b29cfc18b02fe458a9cec0f702614e6e38e8b86a733166c39ec54b0bb91cde39e85fb0e6d1aee00f80b525791ade35d85f90d6d4e5e2ef84350bc14e562cf84b50bc1)) (q (ReplayFast.packedGroup 6 0x4f1e9e38406a8ff0fcc9708672a8f701ac04c919ca8eb00ec15b8212a8b7019417a943ca8af21b4443544d8c76086aa24d23d114d50de15183cd064d50ae0219402a82b15c42ee5413807a18a4a0582b710861e74109540b899e0fd2975c62926964bac1fa54038c6208629b5c17f10f7453c281887aa63701b40cf808ea57b010c10a5241a68a187445f523f80de023a91ec7e9042548ee197832905ea314291bc4e7026d48c609083a90b564a82917c03d0c3a19cc45392f307e6113c9dd522d807a0fd410984c7289948ae32382450449120e02d8245287111f623e856b0905489e36e919d27ce007ca4048af807622ba8cec65300d21b74a018224a2f7186ca159376851f0a3c95e5179a82a4dda8bbc3cf064d025604a90eca2eb186c8afd12f26ed453e033943690ff199443f514d8e1614b43a48889107d452e2819176a28f1a243e0514590522252558c2a305c522a633291ae8c97096430945e7a5c2179a0a6c8a70cdd0256325814d00c6467c243809500de468421c842f2346466c322861b080e4d3c45292d10cde1bac8d3467989d60ffa325c14d080214bc33c8095233e121c037941d25a2230c8d3817928022ac489981990c9519e633c919b0862468a33cc52f029a018c8cf848708020254037866b0c8a10ec203804510924d3c99188a50a3e22a4a25941d011e46948d5847702f2069428086790a7522a6322848700c6101c9a788a50a3e212499180450a5e01bca0e808f234a11dc05f81790c6a0ffc09184c7036214ec19085012355219e30086b08d171a2c3e0c09b04b505360a6919d084646820a6c09500de467ca0e8f431e8e467496888c3084a1064333941b234e05e48d1919b235e0bbc32084890dd6186c13e866f114e22a445592f310ce4c8ca2a91330332457c02f814d095a14f42278505017e46ac0e9831a829b129c30d88a7114a4bcc3e0934907de000c298814ca25f4b8433750b9898e154a7a2d2d726a13d0632a931a85fb140c8ba414f88aa4d2204ad0ed232e02540a782fc98db1bf49a848af899e0fc20a7c4392342467ca0c8849264622bc0a784250872507401f88c3003201b48af945b0ba614f429c818502fe131c2669199226604dc16d91a8829f109421c814f23410bb61378296829f05e4a0c884d0fee2124176865300c22ac489981a5033246648af945b05ea053a558c8492646211c979803b099e14fc25383f0955f18ac33f48af8862466a17ec095084a467204ad0ed05fa02548cf88af232e51d48ce9419269e22948d1919b0c361bd433748af885e468217ec2fd21d919465fe81431ae90bf68cb80950a5e10eca3a82fd234619448cf8045283a023c8ce801728324f349a791a5114a147a33cc4c707fe18d431c914d09a248fa328d19f033e1944243919c8ca314bc325d45b1c090bf617e91a2829f053c114451f8c2e1bc433742fd812a467c030919d23325064121934f0c96502c45291a7235650bca2491a8812b465c04a90ec821b0c3c0b9409780ca504a04ac4230a3e4684038919f0ca2025404b40c785b613b204bc8c3283902560cf81a5234605e432383dd00c207fc8af8f451e8244cc01d9455099e03cc41d883f00161b743df9323012e02540639427021a0bf411446518832466a28fd1a30a3e090c8cc451f8832467c328851f00e2230c8cd91a300c201c43239343114e229497986dd26ee089413a90b90cef197c983451f883201c4211819f034a147c91a922b22f622bc98492368a3f0184984851f245a48f48be947b22960bfc3e2451f8c8e147c30d9445044e44bc17f914e8a3f45e4918914705fe141428f4651884646848cf84190846194403893090cee19e41948aaf2432489c90f88af8c3622ba557d457030a2aba33bc0710cee45149b58c6f156214d46365145a8fe2ac233bc061091248ec98386630cbe4904917867724451946038930900c210643289227247a48c43239483288a515c0cc914e8ca31064328867906520bfc2828c508ca319440308419084606648a282f72336520c8d154898b3613ba9e5c645080e186c9e554878dea179aa42c59d08f148ee24493070cbe48eaa41c61b044d52061778172a8ff44cc8cc818b23414dde01b9376a8931c3ca24547d8c4a0fd2a3dd2350a0a48f2a3cc371065951de2b985e0a8eb191c3299232a8e70e949505471879607caa37c3cf03e5516ea2d919ca28b48648a2921f288a4872a36cd1d0296340aa35c657284151a61548100a8cf16ac0ec5465a7b21022a31c4ef0af211eaa30c5730bb9517e03792d08cf345f48bb917922fe45d430d8061118919de30d88c48bcf19e42f38676a8bb171c0fa545ba342140c8af54598896029296ac3cd25a9515e17a82f722fd507e22b83f2a83b43b4072909ca82b4b849df53e3a77e186c01d88a725e60fd29eac645080d4efe30d8672a74f4f449f3537788ae4d22972d2e526c94db696c9448a6d703dc9c48173079e4d062e392b0a62f16840ec52e5909a1fdc11252d1850e4af633091aea55318cc35a48d582fe50523e2c17f0f8923363329376919306fc95e48c7873a4aa2462c64726d5192e32593e29047016c41148c3807e023a45cc06b011d22de0d493d491470f7c9df489b80d2507244cc3d3274d224607c936c911f07f4972488d8eba4d02445c499262d07360dc81cc83cb) (ReplayFast.packedGroup 6 0x51b45e34b13abae2c4c0e181c11e4201b40b7816d06320c547a18f612ba9575e02195009ec315dc2be842508721492589d5d7007e576c3428041008a2c4c75985810ade11ec7508f551ec2115c7b886ed1bd9576eaeb803f1d661604022856f007e0104589847b2bb55776380862b0d692c4e21a841f0aee15f409e85270ade13bc7ae8f671eaa2c4c77e55d7abae023aaedc3770ade1adc35a86330edd57660e181c50c16183401455d7917201bca80838906fe575c3808f412b9d575e7a195d59e9608fc7b44b138a06133c0bf8b12907b20f4a1c55d38e0a19faa4ec63b2939574641d826f0dba08924c3c8ff015a261aae7c291052d573614680dcab9716040df856f038a02fc05c804b08f1572632c867e9dc70a1477155c78b8607aaae2c617048a19ca771c1c5038201d40704eb39d661c0c7718e6300d64b7a771cf6101d23a82759c7031ec23b3c0728ea0801301f40044e959d2a3acc07180e51cf53ace72980e71d653a5672b8e9501d23b8aa72c1830a06539236cc6850db1570e0e181c507ca011401455c19f8e3c547da947d2b3e400278acf891f6a525c78a55bf8cb619faadec4f92b6556ee32a86d4ab730cac4569342ab6b18d4ada55b78c121ae2adac4710df156ce02e8408818f070c0df856f0afa04cc0638130ab63190c33a55ad80ba091cad655af848256b60c68088a80f070c0e29406ab57180435c55a99ac2569e3be8d62ab47568c10855a588b60fcaad1c7eb0656001a7c2cf8500a201147344f859ce6010c7c255a1828a079a446c5a507562232acfc2d9042d567605981ceab371a943558612ab3312642c480b3039e53e4ac755978b4e028404c858306f20772acac58d2a15119e96e80472ac905a60b28169005109b625886ad0b5212f42a183f904da13b494f8466ab2716d43ad81b90b1a20a2ac8c3e507d211e2ac7c5892a59563635486a30c25562e395872f0c25562604380f0ab0f0f3c2e4816b03ed561630185f70e71560e222843d0cb24c1aac0c58d27e955fe1e7815903e5056e2e4815b03e921de24887a110ed55f62e4815b03ed22761e7816703e51ee63568480881b1ee444e426d8cf6103421d426984da0d7c13453f5873a02b40e746f98df24fd2abdc3ad0edd55e625c853309b14d1e2d69346aacb16b4ab25577872654e2ab3d0512472091490a45638b5a559a228c56308a2135aabac1232811553e1d4954eaae71a4497a55718d5a11e2ab7c4b9105955b609184eeaad7057c0d955698b424afaab3c1212acb0eb49505563875a4b7423a8770aac31b2413c45dd8b8a151c2ee555f8b3e4bd295bc6c9256e1ddaaaed53104c9556e3328232aab30f2414b5557874e53aaaaac3a725e907b62e183c50e8e07b2aa9c3a3069a0f6aaa8c0752371553e09081d6aa0318dc10c481384f2204c24a48d3873a540438e87d911a654daa63c633298e1ad2aa6c31500f24c4a955c3a307b507b60a58777255607b2aa5c8270ffe099aaa1d54304f155261cb829f0666083c15e953104d9551e31b8216aa8b20843dd55438fc62042aa0c22104ed53f62cd94fcaa7f0dac15f553d874a0f6aa9dc63b0c6e1dcaa9cc25504d554de34f85950ed14d1e1d692f488231aa42089346aa6b0eb40ed553384d60b04a98c819100554a640088172a5154be1b282c0aa5b111c231552b8b8a1782a94c26b06d60b02a93c63327e95496115938aaa4715cc23f552190421f7aa8fc4c1020121be3ec886eaa3b170406881ecaa3704841735519897a149a181c2210605545e2e285470bbd54562238494aa27518423f551185b61cdaa87d31d092923762e3889e91b31d6c3a3829f11b9142606885c10eb61b2424a885d10c21e8441487e511b207b42848776a68f4d1c39c550d8e8e38baa85c1050399542609792a0905720ac46d550790da135246ec8dd0eed137626e8582aa0b1684a395503853e209aa7ec5c529f954061cb858f016653fe08581d0a9fb15042ef54fb8cb608ca409c81310c153e642a87d4a9ef18ec10b54f5809a0852a79c631042d53c62d092eca9df085c10a85f7001a46baa76c5a103b953ae1e3834b07b54bfe05880c903d64bfca74c7b50fc1539e1e6830d0521539602d865301124d5c20454e38086086291bc0f7033a011c91b52b380e64acaa70c653044950ee39c8733054650eaa6fc0f90559537627387ec800f001c04454db8c8e016c915943d053e0eeca6cc78d101609e2a6bc033031a5356465852ca78300bca1c883d278151f6269947c859f003c04f82cf0435534e3d08884851f01d414754d18c5a31b2a67c32b299b22b4a65c6470ce953263239342a98f182439c54c59646530e59387791651530641387ff04d552fe017940aa97b012410c54bba7b24d92a5cc63118d9525e0269496a45b18a491654b78b924ac2a5ac38f29671c4c15654b18c7a014410c54af801a08623cac0790f2952b6026863b05c2086a290c521260d52ae31e805107fd52a612d838ea94f00cc04440fb81f61312a52c6090bf21ce2a51c3d9071d52861428296a93f03dc16b8136a93b0b6410d53db86564f6aa4dc27524554f1e32086eb090a4f1aa4cc46310aa2212a4bc631292b0b5c10d54938c520fcaa0fc629283d52461518326a91f1934112548d8e0a0a6aa45d483046e17dc10c548385a60852a40c3a903ad))) (q (q (ReplayFast.packedGroup 6 0x1fca7c0c6192b61246e313891a9edb01742034f678932563a7aac5bd2b411ee62d487b89e9f0ea4a8d4f4b8732542a003c02d000d3cf612194c89e73016ca4d4f31806a507a796c03d25d53ca601d940a821b03f408641bd80964f3207ac1bd01e93ae61ce8eb89cd30e847344f1d80ea510278cc03d29253c5603494e09e1f18ecacf4f05807651f2290c65f0a413be60cd954c9de70e7ca9b4ee58b4e542243fc51910fd3b8e02393c49147019c4514edd87964d0241cc1bf10713b561d281da86cb18dc1b24e5785a2395a33cc6390cf13b2e1d3955e9d8f16b4abd421d80a20872761c3cb2af93aeea9f82649d73165cace4eb78b2e1f44ace4ead8b8e15342ef4ea983ba119c05e4e9ba542077404c930c9d2b164408383a103993a462ce84b30bb53a361c983d49d13164c9fa4e5f8b2e397a741ceb91d6e160a73fd1b103d139ee0f594e901dd39de2de814503d139ce2e385e09cdf111c2c785649cd705641e783229cd316640e74e5f815e073a1b7c3b304aa0f541b78e5b85e209da1b2c04904350c26019861b277a191430d93930066229c45292f3269e0fd429995b2860f0c241b283068d9b1a0c36648858b824c7c0f3436186c60d8444248778b7212e443b850e857700c430e93bc8223134415d81109caf03e4a594e5380b648aa6c5d2f30fd248b233cc04f0cf11fce30b87f29aeb00f431483f4981301b407b819902e529368a793d128b528d60a2814717c5266628a85e4929f1a1432f86d492370aec109488380d24f1a3f5d2f326911f163a088a08ce319c411242f585ea089a1c4c06907111ef632980690dba4da411247ab807a18a49a5457d803a4d9a1bfc37f030e1eac3f543898ca64b921bfc62928e905260249500818f3db40638148836f1dd471a40c7818e4fbc0db8f43047a3d2a0dbd3fb036e1af49f79501001a1c041c4837f25be573a0dbcf4127de031c3158f9f1f06401411e82412a0208047da8f150056085c7e3959f055e400451a95c0818f1c0431595bf0f8a031c72f8e6b1dd239fc380862b0aee0dfc1c2857d282e14a41968e9105fe14146c38f411d12362c35f8d74818f1f140db80c71cd21e6e0269500818f3ba4380862b038615dc2be81c1282e066c3cd80c7001a05bcae48524836f3ba438081b70f371f1431594171d2239fc2bb857d082e3d0473b852508523a242808e7b090a3812100c0512a0106de3e28e5b1dd239fc380856f0afa13bc73984cf0f8a39fc31585770afa505c748867f1e8219647448e770a4a14043ba8e1882933db477487c5038607047378e95041a18dca80804d2b3e00340158217055e05240db8f851d0639fc72d8e8d0c36502c267883f0f7e4c8c45e94272852397c3858e91063205b40bb8179265106de7b482451e9505267b68e950c6e085c1578e6f2b3e3ba4a808051009a13cc015800d009208343e285770afa3aa477193f30a521ef410081491dca3b2c7798edd036e4fa2100cf311e523be47968f3d1e72186ca5f84cf0e16220a0a4c14901c63ada0a4c1490a0a3fe47e68f1d0c3652fc0dbd2fd284d05260db81bf0382052410082031332246c4a78a4d073a078c3ad954a829305240718ec68293015c27981c11ca63c3c78c8f051d36190c9f484cd229a0f740498843181205243cd4e5381c63b0c75693e9146b1c2c79047bd8aee15f4294802b1f0a39fc72d8e531cbe395c74883dd284e133c079809300be14143de8a3500153a5674a87c51cc53a563e28f4f1d2a3d5400680751daa038c7c38eba9eab1f147a78e95037e3d9c76a80e301ce3aec7ef8ed988ea02fa754c1c30aee15f40e0807906420c54978852502ed3a561258f429cdf1f1474a8e6f1f323eba737ce6f280e3a0a74ac7c51f1a54040248e950e0652847318ed91d52038c75d4ea9849a038c7544efd8dd2387a74acf8d1dc63a52774c7c50b0215bc77e8f891f0218dca80804900a211ec7aa8f8d1dc63ba27c6cf8d1d0639ac1218e6e9dd33bf47c0950100921f1474a4ed99dd2093476c4f819f121f147348f811cde501c9f78e829f031f147c48e691f024fbc7d74f818f8a3e2473493ef1f3139a67c08e691cd608ec7374f899dfa1f149f68f890c563d04380867f0cb610b41c481bf06fe07140e08f55052e4d3414880b9001a4dba9f6c58106ee15bc31b95010092567c028847b0ede3acc35b4f89a7da398a7c3c1bf038a02e27c1cf9f047a3e227bac6ed1c1d3d5638094252bb93d3e7c395c31d053c863cc94289dab3ba41258ed49dfb1f147318703038615bc2be81c11f0618dca80804d001a014410b829b1e9e567c1a3834d09ea3d547ba8efd02da134c790817b162d3d3e2198f4f049a3da27c6d46d2bb53e0e21993ec9f033e0c12382411f013e0e7c6823d1f054fb67a1824b1ed13ebe7d7824b1f053e6612693ec9f0f577c7cc823d1f0d577e122824b1f01576e7d782451f19570e735823f1cd151b612682411f31501e124824d1cd14fb674182471f0d3d9e0e281c1050a035a589c199011d1f1658987c527de3d2a3e2c7c51e9e08eca364b138f8a3d3c7b4824928d91f1658995df27da081cae1819f035606940e181c5011a501c014884107ce0bbc7908f5d1dfa019c7aa8f670a061f129f6d5df1626576c315808d280e4fb2aefc08b1625576eaea946dabae3d0a7b0c275091a) (ReplayFast.packedGroup 6 0x34d469b8bcb193e4facae3567f874618ec10c82e100220034021967f07b55a1e2bd856d09dd5a1661680ad1689572e4028268a03b03a480e4d8f9b1e572c6c88bdf2d071f3c1e192ad28515a063ea80ad04aa2014132567d9a0e34dc1df967cacff0f1c1e581b5035a15240bb567d9a6a34dc5e58c9f0f9e4ab4b3dcbff2b8d59e624e9677819a03b2b3ac2db2ac959ae2c9966aace74c6c461806f065959c61de8e7aacdf5684b168c58acdb164c1ca966b820e0732b1fc23f23592be662c8af92c7e359ab34c5611b79599e0ae9524969b2d346de5665820e55e2b31c6050c161b52b30c015004e04cab2fc3cb07b5597670d8107171958b6b168d8cacb70dec1ed56318cae58c43a656598742397ab2bc0dd21c9595636490feaca703346d552c387424b0aa36c0c928d939fe25c8e7eab2f032cacb56518ada3f1ab27c2a3064509ee1e18d8d1c1209ec716564d819a440ab25c1f700e64ac2b24c08f118601040eb5647847a3212167c2cf01ad58be98a931b00da003c008962f02e5591680c901d0492407ab21c7b50f9559063328075235d58fe043833b206958f617c9102ac7701ac047800f01ad58e6035937cac6f13142c156359cd24a940755633ac66091c1209196ac6740cc11d9030ac6317ec33f562f8b92507ab16c33b16394c560f992b580d64c5213dc7470d9216fc13d92b50eed58ae1249196ac5301d403c90e4ac17582c6de5627878e0f6ab12c01102e5588e0378840ac430104174561f810e31ba962c5332589585e3f080c9101e09da13dc6c904f54d2e2d3934aac03021c642427b819a09eaafed4291829572613b836b0601550e06585c11cf54a8e5468b452546021c81a4b1f963e34d460a92e51b1d4a8e546833916bd4016b008d8e969b2c741a18c848ac315845a64cd98d82550a5a6cb4d1c7e0ee466c832f2c1220d43db95f52c1638fc66c832f053616a41dc9609106a1edc1d586ad0ee61cc48024cd99c7e57f45a6960b052a584c66c95f5171a1f5440283cd054602fc1d5875d14b2295467692a32b921a4413582531d420e3aae4c3cd054622341d5875d0eda4bd4395872f0ade50ec325961704ae08b408b8125005205749c54cd9971a582c71f96130772336441a95c92c11584e1d59604a00b584c5c64cd98f6e2d3466c9004969b0e541c98b4cac3b1f440e4561ba7d650a2b0cc4a32c29585e171838f041a094c1325615a6d257ee06592cc8ac30484afd95651c790bee95680c905f615840f5560fa7d6397ab03ce1b0f6e3a22802c7b72c1e0e5472f88010756581c6608731015a401266cc103025207340e48593015a3362b09cced2c233a2470d560f8b521694b0350058ee60ba43489004ac1b128c07654fba8b653ec877560babf638f2b04c3d51d1a0e545a65607872a375c72f8e89198158163568770ac070e5472f5601990e088469a55ff9c7e57f63c08e36abf71df471f55f98ad2149aafbc0cd1c1157d65c68e5f1bcd30e661c80c9174557ce0358073035d57c60d181f6a61f0edc9b4411384ae0e3a087c15f081e14aa001c1130006043a916cbb9261e48b2af7c20d05d157b62b3952285f706ec956880905f6209aaf5c5ab1bcd50a62e1942889ff33c48a68b8e82af055c27f55e9966a03245aa52cda59a1f82af3c7a3100d57965dc914d1669327e64f914d16a9572eae58caaabc738240668d32abc30f040f5430b84ee0dac185558f81aa563a975c0c907824baaaefd0f12aa246b2aedc0ad229a55dcae7c8050fa9572e8a68b5eab93321419b8d8c8ea71d4c006874eab8b4ac404c941eab8701e48d755c19c5a14cc70d55b18e660b9aad7c11b025600a2ad1c86b0b2255e2ad0cd8d06722c72acfc3f908f948b65dc922d19994ca62ca869f2651567601180d8ab33134c9f15597894603baac7c0d300513c867908f04aaf70b941738a51809a0862527ca4f14a2184aab6c69b1981557e1528028aa9b1cb41e0954285f709dc17d81e4aa971edc8a6553f823600a2a9bd2a31719546e224844b04b5542e12b8290aa1315bc2c095cb08fd53868f7919f047e46caa64d0ef21da08fc87d547da54251f40ee464ba59e192c1c754a1876e032c73d549b876e0ecc5ef54938092500a916c3b7245951f602380bca8eb077495080470e9d51b611090eea8b743b487d824b047e405c9e690eea89f2ffc9c090f6a8830a9c1c75429819207aaa13c14b03c9375e5c18e5f1bad4e069c08e0897ff2ffc68f80cb17955096642808716392ffe06480cd17fd507e0fb92b100e6036aa05c08f087d501e452934f28014abe95783d4a7f7012c1ff53f3803e05ca38ac7150c254fb6222944f08754f3603791b8a78b0fe423c5369819617040f5536787f2153c279534d858e0e3a9a5c12f03bd3a6e2d38e9aa65302c497fc49d2a59400634f9000a5fb153cab652eb8b7a07aa972c0c902860792916c0cb03d548ae1e7838ea3631f947374ee587523b928bbc14b0b7a07a28a6c59927e91c6e38d88a0a00b08341345001816209aa7fcc831100d3f7e15191769f9b029c0754fc787524a827dac0cd1c193ebe24e8f9f816256227ccc6d10da6184a167c1c5059d3e361e092fe822300e40884a4d8ca629327c4c6472b893e1e0df959688a3155c2284f85873a56627c1c05b2b5d00d601a95a28d77003c35d47f38c82)) (q (ReplayFast.packedGroup 6 0x159cb2592b1018a401405895eb289f4c546765005a37234cca12900b213e03acb2490050f5e58d44048b8f09fe3822972cced03ba4b9498ac0ad17194b96a12900b279a4c5484f931b00da401400881730b924ac4062963517190bee17d8ced015a02c46f392ef171909ee13d960a9c3b080c70e8356a56f230c01f8017017148ae566808718593056577808718a509ee0538c15079634ccae285c91c7e3634642822104f5305614a82fb84060d346998ced163a095460a839f05f6304a7dace3f0efa36f270ec203069a59a2705c10303212b7e3ef86bb8462064a2b0cee5075206fc2d5923110721aeca9f8fc685a30b8c31d82e684072b7c14c8adf1c3a382c2b082031d8e4d1c3ae83a9037e58147da956525ba119c69982d1228e1d3c1c783cf2b4257dc8784fb584060ea470e9605268e4b743a98703289d39fe1e783249c3b38fc705877d1c79382e56f8dbc91a30f0c06686c90b7e127422388128ed30e7c13588d10ed12ffe151922a95bf080c1d4965f1826080c1d4965f17fe2b7c6998ced04aa38dc70e8e089b7f095470e4adf84060ea4b2f8d3315be58141ed8c13078e4d1c76380c90e02559496e94ad0ea6516c6424d8f8b7a14cc73f4cd981923364a144c9f8676439a56fcadf04060ea4b2f8c12963f16fc95b4adf84060ea41ed8d330192080c1d4965f20aa33b412a8c9f1bae2b7c1bd83c705ca363c58f820d0fba1f843ef839f1002203c4108e0b04ca36fc05392ee9c1702c434f826896431f7c118818e95bf2c8456f48db91b61dda6ebcf4f06f6554a69ad51b071d327e10183a92cbe304c6768d330406327c1d4965f2c4e032412a90551b1e32143f087df101e208469a8d9109fe35da6dfcc631a6a35ba6c7d42925ca364269ac14304420cecae44c9f993e0ea4b2f8d34990f08845ef42fb8192415417d8c850f5e021c0754c15a0aa30547208c87285203246c74b1f982a2c7c80296169b1f021c55a4d35959a2c865908aa104aa032458486c92a9934a612a8d8e993f0ea4090954f2aa60dec171863b29792ad6a7480ea8fcf0104099420384062e3213cc5a90d5a1dca101cd3304060eac13c888d0eda1dbc34885a919da1b161ce80ad04aa375c311d5cf04d5080e5c68e3d0eb2080c69483b5072a06e413c8ced015a09548a695db0c46209c3ea877d0eca0a7440290b10d8a099410682e91dc63ed4880420383720abc3f38dbf1a2632d41d080ad229a594c101416d80e605b23f3c7e71c79188e1ce87cf0ffe072431182648d8b0e7417282e7041a040c36247e79a660e8c0dc82790eb20e8467680ad04aa45343e787d5100a099410682e5053a0a8c64f88268d8f095413246c5ac360722311c1032bdd0dbe19d8087031d09e613c8b8c859f57fc6de427984f21cc416782af1a6633b4af180ad073a06e470d8e890407080c71f42a1873a568475b96051bcd09e61678ab51a6a382c71f80ad073a06e41578203229a38f2101c3c30eb609543e787d50f6e1f5c40488270f6a201441a827904ee080c075826b04ca1b1c362805b047a188c01882130fce1b74a1e82a106de27943c74e0b859e34d40668dab1c1a1df47054d359a2634a669a877d1a6d2ad665a8cef0efa33c227fc3c3019a5582167cb8d09fe1cc416783a31a6657dc6768ab52c2209543e788091a514aae22a8f189a5338fc71b83c30d8209e255ac0ad073a0954b028d291bae20243ea87b5100a03ac132960116422ad41e1823d04ed41761e592b09b1f0e7c77988d1200113fe6c784fe9cb717240b581fa9c77198c3a64d8f87964aaa27fc3a307b60f1c5c68e3b059e415467680ad073a06e46c7825509fe41741108bff01d6577c0438aa116421d6c72d4e3b874657f41ed42cf8746597c1674c9f87760f0c6c842cf859e327a70ec6c32a9934a63ff87cf073a02b46eb826b0d221dc2397c49d118d0b3e6768d290e5e1cc41d19055059e304c5c680c904aa0e7405694af1c7638742c98e89118e1f3c3ea8809100a09e4373826aa95f50a4b0387dc859f415412a875d2c0a02fcb1e9641171e2cd4af48b71168a50a405887e10f6a203c0758277048208f484390b5295e0b3ab20d60520aa09541ce80ad1bae1f3c3ea92ad10121ed440282652c822e8c5ff8277047a03aab20c0c9285209dc075823d191158f65c683c7017e415412a81b9073a02b48508bff1bae1f3c404827705f6305c5ef875b05e2209a17dd2ad05f650a46c84dd7873a3a246eb4d2999da1cc46948b551d121f3c9568bcb1a6e0f14b3d562985f61f3a72dce5b2851586eae782649cb71f743f0878d101e396aafec3c72cf9327e1d1965f193d57960569634aab75904193505da0aa321c6168b4519122e8cb0d914ca0ab0f041e18c16993f0e8cb138c9ea08f4154823824920b953ee5dc80ad1669327e06e94fb17fe327c6c795e52372556c878963d2c51579684190ef04425a12a7dc3a32cbe59fc1d194fb2bca0a8c1718125271e02e40e2809b071e2ffc76955e5acfe2ffc0538c9f1b1e0eec27f80eb2bfa003c00680d72bc957f60538c9f1b1e0eec27f80eb271e02e400b95e5a3723214110910d048e441227fc7af255a13fcafe8e4089ff1ec43db87af255a5794a1484fe993f341c69b83bf193d53eeb3f83a306f60ec41e382e3024a4e3c5ff8c9f1b1e321411094fa993f) (q (ReplayFast.packedGroup 6 0x295c52983a504062c7495194250de61fec05380ab0152304c0ef83c50b86040c16287a31036050409f87fd0f2e093c12887f50cda08a2401c0a725b91fee1d295f720611e8e59081e88de71bcc1348803100e1fec3d182510dea5622379c6ef0de60944a7d95888faf080c6ad87c9059e0e9c64287d71b1a0a7c1998b8d289e33b41cc820f1612386c2d295550ede1a4438c82692a620afa3ebcc851c6e2e34a278ced0732083c3eb95f51bce1f5434e95ca8faf0e641d387710d2209a440387d703920414a758b1c96130e640858b091d115a5e142957ead2b02dc0ec569387220e4c652569188ce563a9a9c66326a55a3eb4587dcad1b0ef41e28d90ad1709541cb878caadb1b2424a4e39abce09aa6f4c33505813796007801f026d33beab28467026d0ace400878d0566099a675cceb1bd233bc34e8e3899d733ac34c956c99d73794675560fac1e4da2b44c331255d5a169529678acff18dc358567da7d64baab3dc0210036035ab3ac01f0032036a459c7f711650c1619a8304aa070eeca81563d9b7a58f46c6566985560c929bdc3bf0eee1d1c0a3937a86df0dbc6c6565d8c0e183436a47c98f9238f2b29c33505791dde2dd8776ac831b040f64b8382122e0a24ac447093a1252b1fc6ad0ed558f61988d5aac6b0ecc1dc8d908f730f941f496070f7158be0658f54ac131c3c3a655ff8b2e4bfaaf5c6912aa94b9e97381c8abd303748414cd987823362af1c6590c25396e1e78e5a8e5f033439747bb90321eeaaefc3a707b51aee35d87d2a8a7011ca2955db87663a32acfc3bb0d8216ec46c555b86d60ac41325537aafe0564aad8e6aaa4318c410d54fb8ff61eca9c0c62d0cfe180c39a535b8962567a98ac24722114a8e6ad8341163948b61cc859302160732915c041026145de1de91769f6b17dc39a4b4d81fa0ab2584c7d310320af257cc14b0b7a0c14a9081e88e4f18b439a42a19cae0e3a13cc0110032023a101c2031f6a1d741d582a105460f3439381bf0b5a55941c782571d522be41a382db04f20a6a57ccfb507561c9c10182a125ba158c5848b4d15f13056b1f91c896130f34577472785421c9c584834705352c2639395df05351c9eaff82031f6a0a841e682a307561d74b0280bf2a6e3a849ad87270506427c44683ab2bd6321484782db05ae1db484e95dd154308fc855472784063ed4aff83ab2c0a0a4c5a695e285432a841678fb50e4e080c15083d115df0eac17d83da9543080c7da82930e4e158cb3792dd07560bec55047278e4e2c24916966f289e48aa393cfb50e4e48b4584888d15de3052393d22d2bd22c24393522d84060a841e8957d0bca2c24a278b1b21652c2658482cf1f6a584c05f4b09a45a4a8c95b82031f6a0a4c05f85a9075622343b8876f1c6e11d416d95eb227640942518b08a54748b4af492b7284a40d2916c20305420f44aa94b1b9b1a1c8e71f836f8e8e38b2150cfb505424b74391836f2cde48aca7d8b1b076e582441992ad26d248b40568b7ca4570d5c8504d7fa7d63ae258dccb5015a2d9a150c36f0e463ed41d5966f05420d5c57cc29b1543119c9a396050e064ea43a791c5206a039c87842a18e460dbcb378fb507564adc1ab829b15f240d4a4d92a3054248aa1b7c72306de2a8458d8c1584063ed414992dd07920eac3ae888d0ede1db471b856f0b5254dc6bf82c9182935fe9ad838f2bba0a0485586e9215d3056af5908e96370dbc5508fb50e461cc4577c2db1f6a4b74af5944f211d2a867da836f25ba1c8caf4872799da4c54850436f9f6a0dbc17d8fb5075602fc2d4876f1f6a1c8c1b792b70e620b6c3938aef1afe30545af810720491c9e101829327010dbe7da82030e460eac14995e906de029c39192b7206a2a8458d4723abb659a22f4c7270bd21c8a9c0ce371826513c9c0562d82ee06bab13d0c720ca038c88b5625ac22589405e54418cc21b52550cc151612510455080871745587e9b7807700d610fab0bc00d0265584600b800d0179581e0118015017158062e183c503d1571e1e295c6abd7597458e4fb59c7a1f24af58fb4abff57acb3455f787a257daafec5a3090215e427a55f7ac92035403681f2abdf546c02182e286df50941b755eb8526080aaf4d62d1909578e05f95372141577e10183a307920f6aaedc2030792554aae4c6050cba542c01455a19d1e1d947434de58d3e3792584d61f1611516612b80b528b1320e05e81de96372c6c0438c82a7035104704436f9b1a304c58e8c851c120ef40a18c870b82032c3ef95a12ce208c4053938106de16ac08181deab4303aca7481e4aac308c43ef47698d361da2a9fc543097a4c2e1fc930a8ea319943a84301aa420c02a8dc2e305a20862a2dc6370d651dde3a38776a6b71d849ad54418196128c9668c86a5cb18ac33f90338c021aca70ec16702c600a2643c3bd26d131d63af944084f719844204203840609ec1a38294987340f4819823f20611b1600680da84f73874101834d04f60eac44682fb1a66516c61c922b25ca02b414b96050d8a1a443b682db211e2c74083808718e930e6a2d83d7052e5814a9b8d33201658bc9e6909f2c76420c0648c87187152be007808ea8b702fc802d605052d0beeb3a8ec684f709ec1d1960a84f7582c13d82fb0796080c1a69004a5cb2a340438b44a00b34cc676825525ca) (ReplayFast.packedGroup 6 0x4ffcb9684ed2e725cdc9fc8fcf20123fc42668e1ea7f315d4200857b0cae1494b9d93f91fdd5cee2808e2eae7315ec2b684ed0aea10042928fff1f8a3facb9a9204ae6f10cc318972f28b61c149a8867f0cae1b949ff53f784824fdab96c75f0eba52b4b9653ff9f923fb47fe9007006618849ff884725e614b47949003295a3c5a741c45b1d055cbe21b8631080215d42b6857b1cea1c14b978e8f0cfe10cc32b84ed1d0214947499735899a5cce2808e16ae631dd4745572f8c621d7c3ae94ad08665cb6b438732a7f31dd43ae93f8ae575ca42bf856d28b6524c24057298afe15b423d814908f15c9ea2d8fc4ae4b516c74357238fee08a2af1c2050c62578ab90c7610cbe1bfc36a571f80b20604a53571da5c23c12acccfb11f4e3ee478186f12b315af6019814e91631d843af83e72d791c6e458871b0d415c6e34a800511415c6628c97178ebe5c56332874aa93f0134a4f57138ebe5c4a71dc75f1c755c4e33197118a2a1d2ab87c61b27e152be3af875d05b252bab86c75f0e961d3427c82ef274f4e9c91255e38ec21d7c1f395e2ae17113cb84c0490e9d516e381945aa6a703dc0ce8172871b1d842bf838d0aea15b47e78fbd07ce4d4a465c8cb27e15c1e3af875d0e655c1630b93bcae0700b430b95a4a8b71d843ae945aae0318ec39956ff83324dfab7ec5f70e955bee30f84cd08aa0fbab7cc61b0c323f2ab7bc3a70edd5b662cd96d8adeb186c9c956f3874a075ab78c5010c9e1d22203c4550c42101c00083f2addf0b5c9d146718c8e19c2b76cc39049609148cb46bb820e1aecb354dbf81a236fab75c5c7079607dab74c14323760cd456f56e7806618841fa56e5809208642fb95c2949b08ec52656e392da25bc198896aa6c713e4912c65326c548668cc91ad047a40d2894c263207d41b69129219099a4872831d063099a41b26ecc3a52251336e66d869f1bb141ae2e29518a0a35b8c828906b0476417ab71d6e3048e090490a56e3a44208f492756178032585ab70c3a32d6a0f6a619c69d18655b7e0e596dd90be1752b6dc59d279e176ab6cc4ed0ae2177a3b6c3a70ed9510ea2185d4a5874b0c9f581e8adaf3d2c9f58e76adab0e9cb0256d3841e467a88cc0752675441e88c91069baf0d346eb52fd8b4e4bf215dc24b057556b601895aca84f0ef4a1356d1874a597a756c59b1d59246e01c891aad9f18b4adf559587325652290c07b0a41536e12294da8fdf01a43f7522780e6489a75dc3971d7554a61cb952891b30efc46c4509878a142291dc13d247523561ee88d4aca306fc16b9651209d5b36568853519cd5b2e00f8132ad930e740e756c78b6a16dc2d88c10ad8b18e41ff56c3876e39dab60c0792711578606495e0ad7f005c00680b8ad7b199c30956bbac2207729a6c47726995ae61908524ad6f092c11e9258a80f501c3f956b586f60dc417256b3803e004405e56b188b6429ab57c5ad0ee55ab621f83e507f6184ab55c09f071d4d2e1d4934a97ff07045ff46b98c6e1ae2b54c5ad25ba026475453c38c664f0c35c56a78c5a18c417256a58e8e36da417c3c7079220ba5b6c58d0b12161c5b656a3981614c46074eb7873a3adab1bc2f718ad0a9e099951a854b0a9415355b78bf656da153c387054e58da596c0af165956ae2fb95aaad43162c2c6858916ed305660a919889c3003c00680d689bb138426e53fb8f6e3ae28e5d19904c6472a9a6c63527f5493615282eaa43f43c48e280e5214141a68349213214e038c81c521381ca039c805520b8fb607a2834d0f7210603a480b4b2f816202b4597504f85a64d32823d04f241641a411f824b208d482e827824d0486411a834d049048a482a827d04f20d208ec1239046a0d3493411e9068a09f487c9098241209d5a7eafe8b190a622c5ab4ec2a5022e0402b4dc3a9037e557e967955f071d5a6630185f70e655a56552853718155a4657d85371b650c0e1dd8302ac8b162c2c485871bb956c616895b0abfb14d429b8e16abef14d46db53f3802e4fcaafac019001a04e2ae5c60f0bfa1ce2acfc3b9076e305aa93cec72a4e4d1aac4c3a52adb0cbc1ed5531a962551c9d1847c818f15bcaf580c6a9ff0a7cb4554fba74653d40eb45138246077a241ce530a26120aa57c63b0e690dfe019837ea253169c0ee457dacf615f4309512780e605ba641c01f0022320a0b6d31502d941de89386ef22510c7618e9076a89f01aca5780d88d8b003c3625429801e003406c54258086023a98ac01f0032035a38ad2c90e2a160a2bec57d0046035a88cd645049a4c52883d1072232092cb22510da21a441c11f9118a54753dcaa3876a95f30ef4199829f15f141de07e871705592e0e1de8af891af16fc066956c8eef0efc3a3877711ae0c0a529c39914a52c86ab281152d2255fa584c20f18b1294e2c994fe8ffb06e40dd8b348ff716ac08f96948faf0954acf418f831e55840f240a9815238fa379c20f010e0d0437947c9867a36f23cbc23f20ed19b61df8776857f032473d42a1878650a2133c1051705094698e8494828353d4afe413faab20f6a055d4f72a8e1db2054c2030fae356c3e493470d22080c76394f70e3216b43ae82cf074a32140df8e3719da0e5c1078297079202a46c6829f06660afc40d880504d2099c05382530542077a054c3a505de53ac137820f072e))))) (q (q (q (ReplayFast.packedGroup 6 0x142c28c8675081352b431d86450a160bdc3af875d0f8e3eec7d38f0300761ccc26383f510764d3c466887f2e2e3c9c27c8067081123367c78245086a39c23e3c24d04863d3431d875f0eba10d474986cd8e66150cb8b45199f7219d412685188a170bdc9fc86cd295e142c7fb90090c8a5be47258fa3119a22943e3970d0ce619743749002919b392c7d180690c8a1b749a7840909f2179417793e70f8f091428cc4351d1d142e17b8f7f0d9a52bc9fc8519119a1f1c2858f108f8f3f0c7258f9b00d2194c2b6857b0206134c78284f510761b749a787c7244a4d9432e84f91fea179417782290d92389a466ce4b0dc252bc32296f9119a3e442858e871e01392e3af8665062e1d32466c6e1295e5be4322875f0a161c9491284f90e96179432e82ef1e2e4f9c1228e4a8e4b5be432293c88a331b34a5793f90ec21d7c2b6857b0a1613d439286451ca21d2c3a684f90a320bbc18b8efd00d2233491286d7109a09bcb914efd9f223c047928f0500ce5192728d3f90a1615b42bd94af09ea1c94332865d1ca23e447808fa109a63bf2728c65d295e4fe4285856d0af613d439296f90c8a233417785e509f2394491248cda95e3c5c03496f90c8a23349ea8e51909622b47284f17adf2191436e88a51ca319bc37786e92e79233603486cd295e5be432293e7045209144668e4b8cde229c9798c551e0a50b262ac4351cb923363618e8b0dde5cea392cfc31e223c14269883b0dba4d3c3e3863f0cca19747cd8ff500d248949b284f90e4a17923e3c75f0e961d3427c8317244a3e6a366c2f727f210043af85750ada15ec7f48fc11fe21914a5784ed1fde1b343e38f0d292a17dc3a593750e991f1e200875f0af615d44668f9700d23c14269883b0dba4d3c9b2922509f24db42f28fed0e4b0bbc11486c90d86388a38fc8cd1f2d1b363708fc11fd2186c2b6857b08821e442768fef0c9e3a1c786464f80860b5c0d2850784f204da17bd3f908020bdc37086cd0a0e3fa462a84408a0f1b3417b86e10c9e4fe41ef94af086a1c942838e851d1e186c33788a7114a4bcc9a78f051146397473094950352527c263871e8a0f1b34283850b85ae53d2283c2f70d9a1c94a5784b50c9e4fe42b6857b09ea141c7fb8f111e0a20ec9a788a32b663ccc27c81a30aa5141e019805d295e0cbc32784970eae186c7fe88a7114a22b4979934f06564fc41f988a32b664f542c784470a16141c78b94a71ca23c14725882d0f8e064a728c7571ca23c6c4168109112617541018c489e2f091478b8f051e763e8c3ca831500f21984a2d85f72372400c9d58ffe9e2f091477d8f010f2a0c5403c866128b617dc8dc8f171e264eaea5e828528025c0c74b4725886a52bc25a86e10c9e4fe47e18e752df219bc452934f114656cc79584f9034642e4a5793f91f865be432786e10cde22949a788a31e56068c21a8e752b6613e436e88a711763f2c38584b50ada15ec39282af275613d42a953ab834652542fb879506aa3e44177824527cd3ff6370866e9d0f44bc782471f8c3617dc31b87950e3e3a3c7ff8fa327e24b847c4471f8c361c2c33788a725e622ecb8783f507de1c7cb8d8e869d07229c3f948c59fd652f474146cd85ee1b8432793f908025bfc3668fe91f5a186c462866f1f2e229c45292f3269e228c7978079088250940cc8f0d1e0a3b067f78e4d8c765cb2366c6cd18bb4fe47b546cdadfe0bdc370864f0c3631747268ec10cde229c45292f3269e22d44518f27086a39c4019824528b61bfc9a48f8f1f663edc22d86cd1d5609bcb724ec1849a10d47324e4d9c9a093421a86ff2e6139363ba86ff1f6d3176370864f092e1d5c9df88a7114a4bcc36e934f11463b0472684351ce200ccad98f6d2e1e4d2428585070b1e111c41688930baa3ff43a393e718b93ff625a8c889d83324c32786e1277e22949a788a30c36231445392f318bb1dd43ae84b5086a4eac62e829328b61bfc7fe8f371f423a2cb7297031d81317662c877b18b95bfe17b93f91f825bfc3ba86ff1f915bfe7e18fa719260934a16c4351ce94ffe7c888c51f4d4cce36e88a52de9231603488c498ab010c7e0861b0c9e15b42bd879109da3fbc33788a7114a4bcc9a78f0511463c3479782d72dfd0bde99993f90eba4ffc7e18fe91fea516c7f994411f3610d4742972505ee52bca168ff685ef3e6c39f8381070e3ec4192824105ee3152b92c4351d0a00cc31097250d321d941f98ff7107652bc36e93f71f615c9621a8e850eba39243bf80a90aa22c9c0438c90a7ff4ccc9ff8fed1f925c94b9ed45b1ff95c9630d864f07021bbc33788a7114a4bcc9a788a31e6e10d474595b300665c0c27c83f31d82113c02484b7053602f49d180bf0aa254f41a393f2a8831d84a2053ff8c9e1d8436d92d70daa09bc33093ff114a5c947c8861b0cde1bbca2d8f9cae4b193cb9b866f27261bbc12297252e77516c21a8feaa7ff4ffcb9bc61b0c2e5c9a9ffd34f11461b7432793ff00d223147298229244a1d1cb9b8043086a3cbc98d8facae6f15fc2b6875d1cea39c4a2d94bd295e3a1c2408e552b42116c6fb53ff9f2e3e4421a8e6d28b652f47ce8ea70dde44bcb815333a6664ffaa4ac04d29295cbe7d9824d1d0d4ffe9fc93ff0eea1b9472253ffa8b63fca9fcc4332e5e18c42b6857b28b61c149a8867f0cae) (ReplayFast.packedGroup 6 0x1d742bd84f51fca134c6338c7b12ee1a64309867b18ed1a4e20482e70076040c11397290ada1d742bd86930c7613d438f86450e863f942698c7b18c21a649f14743829e4b84444471f9fc23fdc22a84d318c11a4e204862105ce00ec113972907be1d843af875d040a1c7c62e8fe108aa31a44b9897118d60fcc63286930c2620ec373863f0dba3fd43c7935d0cba3e6c7fd874327cd317638f8409044e5ca462e84550de2319262ec4090c42089ca5e8eb518ba14e238fc6e108120b9c01d82272e5252f438f850b1fc11c7e31086450ce6229c979814f0a723ad2204c2e7044e5ca43b0875f0eba08142048fe30c6e1ac437085191fc219149f184c709a61ccc7f245198ec21d7c36644099c32393470c822708021024335843a88130b9c0818e192d0e089cb9484010812146426989770876394438f4e1985ce089cb948e191c96393c204851909a625dc728871f1fe539463b0875f0eba08140a486371d7a184c33d86b08813115c63084d31ffe10247a08ff69c9f0b9c70c8e4b22f65bd4b8e85189c971d7c3ae97009c33089cb948c671c3212646384e198a96321262ed2f3114e5bd2444c6450de24efa28ccfff02923b12285c45518cd0bfe3b28c6885cf0b9c11397290a160bfc43a8eb5009a540428c8fe28d9b19ec3664875844e1004a5e8631087d0bfe28582e7009a089cb9482ff1d6a212610a8757a752048405f42ff8a16089c173879b1fc6116c17f4539806e5692285c2e705fe115422b85390a151c7e31894bd1d7d14e60268631297a14e2366c9810c2514e6a808ebe8a17089cb948401087610fc0d38457009a023c02a806b27523af474b848727951026801848518bd0bfe11382f885cf089c78582e705f35ca463342e788aa115c78981491d3d089e113852f1c9a317432282f9044e14bc9fc84012df210247e58675114a4d3c8a78f2b05ce134478382ff08810b9e7e5852f0af615b42768379070e110402182ff1e0e4c6c1738fa68813317417c82270612191420484cd099e3a3c78d82ff26863cec452934f229d1026113852f0af615b427682f918f10b9e17382b918890be6113852f27f2100422082270a5e39349fc82f91ed50bfe036819928490be6113852f0af615b427680430c8a5be417c8fcb05fe453c79d931b05f2089c322852f0af615b427696f91f960bfc8a78f3b00863ee41218fa30642517c91f853920050bfe423884b25e622b47948f1b0c9e3ee41218fa328b6517c7ff87f320050be6113852f0af615b427684010aea0be417f8409027a140c293871f044e19148a7884b115a15ec20085750a5e04f4293875f07020e1c19187550cba142c1218fb70fe6516c7d9450b9f1e3e4426682f688130bfc17c82272df214bc2bd856d09da10247a682431ea110263228043044e1d8428586cd0812193c77d945525e6229c33787f30dc24b6c79b46cd80864c6a285d31b1e550bfe17c96f9044e14bc2bd856d09da0bfc28584cd09a23f3c7958f0727fe067ca4f450b85f20bfc2ba8401044e14bc2bd85250ada13b4021850b2e664c6c79f450b8aea1004297857b0a4a15b427687571c2e090c2808fa485ff089c297857b0c8a15b4276914f1092222417f84cd10e90bfe7e78f910e160bfcb7842f9844e5be4322852f0af615b4276850b0d9a453c424888910ea13342688fcf1e0e1c2cb7882ef05f2588c7d385f7292921d62818575080214bc2bd85251c2d1b362ba8401044e14bc2bd856d09da5be4285852500861b3498d8f3f0a021c7e3ae8e331c2e1c7426684d11aae0b5c78346cd8aea1004113852f0af615b427696f90a161494a2d945f0e3e5ce442588ad0fe61b323abc575080214bc2bd85251f765cd47d3471f844e14bc2ba84010af614942b684ed0086517c91f85390d9b401cb9a8fc88a73010c1bc8387280214e40cc82e7042914e61c08387064e3b3414293cc8a17191411386650642142c8a7945f046a3cdca008ecc8a1715ec2008575044e14bc190852728961914424884b264622b433785390d9a5c9c266850a8d9b191437186cd099a517c7e446cd85ee3d4229cc32108121b8ca2f8f368a17140c70c877f0a711026a2d8f3485ef061443d422785ee142c2048c5d0d9a3f047d68ff1044e09341218e811f2e1994a2d945f046a3fac7f694071dcd089e7d68ff11c9e186432284010ebe1d5c2ba857b287e229c45288ad25e61b749a7832b1e0a21d47868e810e3e01a404b8227244a3cbc62ac2ef09f23022366c6cd0eba324c648887f8ef61de464284b519151b3621a840918ba1864322850b0eba516cb9787650dde19bc72188a7114a12c4979934f1be61b347388e75048639b4227845b1caa3c74b088e5925a2500474546cd8812317430c850b049a09147d38f8f00665c0c1f98eab089e3c74b088edb25a250047db44818dfe5102204c50b05ee4fe42048fe91f623fdc7fd84810d9a3e6c12084351d091b363ae863b0ebe1b32240c40927f23fdc31d945b1fe63f0c2bf856d297a3af4240851988b6319a204d7370a32229c45692f306563b042048f7690eb191401993f12e3e56cc7b683f3097216e4223858f10e9102628594ad081221fc7d38f07086a39d4466c05d005e23160c3808890ff52b431d875f0eba1ccc26383f52e1e00ec62a47c78afe15d42b6857b28b6231228ccec10c8a)) (q (ReplayFast.packedGroup 6 0x1f1a1f8c0332692113c126818d28aa3e0ca53805707e23b14b848ef487e3081431d94ad07e117a67d38fad1f725154a568f028a330a3c168869507161b8c3208693029a3a0c97985190bd23e9c9f48fac8bd31d74126876519211466147841b0d2905361688617029a39d416886170d224bcc45d85391caa52f49d1863b0a320abc74784cd2b4217a21c5c6950d26190416886e30c2e1a5c45388a525e61b74a5785ed071639d474785391e0a3954b778e5c871752bc97982d10c2e0e2c79c8f911f4614e47828ea72dde3c021c5c2d10d7a4bcc1c594af0c82185c36586f703fe091402d8e53287a0bbc35c46f79f223b5c29c807726fa3a9a1c5c61707160e0413782911ca63e4429c80331d4e5c2c9a446cb8c2e3e8c36586cd84de394a365cfcb1dea14e403b937d1d891ae613786410d0638ec97986170d721c2c4bf88a08d733f3c77b853900ee4df4764469785a2185c3374695844e3d7a349c2d10c2e089c20f8fbd086a3f4c3f988a725e622ec29c94551d623c24a5693a31fb20abc26687650bd119869798e828bdb15d42bd8667283601f49788317260e106c294451988363a021f8c8b11e010de629682e7a5c24d0a168d45b1edd0a3e7df82271fa2578c7f0861b2e520de43ae8387040a0a3c75a84031fc6116c29c92f3114e0b447f2863b295a0b9c78794f7116231a461395ef1f2a1a6c7c48e7c85a33efc3ae845b0eca37ca147c2271fa2578c7f08fbf2e52052402493a31fc60864157863b1fca0a3c16b8f0b09a63c14168883f117a17a417fc6990d363312147c2271fa2578c7f08049043218ec7f285f702923f8c7df861b07ba5ca43ae828f05fe32443af83f12e223f9a1f8cf810e16190c4528345868a309c4b286950f1d0d1634b869f12e21e3a17fcfe51f7e15b43ae857b1fba13b42668c6118561a7c63d42d18c363c1479092f30bda0532147c04904324e8c1bc83871f560b4412687571cf9089e14782271ec50b9e31d82191e1e010c7d5824d1cf90a3e3b083f1051e195437e86d4851f0fc41a2828f08aa115c17386e1044e5ca42018ff31d7e52f4b84863b1dda1c9403142e7844e5ca428c8ebf25ae52f2147c3f1068a089cb94828f05ce14647f982ff0a170a3436d42ffa8823e6c3108eeb25ae5064a5e88471d7a4bcc29c42e7851e0fc411384010ec21d7c1bc875d070e10ec21f804305fe0a34173806b0dae023c2fb854f034e56c410d42ff844e0a3cb9486f507e24b5c6e694bd090e1a4c74b428f844e5ca420182ff0dc20fc41a2828f044e5ca420087610cc2142c35c86cb2e123a9c12282431caa0b9c75546cb87160e0476b8e9704863b6c9d19651017d1ae630d86452792018a285c75d1fe63af402494bd0e9e18ec7758ff7090e1d946e842ff8dc20fc41a2828f044e10043b080e50a1619843498ff31dd63e6c3108539051a01a441d934f244a13e436f865d1ff6228c9f08f331fd20bfc7cd8381070e3ec419282411d0a0684a23469388120d12330c2870cc21b7a285c2272e52100a204c64522e90fc67b98227068a5ca424283f10a16102428c8ff30dd637341139729068a10041f884850a16102428c843f0ada115c75f80492752085495f80be8a331d843ae967e8a17089cb948403044e5ca41a2870707e312143b0875f040a18c43498631090a1d843af875d0cb619ec35884091f3a4d9442392f3297a3afc01b845707e20fcc26386250e663ffa204c4550dce37321a2c2272e521d843af875d040a3efc1a28fc30c6210247e286b10dee3f242428a2b0a1510261a28fc3044e3efc3b084090dc21b9cadd8fc88813089c7df85191f9212142044519868a3f0c31882271f7e5ca43b0875f040a195430985191d5e116437e8a0a8a330d14a498fc288130d147e18631044e3efcb9487610ebe081428c845908111a4e51586128a3337344ff850b8cf6184a204d4bd1d5d0d161138fbf2e5219141a28edf00c6212c45684030a3e3f12201c7610eba1ae21a2c28f0aea0d147d3824d048639d47c8806b050a50949e6889f01b90d16335822708020bfe21f82e7808622e40d5843a85731b7c7e4406380c6121c9ea428f85ce0ae4757828f1e0e01341139729109221d215cc2e7051e3c1ca568fcb009a089c7df97290eba54047e2845905fd0a3e11382e72e521d843ae828f0d723f12147c2e708123f0c32282271f7e100421d843f0a1617dc31d828f1f9e0ae4b868f9085733f2c7e186170de219cc45588250206512cb8c96232b323cac17782b902fa0d12147c2e70c763f2c2fb84091f86185c32282271f7e1bc433988a5269e040cb9483790eba0e1c451851908063cac7c8828f0f2a3b7c1689599090e0ae4621450b8812089c1738fc30c2e19147df86f10ce62294b9487610ebe1d742858fcf080614647c8898126b914669a786dd07be07fc9f392250e8a1d1c3c78c950d2a31aa201c6170c8a3efc3788673114a22d445383df1f92121434186cb080625d43e2450b85ce10247e18617044e3efc3b0875f040a260430986650cba3e444418fc8881318c411382e71f7e1d843af82050a3210243738fc90caa598c30944098d9a322a173c2272e52102428586930c62102431082e70076040c1139729040a1c7cb8384c72d0e0fd4a5788431f561eb43a184391cf91d0e02e88c48e3f040c3b0875f0ada) (q (ReplayFast.packedGroup 6 0x162448842bf87820afa4b9d2ad2bc125c606489b292bb5b542d683ad12b925962d683ad12c7581475448258b5220924aec0231d5124b612a80d12a99242e24d952c918b116c89e47bb8f760af2460c5c1037612e48d896c2917b0eb40ef48b18b4a13ba455c75d037e16b496448a185460d1c444c3c70645125624a885b0f9d21feb19921890eb041cb6f484994f21df4539482587d20f94ab846b18f8e1ac2373c5770bbd0fae2cf875d07d20fac37347c5a08242bc07190fe8e93032c87f4509888e127428446b18d6217f43a1c6050cfd1b562e285248d631f1441283e707ca110421d84af10ea299c30585fd0d62125c0408605003a008c3a185a10bbe1b5434a85af0b8e036442487790e911d0e30585fd0d62005401180bb10fe27744f98743121521fe3c38a13125a02bc85686ef215521d6412887514cd1b9e0e086e690eb20941f283e70876167c24b844101021f1434a85df0b5e171c424878113dd21264fc94a112c520961f383e5096a10ea411c0cd21051f163e287c7896a178a3e2c7c50b8e177c2cf87578eae29ca3e2c7450c1617f43e286b51d951f16011801d0e8a0364b31860b0bfa1ac43a4875794ce1de453c474994fa25745348a2f0d7e032c83b4745895e178a3a1c0af0d3242b2399c4f522d51c962e285268e3f0f2ca5b471b8b8e1c2e2d085de8def167c9d846e78b8e160a365c56725411af630586050bfa183c35e8a4f14ba1de453046bd8d7a1dfc3bd8a688d7b29b43c28a7c8d7311d496e440ba7a2102a34bc8fd015e264a34aca2514661e044f04693803a5672330c6bf23e5197e2ce95908c9f032cae3464994b2152c51f463b8fa621b426b445988b2476a2fac5b3145517c65078499145517b675292c887ef1214201431189a60fda186c311061917a62fb86010d69179e0848105168515ee6228b3d020e2ab229cc0590062060412380888a330e9474d45158c4214e227ac4f522ce14148f544f58a0614048b9445b88b644dc266914088b7134426791dc880752ec95543f1807a0fd21a2c59f2ded0be6649877b19210b46647877b19190ae63a38c92851f4a7471b414f8942373a0a6c18d10450016a588205029a125cb94800501021a54af1814f051e0024333941b00fa22c417786150c764b441429307088a13e428a854905720b440738ede85a31154b5e883b25e6230445382d105f2400c2448ef485f30be424490070c864f7217cc7f31de10b4662f808715fd0ae67e18ff71fea3bac7fd83dd006611541f986830c921224385932b13f617d2147c28f0d2a578c002814d092e5ca407380e91dd65c2475e428f829e00140a684972e521d843788617051e3e441228f890716229413786dd05a2116475794bd2e1217dc76f8f3905710b460a6849705f10a3e0a6814f0de21a5400284972e521154b5e92f3114e3e24147824d1f1e52bc28f86431f4a5c4c1a2428f800a053c0a686f10bce5af2113c6eb0cdd001600282272bc650ac73c4005844e3d7c002814f829a125cb9484031edd001616880051ed63d640a68071092e5ca42b6857b040a11540a788b10c76108c27692d120060a3c7f6438d88b65bea0a7cf73029a11543788617029e3d321a2cfa30ada1d742bd84ed1f2e13343b28ddc829f053424b97290c8e053c1218c66829f08143af876107ce197c309863b029e44bc9a4414f8076108c89783ef098e053c2668f1b0c9e17a20a7cfad0c9e3c32002c2d107ce053424b97290ec21d7c1028e851d1639d430b86f10cbe0f7422a86130c763a3c1f88e55071a147c45388a525e622ec460814f2df63c141f780051d02397438d85f109ea39b49d182af05ae1c847388243068913d632f941b00fa0bbc98384f90a2a1d24749438d871a3a121f8c6f10c2e4ddc97988a70cde0e363238e6d070f01f496842d1829a0b447428e750c820e1c72a845b26ed0e1e0a68e7508aa125cb9497091cb212246e742d19eb20534a71863b05a21904211838d029a0fc427a857b0ada13b402184972e520e1c979937728aa3b1478d82152752193c7a780be89eb1984b7d43f1829a115432086171fde0fc41f7845ba5e60e321f8c45507ba190430b86e70d061fcc45392f30e3600140a7438d914e147a168c043043218ec2118ff7029a3f0c22a84972e5215b42bd8fe909da0a3e2668dda829b089c147814d05a20e347ea841f1d090e36af184371cf10b460a6828f05a2089c3b0875f0ada1d742bd8205071a3ef47ea83dd0c4218c41f89497295e3c2427a8fd91e0a134c41d845b0c261d94521445b8c7e195432b865b1fae3f6c7c986830e1607fc3c743f1844e0e041c38fa907e2195c32d8fdb1f260c94120963687e3089c7d4863105a21d843af82050c260fc431882271f7a5caca5e897308b63ac21f8c631044e09047c99303297a3b840718eb0871b0534af18f6a829b0534147838d07e112060368b1287e3089c7af841f2e423a2a1c6c14d051e0b44113875d071a3f5c1f88519295e3f6437f8765191a09142408f928a33089c7d4824d1fae1bfc3ae8c8f10fe32321f8c6ef05a10e360a6828f2e423dca1c5c24500b619c20a6c28f07161a54349864105a21b8c0a68e8325e6146420d82d10c2e089c10285e9049a19cc45288ad0dba0cac1f88fcb0c7622c41c693f71f210fc630b80330a724d241f88fef0c76) (ReplayFast.packedGroup 6 0x1f6e02694028f7320f4a5f475791520c9c8dc475580620164044474d81ee06640208d8a8e871cdc9c684ee8ce300147a3406184ea018433846bd9936032c5d646b98d721af469686bf1a611af636486c31c611ae67038d1d0d82380a358c75f0d2b195c3a5460b897a150427641cb820e072a302c20f04d117b68b1903502f644d22f3cab718960cfc62d457b8bce15ea1f5c01127690f9e6fa87831b4103063879668803b0d24a1b4015802a007452c40278a1a478a00ecc5d0c09005600e8014804721b4429401d8aa21ac200ac0c1002a318452c40158d620304013801d002a008c30583eb07ce175c2e280d902de264c4a58695131620948b490e5017a039484a43e78c16167c3ae86b10bda0f9c00e88ab259217847ae8f710a9612bc96f86b9091a3b3a35cc027002a04cc01180bb122a286c4768b1313fd1a4e8f9869323c11a5e2738ec686ff091c1bf460f8ada15d42f0460b818223f2302c0c113dd17f6af8965e8beb021c077440d878e18121f2c347266907e68df920704ea440a060c5fd018224a2070c40d0ba903062fe80e10d7a07e4b6a83e5074e182c0708a590182125c2fe86bd07ca07e4b6a89750bea175444a87b727ea238c34b89dd10ea240c44689968beb17d452c460b94b223c429b8a3f1bba1694ab94605868e52422fec6bd0b5a25741d280c10c1617f497a86b90d6917c61e28e768bb3021c73d43e9821a0e3a1f2c3e51d8600542fe82190c0a007430783e9018a51c4abf88410eaa21244c091ab237e08ec11e91d1263641121f4c3e51d8600542fe82190182181430783e90e9617642f88849235646fc4c0823d047e411421b92028be30d2c0ac83288bb3181400e969710810fa67618605003a183c01180db2afe1d54424910287cb038452c83e907ca2d0a1f4c0e114b207e45a182930f72283c4d38a79137225642da8f8c87cb3b541d280c1002a008c96e85ad0ac602f423a95cb0ee507e60708a5914ce1dfc53c40c183f2030430285fd07ce0f942ec83e90b560e949508a4f034e19fc21f41f98be203040708a5903f2299a349c48d21ed17c63708a608bb3038452c80c103f35b545a140c18bfa00542f880c10432467a060c6930c1617f40fc86b50be217b400a80230bb24d1c0608743252a4a3c86a86e91416268405989228e8707e42f886930e861bbc53347438bda4a443a186e513411d0e00a802304c602f486945d983f21762349c5fd0e8607e62f8860507ce007400a860f07ca1af41d381f9087610fc04794eb0356069c0d0874d143907e630595dd0be21af4349801d2aaa1db42d295cb05264cec3ab852f01c2296400e80230fb60f2c0fc47db92ea27843ed85d48eaf008c00e829301b61af434983a70be217b41f3801507ca10f4047834d2cbe1d5c93a92691222445a3abc0150bfa08648cf802301820f9c50789a7130228ac058823b13651af60708b4314b11a4e0708dd114b117c607085f114b1176635e80e18d6203842ec85a10b3e166c00e80230eae0a4c06d8551145624a451f8919126508e611c86f50dd24a5a11cd2930dda4a6a070c6b113ae17144bd8693068a0fac11c80e1068e152cae540e18c0a183c3a585ed07ce21248fa91eb240e038437684850526289211cc9d70b8a1a4c1d383eb0c0a183c1ed83c9078e1d5442480e1804e00740bb86050472008c07085ed07ce45cc8f5920722063d848df49d78bc225ee3498ecb0eba1ac42f685d72592031c38184331ee23da4374897a8d271d5c25a8a2b0d26264e48c85ed07ce478487a89718912479a499c3e7098e23c4083966122711a4e7398692923317b448c8487090a43fa48cd0f70bda12348f94911891a25c44a5484993ae29e43a38a488bdb182c3029663188617b43b188488bdb17b4539465f879e07da2f6c5ed2cc61bec9a345ed988a2964b3185ed09661bec32f4849922221244fc49118efa27ba47ec84913dd17b6b3185ed0c16181462145ed988a296435885ed11fa24442c9854b140923f62f68c4514b21ac42cb858f0a962462324d435258917b64f78c4514b2005401180bb0c9223f42f68a19015e24ca47eca0f093a28aa324c8fd188a2964358855111e231144c98a0f072a397c3e787d310da1922228c4b9020e1142324c1b90eb62964358852f0a8a192452481070b7612e4228c4511059264e488849d122923f601180150176311452c85ed11fa2444056899291fb02bc05888fc8bdb1ac485385d90bae3a842f64c45988a31826eeca0f1252269c7c28a2a9ba331844ae8b429b9b4abcb614c7b815e319629b887498c327bc62ec78314f1311630586050dbe0a4cb314c4385261b7a615c34d2cbd2d0e53c877b14e52cf622b845521592c4e0578aad820e423a53ec5b30ba929b676384e72ac9298630285fd07ce007400a83e514c129a68ea96b123e1298633f940a94bb0f04359d2cd03d50fa630585fd07d20f94b03847b08fa16a43594a4f8c0a17f41f383e50cfe10ea521c58d13b928ce151951a945f45142ea4a1d87ce0f948f09169238a47548fa913b01e605f49dc49c590a23d9a4c5ca1d028a23b23edc7db1456256439689b8920727144c58eb91205284e2c688c693f708f48cf49f38d5a4d1a4f0c5b30b6e252a4eec5d510be56524d9d0bb210a42f424686ff218125fe3ed85d492ef0d1c1ed49758b1a)))) (q (q (ReplayFast.packedGroup 6 0x111ca4c46a18d420cd419888e88d43239419c89be875f06fc3ae83ad259d0b8e4898939019626c215bd67b0bfe004c308820b040a008417187352aca02e484e90a12106423c15b83ae8c3f29bc3be8a74875f24ec06489ac82b32624470810511f502160ac82070026006c1028021010a259c1d7832f0c3e02e484e909f047a29248058937132a023a30fc159010a0ebc19789670026082400d8021144a292414a8937079a2654470808f010e0d647328914875f259c10380130412006c102802107ee02e405e85ab0c3e3d4460a921911d60ebca468431104a0a5414d8479079a1bf499082908c3f004c01080b9017a259c103801b040a58cc30f88c3131e48c419e8988875f06fc1d74085810a25f230fc3c72a7902160428159040e004c105820500420fdc05c80bd037e16ac30f83c7074a51cc19192cf090258cc7a8461f8026008405e82070036082c102829505360f349c5861f233258cc4618e6b02c212c406c80948c3f004c01080b9017a16ac103801b040a083c30f963311864afc4e7461f840e004c104801b040a00847a88c1524322454a4688c3034247142f191c70ba627221fbc207040a427484f823b214102160ac8207040a0214752909d213e3a844be823f047a299c14d90ab2016109421884370e021bf485290a3214e42b41fb90ae810b25f400980210172260c1d483ad03a6289405e844f128e17fc00d8611040a0bbc14d8a2b2266021481888c30356468439a91a926ce134451d4085840a081c8cb86e10bfe1844042824523461c0437e8735234a469c8d4861f0eca1934341822911661a82515c013004202e44c183a9041e273a4c1c013004202e451280bd0b5606fc30385ff040e006c308820b040a4a844c18295079a192c7a38f4d047a39940d288c2930728940df89470c0e17fc308820b12de25a41e6864b0eba260a512c1bf040e004c104801b04160814512494782b2081c00982090036082c102802104de251c05c81bf284628961e383a506960e3c0478f471e9a399411e897c928f3a947508a67052905660ac897c9227032406689469203183430386df2cf6244c480892f2caa23fa50eca270d7e298a4c1c9850efa260a500c14521c927ee8148185830a40ea4e1c6ad25ba2432483c703233d240647a80cb1225237e1b8832282b328fc0ac43af878e0e94967415994b2181c103861104160ebcac383cf11d6056446f48eb840e004c00d820b040a293a1d7ca59145602b405880a7040e081446f834906960a5414d83cd075e287407488eb0e0a1c0cb7691ff04c6468a475c207040a1cee4fd91b2875f08241058205034a06ac39d84b128ce0ebc480820f11d63d1c1c748eb9d66542239dc5ff00261844102890d138655d496e820f0e7628041ff845b23410ebe00d82050962519c1d789010d5a16a4107847f233e4c84a0e48df8162004c00d808f120e0d641e383d911be021c7328e63259d237e05388df25de23aa50ec207040a30e481887012251241e05680a7068e289450e890694b3004c00d8a59126e28ac4ca808f11c2021c7328e6314ce263c512835894cf0f1c530c3d9259d26561a4834b1312263c1db839107aa20cc95693691329296610380130036082c1028a49149f4864735808e94930f3cac38607040e18441058a4902b305643a5832c9493070430382070026006c102808f11c2021c7328c39259e0f6414d87050dfa4c1c4ca90392082121481b4a3f840e004c00d820b040a0cbcb19808f1cd6006c10282072c66029c0108a3f003608141039633004208ec12491b7086e46cc07280d921dd28fe8cb8243234610dc8cf80d9283928ae0538207003608140108c15243210dc06c921e944b0f4c0538925143b0ea496e94ed143a080a4d1c967015a23e246fc8df015a2382492c925015a268a50ec9eb0f1229ba182c29f0609126e24d9514943702c40578b50943328648169187030e44c250cca19204e06048aa4a1982fa05ec83243e98796171cb2596eb1dba07043ae83a71d960f6c9e983e8941f0a8ca924a0b87a24d0224ac4951cbd28169b484a12bf527fe09e81e48a1306ec28449e1874a1684a7689e1254127e6958964b11d927be10791a093c35bac4c08edc93bb02b43119580934f55e44d38e7693af0edc56f81e893730eac3b749b3828a363a4d3c86d0fbd268618a93cc932f023404580289327191430d866e90c712b443193d49317186c02d8245299e529a4c0c099008e00524bdd2b106e207724bad4b12bae11f24aec59f0b8e0eb495094ed08ce4d040fb8099002900e601c867327c6229c084923c87e318a426783f092b347d488180e72089252e07592a5039d24ce23e821d233d24a61fe80b708f5248e25c85b10a1d22160658447093a22123b9c5b72416175216fc04905be5132343c04b269a0ffc31c8772813b1a1c04e844c802b00549594519802a146248cc0152abd245600a969a92230054ad74903802a38720abc01502ad23f600a8b208ac300542b048f1802a563a325c0150c9523b600a8e9a91c700547cc4169802a05a2093c015024d22ae00a958c84db005413648a9802a566a43ac0152b15212600a930c8277005409d4613802a184a014c015005120f6323805b0c3a091c018883d287a212404483352892532a424c61d27b520f6323861d048e4d62412c7010535) (ReplayFast.packedGroup 6 0x46fa43dc261085247d21c5c431208a08f4018807300ee45cc8f594e5085a47f2130c25f240610c4822823d082e47ac13084f9244a21343fb8f1501d209bc9be90b284c3097c9018431208a08f4018841723d610b48fe94e522e609848a180f700b63dec7bf838b0f4e03a404490b302f225a4771938902e60f3c967438b84be480c2189045047a00c420b91eb085a47f4a7291730dba4d3c8ce92271e2a4d9404c817904de12148599207006a1b64902426184be480c2189045047a47f402d862f28721e9c9a79365090a31b4903425f90f642cc04c81bd240a1bc412f9045047e191c30e8673114a51ec20c91ea84bf21ec8598099037a4814378823f0c3a03147bc8f7d00623e241c588a7114a09bc3f486dd111e084c130825f29b6220c8f5807726f921ee43d80e9208921ee0228419085e22e48fe823f23d6125c43d91d1033e14ac27a85e30ba631f243dc23f0c8e29349209143033245ca3f9c65300d21d343f88847287a31549124407849a41121c6d45f240e19048e882492356575c90286e3071a10bc211843523be47ac8fa84851326229c45292f3269e101a1c6c249235652c411ad1fd23be08d48f58645071a46fca2f920710f6474412491ab2bae48143f988a7114a4bcc9a79455229e450c48e917290f7517c903864510f601048a1945510764d3c8a7940122e6440c14289a090f748fc98d8179034a45cc43d84cf22850e36322823f048646ac8e880430f224c6c9049173099a21ec0bf914305ae4af211ac41f23ea08d48df8647047e090c8d591d12bae1e44902838d241108d6038861b28be199c0049207046a09bc37586412206457c33784892166229c45288c325e622d4a2a86cf22861a0c0d2920523a2052412491aa92f31914b7a9445114a450c9a7896f923a453c8b9496d81d20dfc859896b9302450a4b4c1890306450c4c0917292cf1654223856492c70eb4b57495f86961792465c0331195257601994d492a30044006817285eb324c648877d18b5019603282f48e9312843a449438b462622491c531124524a62d589288397164c0e5431180760c4249ac24d2e3d24be2db8f8c923b010424043af875e25721f2c3c707c9182e2cd860a88db066ca4f409d88da0272159c3970565246601f9672920b1994ae4430b87760c2a3ebc3970fad0bd612182f491f34fccb1248d98b76236210fc21f24750a961c282a486bb0d74aad48e9873e4002470c3c3163d1b5e002948a8d430014827420b8416322a104c20904171dfc64942098416082435096d519151a862e785d1041216342c386a1168e0eb496e93472c0a11d463b8a6d23d91a86370829a8417162463342098b16324206cc89d06a9035e3bc8a7481770edcb4491768037008400d80bb01ae259447040d781b202ec06b86a081b3006c52a40d78176006c00980210172082410580d701b2129c4ec878314290366102909d040e427c85380d90e0a2a82105c9250d5a16a400d80bb04124bdc1028013004202e484e8ea3010a082c1a883f6841725bc47c896712da25acb7183950b1a0ecc14f89bf2bb5082600980210172081448e82031392266c056909d041e25e205dc01b0eba004c104820b00420e9c4c186d72daa0a4cb3d88ff0176035c7509083071e250c1eb83f712f225a4474893491ff5b541d385ad28f91b5e36b83af079226dc00d89830dae02a496e80a711fe263c06487e10f6a24bc07646d78dae1d74009802101720e9c1e492cf0c0e17fc10382051e863a844d1867f2ba91b5e00d80a913061b5c47fc95f0efe254236bc983120a183430386d72cf6263c06487dd21fe1edc47f9581133e1dfc4d5490593761dfc4da4901815e247a474c4a7123d2396250967691c31a840544749819a284a350c6a1135a279a350c78b0efe27d215bc905015a26320acc3991cbd03664bc896f0f06261200dc0210b3e006c1d68963135e27ac00d83ad075e53c41e488e9052d035e4c888e4804b0f34196401b81ae1d244708013004a081404282b70036246409886a106a6428489a8159015a472c05889c28037167c009801b00420dc497a87030bc2171c06c808f20d10ade3a4859f12020adc3b549018e92035c48089190bfe184439c854d1d5a178c00d802101b2081c10486ff05220a5248cc59f0eba004c104801b00420eac48c92f50aee1c0c2f049018b3e0dc497a82b78e0615442f140d78e9223842cf875d0026006c01083a72daa3b2c149834513061c0c06b85e10bc615dc96783d7120241a44c8808f034e0ada3a4c9cf2cba1d2453a495587ae43c23a4c01b004203645138955143a1d224e7c9cf130707043ae8982939f27ac4d7ca750f02298a497c4ab0942288248fc98f01924b3247fc8ff123e1b044974991815a02bc4c84943935e03244a146e7876e37322b7c56f0dcd26fe0dc8833106a209c3db825d2d9126f62a285e2936316dc8dd49ad8f0629aa473c0ad039122f62d688bc8d431a844de89d1067e239a4cac6c901a207b24c7c5b72bc1262625893c493070f2c1d392ce928f1c0c2f1493b840e006c012820b02de39fc0b949158b3a544a489d6ed187246dc11e91a2921b032cb0648fb8e8e2e0a475c5bd028a275a39ac1bb0b821cd2474c0130042581405e48e591f602c448648e18026008405c48b38b3e3a4425986ad2a451d962c785088e6b)) (q (ReplayFast.packedGroup 6 0x20fc8fe920901e61efc088421180a24114981887a806b014401a406580a241140049143030e05ec8e893e522e5014602890b32606440c21b80e523e90146981910300a2019421291ea80cb45cc02f802d23be50ac8d586290cb6588c1778009228610040328201887247f2032c4f511a9014601691df285646ac314806f0012450c21291eb118606848fe8f2910764d3ca008031a8be481a004c0090062411421c842523fa247427a40318062002432d802d23be10dc8228433083a47f48f584f500ba4f948e8805129ae482431695d2801301940048201086e4112100c02d23be4f948b9802f107e4c8c38284332d9e47f49048183099a14ea017c705005a477c21996cf23fa4fa49044009805a477c0329497235647d41009119267600248818055005e47aa100d1f5005a477c0329497235600f49f291730062411421c81a523fa10948f580672606440c2438405108e4bcc29692092d9e0b6c1498358806300c4100406580ca08448f5841d00690846032904523a2196c200821122324cecae18233220645cc44e818112b210cc0d9852b15ba2a7c0688b0684234c0c032910304222562028c24700a10846032904500ba474401691df086647f41088405108e213497987ad27d256b490494ad235508462468287240d019648e942b235645cc21b842523ea47ac033806504034c0c8814065805a477c017c487080a211c97992ab27de4812016c02d0716480a016c02d208a00bc48e802d208a10ac8fa806523d608048d58211109622b430e864504be46fca2f8227240d097e032802d208a10bc8fe84f522e6084442588ad109a1fdc10091ab23d600bc11f8097274e50bc8e882ef2412069416d8354842300b4822842f23fa01948f5864512de00ba100c06523d619140169045085e47f41089173229e212c456842b23ea147c1004211805a4114017804f090101960168419208900c607391f4805b00bc0169203006201463ed91aa806b4c0c4ac4031806200b4901842d23fa105c8f5842923ea00d48df823d29ca45cc073910300e6098201ac02d24064c0c447402d805e00b48df891b23d6191401a86792412014421391fd00ca46ac12582bb285e06340c188a523a245cc9a78079062a56f498c4065805e00d4028842723fa00b48df891b23d6191431e84d1292a52ac03c91d1098e0bdc8b9405180a247d201ac02d237e020401a84d100ea2562028c02d237e039c881807509a100d6017842708e611c48fe90b3240a01448d5824b006a05e40c1806522e501462378473084e0fec1fc802d237e0204017804f09a2525400c807903662324099402d805e191c122802d00a21ea43d387e9269e097c1fc8619084e104c239847123fa47ac8599205229e08448b9846d2355186612f83fb005a00bc4c694952355097e028832b115a0914017867924121864a65405180b60914040802f00a246ac30e8031011205e412f8427082647f48f5818322e603dc0328679241250bc45287ef0dba4d3c0398e532c9a4f52032c0f7009e0fe4239846f11924cfa028c02d00a200ba016c245005e474441e91ab040a19ac01690b3043a52b4904861900ca45cc4c0898308e652ac77280be8cd7191c017832b115a50fca569208805b00b40748f8323ea109c8fe44d1805e013c7bd84d1049a092c8e886d72355134626892d1240d134648d91eb0c8a081c040866b005e013c7bd899123fa110c3cd91d10dae46ac4b490b309a245cc0c1914f26ae1d52268c207005e013c07b8ef9062a46e447884d092d326448fe802f08e619e4904942f057622944b4934f2802440a4c8c05d005e139421391f5278e03a430b90b3269a48123cdc02f031a0aec8d5863d297a1e6c8599205005a5c1248dc41323ea039c88182850011097e8fa825f12b1014631e9494805f246c8f5805123a200bc1c59203228610bc213904523ea09344668989865622b4a43491b882a00ba028c38b2406014445fc645070e47aa028c02f1ef622fc8df842f208a246c8d580510c7a1b5ca5e807509a242ca48dc02f117e46fc21790450716480c30e824b12364b449038415084e47ac8fa805d278d246e01780752206039c4c848bf917e012c8598989208a246c0174991884e47d245fc989208a00bc45f90b31237109c44148bfa96246ac1c59203047e2624822861d2286264490488bf123526461c59203005e18e427183ff08e626368fa825f13092626217802e89a3038c881402f805e52c48d5402f8716480c01791eb070e47f44c490452286187412584d1270646fa268c989005e47ac0048413050a25621c3c6470c8246fc1c39206805f450c8fe8989208a06241c59203005e191426891d1049a49049de91ab0c2e0806100920489a30e2c9018645228647f44c49045031200bc7bd898d23560144a4e92090c3213449de936b048a45cc8df80790dad26360c482ba931347f44c691ab083247ac1c592030c8a18748a1899123a2264c42588ad0cea19bc11f91bf28be481c375898893270e2c9018645008a453c98d917293230924920498d8c7a011410c4989885647d20f7c0db03de5aaa4c2c0e722050e2e1c584312089260e040895887170e2c447c0810852256243dd1032926038c859438b90f6003403a91bf0716500c8d5487b90f646ac2189045292642cc214888381d247d243dc87b2606) (q (ReplayFast.packedGroup 6 0x4d3c14293d51342019c8b9402f808600ba067c003019e480a048c003240602448df80cf848a08fc82295d72355024600192031ef63dfc067806528be46ac1259044808700b48ef80032406186c04891bf048a08fc12190452356474411a80430f2206ac2118435117248248f591f52206115403180e5108e42cc97993a306220b5c8a14091805a477c00192030c36033c04880352356092c822823500de517c0d588c3086a481c85991f50dc6457a048c0cf005a477c00192030c363dec04892d1240e190437186d7009242cc8978514819f000c90191d1071a101a048c00324063dec7bf8017001a01bc822824d23a2520c10a8219058e17dc2fc82830466096c18640658c6e540410b800f001a0b4c16382370506180412d830d237100e601691df0006480c30d80512e121d3ca5391ab008e00e48a1405180b601648df92f122e500d600188bf240500beaeb9204801300b48ef8003240608fc30d884b2999000e00491bf006a46ac001904500a2450c020802f034a22e4881802d23be10dc21291f523d6506442392f31e323cc422793a9216500be0289143006a46ac0019045001246fc01691df23a208ec01791fd084a47ac52687f322e5014600491bf006a46ac0019045005a477c02891d10476504c1004051801246fc01a91ab0006411401691df005e47f41f8883b269e10dc21291f523d650649129365220613e427a848500d6067c903931b04f2511c0b7828d001e0c4c0f8941e806b000ca159044805f000c21c9044800700248df802d23be0194001802f228600d4a5c91aa806b016c314823d0f7100be0018065005e474400491bf292e46ac37e94d1006a3d049024035847a00b48ef86290a5e016c0198f7b1efe482426693e912ba3cb441d884302f2060c13186dd0f3a45cc859821301ee011c1578131026e0a5c0e981d504de0a2c14084ed04460e3c25f82ef29bd000e032802f23a200248df805b005a477c01a920500060244a4b85ff0c5a46ac904823d099a4fa44ae8f2d1076060c13186dd22e642cc4c080508123481c01a92050d0600b48ef8621001246fc3268065005e474402d803303fe0f747bc8f7d0006525c8d5823d0122482426693e912ba3cb441d884303061b743c7879d044a50f4386821304e65a2c40f8304812300248df802f23a2000ca4b91ab047a481c01a92050d0600b48ef86210c9a016c0ff83dd0122180c384867f0f1e1c1441d92ab23e9024616d87270e72131c27488cb02f255541ac4003805e474401a9205005a477c3108009237e019402d91430f7208f48d580031e1e4822001c009237e019401691df006a48143109143297e016c3dc823d235620fc3df852f0e3213cca799493216600b48ef8065031203a48fa8705099e00bc8e882af000500d6032852f005e474400491bf005a477c01a823d2356525c0a4870129e6450c85982af05b2133c0c4920909e63c1441f87bf0007000c0568ac9069a0a6a01ac065005e474400491bf00b600b48ef80352356525c8a187b90c4a482416c94f2806b00248df92070c9a019401791d100b600b48ef80331ef63dfc31487b90e02450c01a91f5012242cc0719103083a4f4c8f594e522e6066c0398297053609bc14483d9044a0e3c3fa810d10964d8a048c701008e523423a82970e9e0f24a8580bc806b019400491bf00b600b48ef86290f72450c380864d006a574414b4065801246fc01691df23fa01948d5823d086647d40489207084247ac2428389080609bc9028701052d02468fe8009237e01948d5843323ea08f401691df0caa3d0437e8c6d240a17e4955842110761ef48f54065a3fa524c2198883216500be00491bf00b600b48ef80331ef23df4120802f235601943f887f525e60cac4258f83011247f40bc81870302450c8b980f7084253748f59209244a4d9431285b907e64fc4223858f09961922032c009237e090402d802d23be00cc032883b10864d3c3d68f83011247f40bc8181019e45cc21091eb244a13e49134065805e46ac01691df00ca47ac21091fd083a4fa48fa920929e60b848a188af2926115c8594065805e46ac00491bf0482016c01691df00663dec7bf889b1e2a4f9c8b9826f05de019442687ad1f06233404491fd228605e402680f729ba482431293f1098e04dc16682dd0122033e040843312b1024603981ef02d9019600491bf04824f9c1788f1504de226c01791ab244a4d9403292050db2481c36486c30e02323a032c5b900b600b48ef803303fe3de47be86212dce0fcc25c858f088e019444387a90f3e3e0c2884065888e16e48b98205005a477c1ee8f791efa12e41f6858f110e1e7c2888f292286019402684690122033c00a9102805f00248df824100b600b48ef80331ef23df4314837f228600bc3d487a725e61fa436e934f1e3235d43d582130b1e0ac415a803523ea10748f58f1527ce48949b2825505e612e42dc84470f85019625d80f51cdd01468df920703f2523a01ac02d23be3c6422780e92166011c3a78984805f00248df805b005a477c1bf914304820cbc01980811f0614e404491fd22e605e407b842123d610cc8fa895912da004c49d8d8b09f2211c9124009805a477c004914300a2411410891ab2606440c02b802f06fe4742017c0350e0a08448d5806500a24114004914327ca00bc21996cf22e6) (ReplayFast.packedGroup 6 0x1afc2df845588ba112e9c3848e87db08141f689310d7e2482203ca2d14621de451144038712255a1f6c3dd07be0f841028edd1256248406285950d32124c9c3845c871b029c97641eb87be0f842e0931f03d50e2653b8389080612bc506438987121f1c22785c307be0f841c683ed1452124443087e52b8d10161f183e10b2e02bca4c44038712178a1fbc75907c60f8441687cf1d2a249a1f8c4b52a550fbe51c812f13990fb60658a28871b0e3424e84a314110e364fe84a914450e2e2ce931081e7112c07943898aa223bc2a2852f148e29dc2de837f10f21f942f84387aa0e221a1bfc3e307be05142874379892e178a193c5c92a31065e0438341032d0c7e1d1936086230c4406680c918010c4669080cb17990bdeb0582f706131e243c18e4885ef582c17b8dc4860b021c0ca964301e10bde3bd8dc685e70a8ca5e82ea85e322642f342e787765502171c3e107c620a2170c3f90a9e168c09192fd00c6518c26084bf017602d4108867b08890b763538066806b00d419a83391a8900d6574833115f50086010803485b3356c70d871d1c790b4e2e381ef03ed0b360658e0e858f1cdc8e742b7875a5aa215ac25511a10ac62cb88c684e709549948ff911d109b683f928104824982130c5050a02461212fc257014908d611a9067047a487211ac23b04824132113c37b25a508968f3850123f1088e8c2918d0a024622009c013130108460098996840f004c4fc42058026278200ac01300290806009851883ff004cb5641f980261c520f8c013122107be009890282af004c0ab41d3802623f20b6c013120905a600985608277004c4784127802623b2088c01311c503d6009816881e7004c09340d7802622aa067c01304d902ee00988a8812f004c43a409180262122042c0130275019e00986128053004c0144065863e1dba031c9430af24c2a030c56703ed017e364892c80bb16a4b1f405b8b42177202cd56700b2497411e907c80b3092c11f905e80af1c049a34039872202ea01acb3d214500c619e8eb6804329a459e84588037166c25a873c802700d400d82930c1a181c2ff82070026184401080590afa25f404280310172015c01c82b728da261a01ccea100720f5c1fb4057810a081c49b893911ea015c49f4031806a006c02c86110bfe183414986070afa25f41d282e3040e081487790ed006208ec4aa405992fa006c1e581c10026008402c80b9124a00e202cc3cb0382081c00983a52da24b3c2ba86711e9a07dc11e931b1cc9015e0568221213d014625985e0803727ac00d861e806b00d453140399d4a29841fb403581ae006c53740338192420a018cecf1da64b3a017c4bd0a8214a2016d4b1009a13ca005d41b2d71002622b8f1927b2228a003c0f300be002a001c003240600bc00391f51312000c0168009000e111421f91f5208a039c88180770066016c8df8667006100ce001802d0012001c21f8445208a00d48e891df240624d48b98517006600bc8fa80e7220602240748179030e42cc49d896a806b000c0168009000e10fc8fa91df208a00cc0179203006a014445388ad25e60cac9a49377089e42cc254803912b10146001802d006a477c01793432405001e01691df005e000c901861b000e47ac32292e30012411400391eb00ba00bc01691df0066014404481790006480c18486450882186c7bc8f7d2e1e4d242c7867527962294223934f2b6613e425c85b9110e1e7c288813d028a051c85c85d7174e197c62b40518006480c00391eb0c8a00b48ef802f2b71001e0019203070e00b48ef802f0006480c30d9359083647f40019203005e00b48ef8009208a00cc1bc920900ae440c03b805900c242cc0038179031a060c0c491d122e6450c02882db25e203dc8df8e53287a09bc17780db01ba4c6400781f10a3a04dc7c3939c80c30024822800324063c749be86cd237d016601691df005e000cadc920280af106c8fe8003240600bc01691df0012411401983792412186c02c970f098e4f6c0049045005e000c901802d23be015c9e0914301c6529c8598179031a060c02391d109fa45ca02cc02f0006480c01682e723bd010e36581f680630164983851722e50026017802d23be000c901861b0012481402191f50de21154018867328fe229c452802b007600f497986dd228646ac1f794ad257a482448e82d7099a45cc8e891fd012e069c91f91be8063000c90186470c8200c48df4009805e000c901802d23be0194aeb91ab00c2481ca2f91bf0012000c90186470df600b48ef803d005e019c904837923fa108c8f580630a16440a033c6fb0d0a00b48ef803d0006480c31986f5005e00b48ef80032406186ca3f844f0d69018601691df2bae46ac01e802f0006480c30d864100ce51fc339844f114e2294979934f116a010c8fa9179216600fc9179611017a440c010940100c212248f591bf0846199cb11923f23fa46bc1e683791e5209bc90491430d9e18cc0d2874d0d02184c3898326808700bc0019203005a010c8ef40678006480c01691df005e1bac032d1f5008710d420f91fd12f247aa017c043240a0194017904480cb033c8df800324063dec7bf824d0496474403291aa805f010c90280cf237e02449038003240600b48ef806f005e46ac12491d1046a108c21a81ab23d647d4461848521663cc4072883b2206)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c879448187c613ac1fc8963141a1a442c484990e6911c6193956486d329c4523853506d111b64778537147911963bd8a7688bf291c2988a3c85c312c417043278b9212f408e812d071a3e1c07a8029081e0c9a1c6c5c9097a169c0df81f5256225ec07a83812865008e53b84690ef6008c5238a7708d2249c2018a7105c6255c1c696d508331dfc532438d941a06ec2d685b50eb60f741f183e10b1220b442793470d220e34232440394ee11a43c189ec870f256c76189f086d354d447742e38b921c7c1e592dd2aca07a600981f683ab16b425e8731025e150c2784023924e11a40f482e303aa008cab285b107ba0f8c08181230806280c26b886b112a12042ea402383d20b8c0ea84a72aca040c09192dd014e008c51e41d588da0da423481d52de63b5423684190eb20e1c20c875908be11c4240c4a113f911c62d883e307c211c4248894488e351cc2b383df07c201841e592b1027a031443b89fc88bf16c4b7980a70eb20f741f183df07c2129c22f884f10a621c4416886d124606ec26a813d0e321c740308dd712790e1e2d880a707ba0f8c1ef83e11406129c22f884f10e220b428781bb027a12ea0eac46d0206048c090836908e2029c0ea84930902124c2d883d3070d124e1c48a37140e008c24e8a1e86d30e241b489e50efa297a1b4c78906d111c6236838908e2281c3bd8a1688e30484091810308320e241ee83e308e228dc4e584d70e3a21b44678ef3133911c6976856708321d641f183e10b62129c2388957092306ec5174471879607dc0cd96d088db28441c48a5b0b1216c425383dd07c2175444a885108be02c44d444198712162c2ca8a0688070e242018a370b1e281a201c5870b12280a171c1e908320b8a0f5ca2d094207aa171c2e31daa0e2417b42e388d2120423485b105c6100c2d885ab24621e241c3c58b07ba0f7c238846d070d11c61ee83e3138251cc08189c709ae1284a21440392b62904201847113e1100e3fd85870b560f741f183df07c251cc9768103016a28b426b8157094221a4a38885b018a1242171c46914e206ec2d885ab0eb2162c171814b24621d643c48493074a53aca3989d30206100a249c9e3070e2702247c3d1027607ca1c3c75907ba0f8c1f085910e3a0e1a20cc1e9071227cc05489f30b6210644f6878b14c910669a383dd1daa559496e810308ee3d4c7ab8a3d08070f741f183e10b0e100a0f4c8ef124e07a40a284690832124c4f68789147a255c0a3813d14e22754a3783ad2aca049c03b848e897701844a64493827a0514249448f87ba0f7c247449387ba0f7c4ab83cb03e607dc2b3857528e64bb4023809906fe12041008077091f474c27291e2890329043bd8a4486ff0f2c1d281bf268e23fc9e98297071e03e409d41e988d216c41f183df0a1e21e43e681e9124e0dfc4ab96d1065e0fbc960956487df29dc3bd8a7086ff1064234892707ba0dfcab283ef1d8e278c53684eb23ad0fbe1ef83e30b62143c43c87cd2aca040c0c98467268e3b1c1d683dd0f160cfc1f789f326f23d5c7a982e30e0617448ea437f86fe11c63c48a7086ff27c41b4c77b13ed07a61ef83e30b62143c43c87cd0fca06ec1bf81e906d20b8c2c2892703d20ec40f380cb13be51cc1d281032ada064a237c091281111861d283cb040d106620c8468884b0eb42d68687117a013c33c83ff0c6a258a20cca7708de161c2dd875b098e13e42f983dd07c617bc2f583df08c20b8c43484d709aa04240bd877b0efe1c8445d88a7084a19bc23884150832105c83d447188e241cc216907488e310bc218928a884b0f742f785eb07be19bc238928320e2109494444718712154a237c3dd07be11b67b28f5b082a3d4a030c3cb00c251ca234c38914ad0c1e110830680470f741f183e1004511861f183e10eb616ec41640238b1e117c01184d680a31714028445d8b8a1c2a171c3e307be0b8a017c5c5005d1166259859d0bc107ae4ad81eb145911562cf85de83d7032c0f5440585de1012225c5e50005100ea2b84d686ff16f41bf8dbb2d850fb61ca833f0fa23d2a1c4c389096a29941f6878114ed0e262f183ed0a5e152c2a88389147a23bc1ee83e30b26041c31d966c8713100c53b8545071229c44ab8a47124e0ebc1e789d5080b17943a38002880729dc3be83ec85c70b8c439850e87ef21bcb3543ed87da10144f68a710896100c2f185450aa229dc2cc81c70372291c47785bb07ed100e20185c7273228f2225c38912ae081449344078b8e16842f0440593da068c20143ed8712125c25784b507da167c2038ecb0d22068c4a28961080a25220d1c3a70b3e0f2cb7585c707b6177c0d1854507d110163ad85bf089606e4202444b8712112c2df83dd07be0f8449084590d7e163c22a444b8b7e0f741ef83e1040a4bb44a980a70d7e112c2304459871223dc48b85c708af152c2ef440787120f7c1f089f713b6277c4f489410eb616fc35f848f10ba101c2cb858f1212278c2a5871a880f21441ee83e105c6117c0dc80a725ba24221f6c3dd07be0f841f689f113ee276c4ef845713d10fb61f183df07c2101c1f689451422285c50482050eb216fc35f890f091e06e42cc94d287db0f741ef83e108b23b741f680c50b2e02bc22f884f10b2216c3ec84910b7e596453d445987ba0f7c1f0895b12a6258422bc5950d32) (ReplayFast.packedGroup 6 0x539a212cce70bca000c2958c0f1a5e09546df8cd91c0d0fbe30486010e950dfe2d18e2c85bf0064006813683d7263c0648ab4836f010428340f39c5e1dfc71a40d9803e03e4a5440c1816254a2048c09108ca16b401192ed28e60f2c0df83a70eba5b544b282b72c220f6c04d9471071e0c3c98c409188ca008c10281b7012203042f795630ac90306011846501220e9c0ed82050b5a51cc97682b72c2212dc2c2842528e206746049582812311943ae85ad00460f2ca39846725da0e9c06080b501e63b9404883db06fe03620dbc3ef0c3238aa079c4650046030410285530152558c1f7969f23d90306232875d0b5a008c1e592ed037e0e9c15b947d28e2026c47c838f061e0f6a011c46501e618b401186ad096627ccb0283ab036e03042a888b32db6029c1fc8b8b03d62e2c71a8e05181e193c3ee87b71d12385a0f5c5151946335c3ee87b714a5030623280f30c5a008c0db859f0d5a27cc3b5960507560dc425985e30bc214bc2b985af2bda11e416f842f09c618e4ac28739085a182438386df050e0d640609047181e31445598c470af65ba20dbc46501e6167c31681eb004706dc2ff857d0a22008c3248de10afa14b4b0185390f9d14b6599853b16f514466ce8bed0c8236a20dbc0f30b8e119431685ff0afa02fc2cf85610a2223742f085e50dfe000c0db90ae8a2311942be859f1bc2144434892f5075614b430f8e3507723adc5c545119716580c2cb87d510aa144230fcce916962b2c65183b90c3d15866ce8cb316ca36a43228597093a158446346459b3a32cc5b28d111b52165c39745ff88ca03cc31685ff07c2008c3248c0f19ce38143228de0804b08b401246499bc6381c6088ce901621274b0a4645816214ea2ffc46501e6367465980b11b5217fc5f686418a7636e231ed5630bc518ee19f81052c3918de05696188c6b12bc1fc854b087917fe6dc83af079e17fa316ce2f1b6e1e0471a452d8a5a2c62310c3d1075d187e2cb83ec84a3032c2e0864f0d7e0942079c0f31c591876b42960281e736dc3c18e3480c74d6c4a180632d7e03ca30cc4a31c01181e9ce91348a5738c4a868d868a33037488044e590a24ca218dc31b0e2e1d42021c151022a010a25fc399039d1246253890088cb38cc25f86070922119429584e503f6134460785190fba552c67342a5854a0e3a295c49119ce14ac6f046138e6e42c2248c4bf0922181e14984e48923119425f86131716124476a95690be61cdc3034613840a2e2a308c4b32bd912fe25f8db68c1b0dc4ae2460781ba134488045ff9aca1794b5280028be717cc6ab4585874a227c2c2957e8bfb02dc97745f38e3a385a2f7c5ab25de1feca3980b5022a055c24744d189a22f240668bfc8bd757842e7d3eb2b01168e6978ce7181e24bc6f0446588ca38b22c2c56728e915f62be80b1015e2d2a2beccbf015a2dba2b2c6db0d7247ca2b0c0c51415150621687068a77127406584ca8923124471944f1815e13c2248c4bf092114e69568c0f076e303c9b48e048a2b14545db452d867e355a294c75f266d13066c48143181d008e1db8c0e800f008c0034491963213046db84e50526124228fd45102dd1456674864f1995124628a849109ca07ec5c583a10b32303c6738d2f229a02b43e792ad0a51135606e86b90db613546074519ab8e34c43968e068a2b13942488b8b05263784b2c87cf255a216c28f852b0a2a1462295d6590faa201427e8d2e8a5303241508c81010e252a28fd6590f9e216c05781c10b8e0f2c76e96eb017e3a94a0f800f013e4fcc18f939d211e04146a58d5911ae33f228ccbc91822235c5fe4515993a0a846744511a5fe3812010c02114d1142e08281071aa113f612a88e889e7041c96144f1a54e39a2260c4c11b6e13941498c0f1c6a34bc702805f19cd13a625a90f689cb38bc3bc8e3489b710a427644d5a1fe134606480cb1a39132e96695c6898b10ec33193ec85a70ea416944c1892208146db44bf8efa38d225dc13b28b1126e053934a86070a7c18144939b0a17943918002892311a471644818e6e47ea236cc750e9511a62328e3287df12841f744658ef638d222fc4a70ba9106604395e4881f050c3b9440381920f042ec43ef8956380a1f4d551237201e4a3843e3881a5b041f243e18b8e4e521efc3d1141607dc0a8813a85a71684a7692a1008e0f3c169809926810f76ab2801325b903462e086c301a21cb498e849a871316d424c8387888e1cb406886c92a1d0da600884c4864f171c1e583a707d217f422a41fb8b3a07ae2598e7283d30d64194402d842a53dc0164023804629dc0f487d9080607ac0fd96d5141a3ae44d241fb94ee106423441eb87de11a20f4c02308d216340dc83e307c21d6c2da856480470e240118a56824f0f2c2e481e90e3d03d62e480f503f5008e4938023024e11b4011812708be008c232812714ee07ac1939565022a119c96e85b5081e00a404c815b12ae06ec1b441eb948214dc29888f3149607ac1dc83c5070d07ae3c189f11d8607aa1b4d2dd268e4d343488ec70e32029cab2810307ba0f8c1f08f570b9e174c416949923aa21a4ab18a0307ba0f8c2c384da864f4d1c1ee83df25ba4d348e940b7816a02dc014412788ca29c4011846506d229dc1d6875b0a5e0f741ef956525ba0c9c0538957145212048e9840f024e)) (q (ReplayFast.packedGroup 6 0x1a040e5855f0aba1f543e9885510da118c3fa84d8814302846fa83ed01420c1467c892f0c320b8c610461987da02841828b9919f209543a487b90d2255542d28b11094e02c40e38618860b02841828df490e71a7c723430587da0284439872f19f206a4253825501620f2c2e4887517325b4423081f7065e1b3c09e830505f121d61ce88610d3e3922439c0a110df24bc67c4869894a39123fac6910fe9219e6f887851bed218675c80b30c45217667b878519e5216e72287851c91214e24c96dc9097126452146d989323852050c6d901420fb4662884b17f20b8c5ba87491b9d21365fc884b80be373a36cc6d901430fb40508849074e212c171877f0e62127c6798b910d0609542d295730f71211e3bf87311916127c6798b91108e3e7a425c0a10efe33cc4978c1890931dfc3bd8e42908f4fec3d8462f856a2a2a1c3cac7070e2a5a183c33b060d02863bd83ed014218bc1e585c905c61184b68872f0d9e07dc197813d19ee324425380b10609210e1e1875b29fd18be1c48bbd056a300a1c4c92f07123342050c0a115a203d615a8b0c814320b405f84a70b6a1dec1f6862f079603d442180a1108e1a045bf82b5169d211e6fd82b519b902861d3875d0b920f2c0e084bd111a169497a876f0b061a8c22680a10146396ca5a48439c260ad467b462f8c5e57a2416c0b1015e2d3a3fbc5c90fed207e2c68b748fef0b8c23096448feb1c643b6476984aa1da23f9cad10a6e33723f8c0b116591a36346844c8fdf1a6434e8bbe8fb72c9429b8e228f9b02bc0588b488f872c44572872d15511a36346838e8f7f2f1c35f8bd288e3150c23847938eb2259a300c3990c010bc61e982f0863f0f1c18f440589f210122ffc5ff0f251ef603588c28f730e744ee457b82f215ea3d6c58d0ba91eae1da83b9076e2f4a1f6c7ab07d910963c1842487db373c25083ec8f57129c1f647a99d7232ba04bc3ab012e1dba3d3c33f07220f523c8cd93081e387a3c7c5890f1d0fb630f87910f0634f41f387910f060fb49a386911c2a33e43cd80b1138a1ec21f6c7830b120ed45948b9919f202cc1f68619111a358a3cfcabd1d722a123cec273196d1e6e05896788f230f9c6d68d151b8e0ad465b478f816631923aac5890f621ed4428889708c6157c2ea475199ea1a6467d40498436013402488bc8e9b0f1c4bb440f8a6e103a39ec22123691ceeac280848e632ca43bf8b228e5f2c9c3bd8b2887fb0ff421f47239c1e34e43648e448e271c4c69e47158192032c69147138ef634ea30cce1517321864713470d8c5e348c0658bce8e131cec81c46f1956e312caca8b468dbb37d436cc77b1be51b5e70a877b1c251b3e271877b164e14dc712468396da39146f68b910d06387a366c19f0336014c0af46cb96461e1459346a79c4a1e1470f4687819a2e82341c5b518f51a062c68c648ce712f445846558ace4f3a277c5690ace149a022c045008213ba320c4a1095712ac707463981921952168c2d1019218e2168cc07019a2f4a07ac01f002259d407a4247836a19e4220418b83160b42120c77b1bdd08d611a82410c82091c11d9057099a4182123d053099a412a120c2470482485c90884cd241908d68368673046a08f48314673a4a6492c26692448cd7305433582432c5519ae8d1823b236d197e8cf865f049208ec92c465fa4e608fc924418b8f0a1dfc64a417582ea409481a818b2075196e2fb886689a723148fd84d323ad19560658d248c9b070c99346498192033454e46458b6e25fc4c74641846a416a270d31509c204da31cc0cb1a4d18be066862d8192300a30fc5cb05ed180614f81051bd117fe2ff878b0f12390a2f7c6010bdd18662d98c648c031e2c3c18e448bff370c3c28dc48bdf371c3bf8dc28b4710ec02284428b0b198c32b84428afb129c5b540c3818a030a1b2c365183d15962c6858916e910f6221843d0c5e0ffa2b0d0d720f2038c891453981421132295c52b006b00d46b4452b806a14aa296cd2501962f42295caf1067e350228ac3391af114466a28dc50e3a36ca156c2ad0c062102283c2a3065913b6216843308f91096250842485f70874a2684ec82bf057c17d44e3965214dc71344939bf614dc58644798b0e16246ed4425894e374a0b2c5c907a24ac40fb816502750dfe25084a71b35043e2a4810e86cb302c38e8bd885f70554014421f983e1e1460c41a998421dec60f41a78a9200a4108956a81f30e64b07409188ca008c1d3875d037e16b404880f91daa4afc97695652aaa3b1ca7583651cae56140d482932daa451c119838f043e0f5c38187010bc6069c8238c7e843f168c24941a988ca3b1c01185ad2aaa03e476a92bf074e53acab28091043e531c31e81a907b60f24212421f81e602a207cc09108ca16b40df8023074e4bb4ab280f905265b544b295551d8e026c354821f078e14a41ed94110e06178c1bf421f88ca16b401180f92aca3b1ca56809125da5b54b08938912ca026caaa82b7052606fc1d3875d1cae0e3c2f293a923721194011829309a20ec4b6a80030c9243bc87690e5202e1dd437d83d7047a087c8e640f988ca119cab285ad00464bb40df83a70eba55547638633027e0bec1aa83c7052e03cc05484792ac6178c5369237116e50449eb958501f21c3c11b832c88f316b40df875d056e51f435a809b0d0a) (ReplayFast.packedGroup 6 0x2c3211bc1bf07920f6cb089475046e0a422b2c0c915b511c62388b228abb1f5442a92ff161512961ac888f06ad127e5948b19080a2bc2178c2f115f511c657d87811651117e05880af15050c1e4068821060d0c160a3814517b5053e22f814f01c20c1212ccddb198a3a245ba424181c22fe20cbc77f0481053e0cb8471029e038412c414f829e03841f38cc50aba0d6a0a7c45f08e2065c070814f04b313641f3414f84b214d40708bf9029e1292238c0e10db9117e0708df486b70a4c68d419781c2207c12c835b01c2065c1f383cb01c237d40708207080a35c2103c3a312ed065e12c80e116ea14d41038d490fa60414118819718cd0d6e12c80e10aca1b745ba8bf906b622346fa81450a6a12942f887dd0fbe376c3db8231020e072c074819086b737d41e296d71a9109663418de101c30d6c07093470d2209643c186831c6a14d440186d90b621e0c2c485d5112a2144238435b8612096612c845f0bdd096612c81c108be0f2c1ad875d074e127cb6893471d8e559496e84670c661d3c35a81f30d120e3c1878e56893f1a0c22f88790b1203cc452855f0b62127a228c7cf08a21f4a2afc7f71731127e75c87b7112a127c2ea435b88be212212cc45f06b617bc434868301e621e4b6385890baa224c95686832d8e1d5473b91bb0782366412c83ec86b7117c1ad85ef0d0621249a38ec70c661ad434286090bd216b443c86830b961d2ca398003267a157a252c145078a1dca1adc45f0eaa1a0c22f887906b61a0c42484a501e639142f887dd078a16245c8887b2dae387c4468d5e90f314d4079435bad8e03cc3aa8589028a17543b9889506b60f143db8e5f173121de5ca877b17251ea63d48b6290db0e8434f884b84aa2182295c52b06a6458a378c20f0b6b08848cb4469864a0aa40b7445190da06e4228445f8d0611a4070845f09b216d46e34681aa7234622dac7912bee4d1c34885890b6a129c05885d5112a214443b44d9875a16b40df875d07965b4457782b728fa4b741aa94710136501222fc0e108be371c34180910a6a162461084a70c8a0a4c69e445f81c21a0c23493470d22024429a86832d8e11a42c484a70baa224c95685f1177a1a045d340e18d06038471a85b10a6a162467c845f1731038634184690b6a22cc29a884b0a6a16d434184690b121bc444684d910f203845a348798a6a162422fc45f1d711bc629a85b510f214d42da8589169e129c2ea8895112e1edc3da8f9f0de121e62c4887908bf1edc44a845e9167339c5c58eb90faa129c3da8f9f18fd22c6107909c88d3162445184690a6a16c417c80e1894e03847cf48af972e1dec5cc48ab868e2ac2454c35b1cbd142e66d8e2088db142c5ac8109170105b612b816d08d9221e12b888e90f721ac3db85350b1212e408381cb2b26114e22984d690eb5a946b447f388ce4dfcab2478b979e1b246014683893202841f34619810e40e224cc887014210961828df486ff4fd466143058efe37b2103cb751e963522050c207014210941bf42078142221c24f41d595f61e2c59140a181421cc405085ef0142172c0ea84b7040e212417180bf114a2e6450d8eb90faa2154182869108e33d9c70a4305aaaa43542d2869d0fb60c12103c77b0efe18644528e0f05c61a0c3fb85a52bd63e12050c0a1165221d4050c0a103aa1fcc43d8207016217241e8858909324d1c3488e151ece214444a8a7d08e2138a24ccb9925620314158420790f602840ea88870fe602c42da87830b920f442c48dad09324d1c1d686911ece214444a85d5040e5a4224cc5b503aa02fc24c9587111a14ac1a990a090f7221c3c847f3910e187a182c5891d720c143db8dff112a29f226cc58919ba1fcc26c48779ece36b20eac1d5154a075439881d510ee2b4c058888715fa0edc5028b1090ef075439881d510eb02843c1885b85262bea423cacf1d722a3a0eac1d510ee0754443875590ea3082340c0b1094e3e7c340875517b22234b4a41d583aa1e4405885cb05ee129c2db8589108e324c7cf885b0f6a223444b84e30ba9216e1ac808710f640d49d490a0908f129c2db8783078a316c2ec80cb1b591e4667c8783196d075644380a104b2229442484a70b6e07546cc91bb0fc21ed47cf8c9283ab129c2c483c50efe211c3c8934703aa1a444544259914a21243ae83c9094e216c0df93471d8e1a4431986b504b20c7c4548d630d02324a454c4a70efe357c3408c8a914b33e43bf8cf290b721241d380bf108e0f6c67c8a1b068e358c055909d041e324a424c84910b5228e67c877b19ed226e09a908e911f0f349b048878526028243bcc210f062fc2425c5891096223424c8b99110e3ae465d966d19c112663c18cb716d236b424c8db2909716244258b9910ee221e3db88950db21752425c78316d235144258dac9107179c43dc34127411e3e5d3820f1779126624c878e90f33d2c75c8ca690ef3d2c75c8ca890eb1dfc60c484daaca1d741d281bf078e0c7c3268cee8fef1dfc5c847f590922e6230cc77f1c85157e3ba91f88143028468d80a10e262b8c65084a7016218645ab93470d221fd467f888d1a5614dc3aa855e8feb129c61d868181623e7caf386048c33129c75c87d50f6a157e7cf8c3a87db34e43bf8d3c814302842c48cc507da15943fb855d8b1221346fa44d9969e129c0578305820e))) (q (q (ReplayFast.packedGroup 6 0x23c60938bf091db23b414c48ef84aa5502207c587081d23b6b09861e91c7162c2c38e2087db162c2c38dfc861333fc18487630e250c26184812711762f3c69d856307da5b545ab8d1b194234f41ce83c52c1e348a46cd7152c9d22ee45d8d14861333fc1848ae307da23b40a747578eae2282184c29911de584c68a87891a75049e184812711c633fc46c8d1491c7238c09383ec90bf217cac048e3824e238c47688ef829e2b8a476d6d50e25238e09383091a29237e3018fb490af358c3a38d40824f0a5c09388e310ae049c46f83a52da2204cb029565056e066ca3848e9833e069403048e39a9e2d743a48ca691bf049c1848d4490af049c42b88cd9ac61dfc6af4857824e0c244098ae9029e5b546a244d9adaa1362409cd630ef63582408d63928e116ce2508e0e8aaf09542d980cd09424e4440988110aae215c4344127824e0c2446c88cd0f221d246d648cd919a23661e59552919b172c17b856316d10e7e3a38b6086c30e7c5a7412786c2232c093872f15221cf61e58aee824f0e8c0a79005119a22bc1d185cb1dca049cb6883470d9e154c17c83e90e7a3662466c77b172e1dec1d181272da211941a384051b2d232e184861f0756225a24cc25511b1049e24c85ab28e6049c0ee4897912e053c57d486d8afe34d21b0c86d11962334446814f0d0616cc2c688df0d9203345828b19162e111c46b849509721e841b048df8e92053c56948d98e8e2382465c749119623561d596051149232e3a488a290db21b446548cf829e1cc2466c14f0e5d21b670a877f0dae0eac3b8960519e61a4443648cb829e2c32463c6910f71231669e8d2f080a342245fd3fd1c290c2618488bb8f0634f2184c30911671e0c6b1430986120f4c45985630f0638543c88749173115f6250857c91670c24459814f116b1e0c59448b387a622661d58897ac0a17ba43dc4a7160921e63c18b9890a7214c75c486d84aa1ee2434c4a114f921861e0951c8f770a7c1dd87ba90a3467caa3893290970914882484782960c04a13482b8c0a573c0e7480d86e651e2080c37302010046008800d02ed200e401880d049208ec92e480da472090c90a4803a4fa488411f924e8fef44f4896818320491f2603d816e84bb2ee412e8bd68f8700340984793853e1e4a36cc079036517a61cb82550db10f961b988de82330aa408c951e8767312414f8c5286df17a455742bd868e0a8cb53867f2b7e195c1f242b39a6e36441108c88854f38fc2f2836f0005098e00c800d054d07361d9839307aa20d40dc8105053e073212ec20f1745073640b87b7039a072415e82c10ab2098c12e82b28f3f0f4c2dcc5b91ab51e4e19f92cb0f4d01261d685ad2a76012236cc6c911b11ad61078c528cdb0f3ca9b46498eb612e4415866c8c130e54304462fab0a4ce22dcc7c9190915966bf872c822f045c092802888bf16b495f9535268e531c76343878c922b6c0658a98864f29fc0a58a8885cf1d1c57842778ef22c9a139c5b92add03d69f595e081a309cc58e80d1052603d2134d5cf0c0903d6582856501ea2b44134845f04ee0c9c5488eb90f9e1f54404880515c6095427e8aa715e63b7406282e715710c9e2cf8ecb064e2a643818e72864f3b2c34886b50c5d09de1938a9115c63ae43e78809073a165c1e1825510c2157434f8aa71dba03144a58277047a2ae2193cecb0d220e1c35a832715310e1e53f8327ab0e0c9a134c1e10b860e1c2e187c30f263b2c34882690f3e1f3c95686d884d30f142e1845f04d11e4e2e181e1070e0f142e187930f872b8caf087dd0f6e200475c84fd15251e4e22f875d1d961a44134879f150a2aac3ea839d018e2014430860504a60c7c56a426984aa0324af087dd0fc21edc40087b5101e3ae413480eb04ee08f454040f58aca081407a8a9715320ad454e40f5840a15942e1838701ea2b8a1c3cabd158e12741c34773a68e29b44a346d995b6321c56b45658aca1dcc36c8ad315ca2a544368b2a8ee7081455445658ee602fc22f81e101ba420c06585648ee70784a788b1105a2029c572849d0b82297236ccecb15a62b9454a86910d6b0e744254337866e2bc230ec7e50f2509ce58e8273160a187457d468586ea095ca3e461d8c3a1886594877d164d1876568859f07262ca430e86210d09035e39580d68d0b0ee41c9875d154a2a4455b81c11d6e226419b83ab15e24bd4447869104a62182310c3b91522583c586461d8c422a9459480b10a762c321f0c29f11f509ce58e80d1160a2b8c1398ac315fa0ad457b427387c209cc3be8ad284e71df41398b1087c30f8430e80f516510f8635a8ad104aa0f8434246b58d6a2b4c54b82a10fc21e8446b8ac68d6b095435a8aa911a22a7235ac0b104aa1a149a386912aee1ffc95682a10f851a1659588d1161d187622f8ac70c3a2a0a304d22d067a1f422eac7191d751576059961b1d7108de2cb869d01663ae4a7c890a81a32c74a6284711d961a440688b03159e2c9411b8ae104aa1574547839d10c115765708acf040a2a8c02f8b0a846f03445678b031d960d1431986b50d121a142f48691074e167c3ae80b1046e2a3c42385970ab908de11b94f081a32c143ae859f074e3b2c2f483450c661ad4342868901a202fc22f90af0dd219fc85540d1a9e2081411b80d115b22a6c57f8dbf158903465528ae301a2) (ReplayFast.packedGroup 6 0x3240f590ed21e243bc41e90fa84eb14c40a782750ba617aa13ac53105f20e9c15780ab092602fc2be86cb1d8617941f4800304ea0e7e1cf8b8a84eb163437884a7015e12fc853909f04ea1bfc85746f18b1a33141cc81b904aa4fd405687cf1d464274a81820f18991b2e05f81c50f1e4272249c34b2cbe124c2bec57d131e1f743db858d0d95124e3c78b3717f2188c5de44918afa11e42488cc485f31c4c298814f0e5e0abc3bd83a50ea253eca7582f91146124c1f486f08ef714c4b5082f9115e228c10783992d024fd23bbc2552c351d46298814f05f206a4397898f01921f743f087b7101e228cac0858b115e124c36bc3a529d514c6b6a87130a625b5497780a711460be436b8397041e1b1caf388e483bf4e8ca7a81de8a635b5438996d5115e228c3a486d68a27169c28941e78a62126a076c0cb01da53a40f344bfa54e12fa3a6c06d02dd1cf629a85b114851b7688f8249222d1b3e8bb8d788afb15f4997891e8d974cbc25f430386660c0a361d3a329ea076235dcd990efe364a353c397041e0d0416244c9873202cc34e882a839f0e742c480b3039e1f5442a87d903721322018c031041e0d9c2ae44c98d4e132473741e387421d640a281b90972041cb3592c30f9e4ab4438827303c63d52353c58d10a5174e5488ad115c6174c55b462384aa157230ec8b515f5173e2e78dc689f713ec41445ff8eb653022f7c783192517ae0a78b048ba70954107855c834f1b0c0d38bcc8993132444543bd853e0ccc1de4101853e040208bc349022d0ef61de88468ba30edc1ea42bd87460af22aec39d0ab9173e27c887483875c5c0e1458b877623ba2b2c5932cc90c6eafe95c0859f17bc16740a189f20282104c2af0411038615780e0829f05e40a741c387060c6a06cc1c301b101963af80648423084495c8028828308747879547274605022a7c2931a45069e36187be816b1fec97780b5034d14de1078c368a1f1a6c6fb411982a6046225dc7a91b35074e149812680c7153c03141578cc650c2080c3330eed010e02183d103821d74ab285ad03a60eb408a947d04ae0e3ca598ec680871fec02181510976055a021c3d1091e07dc08a80430ae204021cfc39f17310496092808d0369122e2c0886c88f3173c975440f8ea233221f6c563018d078e0f1848b0a1d0e263819346838b1fc45978bb2822f0a8cb3381c5022d0b2e97d957a843f49a42869276838b07144434207aa9e48c4b59961102ed065ead587068317000c8b4850d23c1031e063818b029e0abc10488b510b5062e06396130b960bdc1c480c7919e065c15782090b96031c10f85ff0d9621742db83c90316190404382070aca0ef44d8840f2ce21f7435380cb0f6e3b94ac08b7e818f17bc2d483ab0ede1dc434882af04120fb4446819707920f6c5778207065e0b2c3ae84790abe094c1af838f018e14da2c3c77f1c1d0fb644683ec8acb364c3c28d968aaf0e7431196c88a6f1cc43aa8c790d76050c62b44aba6aa449a24dc85f0f590b9ea5582e685d7023ca12962085cf013c1754197855e08240cb82e7029e1cbc1d588b50526225a173c2af0412065c2e5961305260bda0eac2e71651065e0cb85b103aa1cc442488a50a6a1cf42af858d2b021edc44a87ad10d212aa0eac5cb03aa17fc44c814e87130abc1498208832f0abc10483890526126c3418196893703cc424838907460abc104875d0b521c7c3b783a307a20704a0783da88f3157c3dc88a48713008c2e582f711321a0a1bfc1f103ad096630e88608413038418481271196082455287310e5e2234b6a887b09f25a7c2d8898f08f225fa104c8cb07461d34104424187461d32104c0e10612049c465820909f205c40a280dd01924392104c24103525b543aa4197829e2c62070c19701421594184812701c211942b196d52d8e303caf087dd0f6e0824ac08ce684132d2c4978b6e81c30c2409385650142065c23296d50f12053c070892f1595065e07980a1832e0c2409380a1071221ba050c1a9089e02842b188f4832f082447685650612065c1bf86dd0b6e158c44680f504b10dfe91896d50b6e22bc2f588a2832f126c0cb881f06fe14da0cbc563032e219a1bfc5b72bc21f743db958106fe1dfc664453796e61dfc5bc449b8b6e48c424d95e110ba1f743db95810fe9126e1d188d50ee20954463855e8413082447644939b321dec6cb43ed8e6214dc271877f1c3d08262b2830904120c241f686832daa155c249858d0ba2126a2abc6832daa174c45186d70e92126e48f849b115d0fb634196d50d9e124c2c5858707da337c2ab8e288d9f1a0cb6a86ce892716dcaf092ad11265b5443486d68413082442e86d70b6e57843ee87b72b0236fc2498ee510ed082634188d5111a0822249cdbf00be128447187db0c89082606483c10b6e57843f0880f27221cc424988f10ba2100c10444938926017c27148f18b6e578495688930c8a21a47ba48ed8612049c47b88f08d8723b436486c3183923b64768c0691ef2fe491888f5977a2cdc3a48c028aaf0f0c364855691e315940938755024e1a0cb6a81a891db1b0460040e181c22a7a2b2c56500451e260a78b008acb23b418488f111ea0f9c3c4878317321e0c3c885651c291e261f387890d06158c4978cf691eb23c4476830907ce24bc65b48f1824e23c4479c7831841)) (q (ReplayFast.packedGroup 6 0x52c14f8747284e07b43ee87e10fbe1e34407882104e20c2a080c101014234e43bc8d3c8203040460c80a10ef23082080c1eb053204041d28e4529d6364c4ca8e0e82030284a7880a71daa04043bc8e2682031c742c887690ef233e2050c0a107a60a52050c20704b202840d68d3b040e096405081ad074a53ac10a8be5180a1b240808ba8842b0e94a7583c30eb606ec31c8d97132a0a7ca13968f19a506b676a83a5055e13e42d696d525ba559423380a7020604549a394eb042a51d4b08869102ee06b41198bc3173a55245d6423389f21794161823302961d1c158917f019614da119cd051a02340c065823285871af41588c96835b55941d294eb25ba4d1cb6a9611022a13e40bb8691014e0b0c0d6839704aa09ac3ff880909fe300a0d6cbb5175e06b45cd42c3874a53ac27c85e525ba4d1c34885ad2daa51d405380c9056232b41cb825504d61ffc40484ff1af10ac60a5874721d5082e35a8caa81430ac40f5820b1a76081c12c82b103d6082c1d294eb01ba1b6c16182cd18362efc0508be51dde1f5a166c2c30db618e40f68d7b1b2a12bc89042b188be34ec22f8c1f040e096422f8ed5074a0324a7582b1058607b46b987651af50b0e36086c91c210ac671096411b0509d60328e1a84b3096414c89f31b89096610382591a2e368c65c82b51b5d0966a9a92dd014e4d1c12c8be9178a2ec415a8bea84b31a443ad82591a16343c68684b90b1e127439a425984b23682134c25511c1096612c8cb1056a369a12cc58f0a1236b2126c0651b79081e1038e490386082e2a8863c840f392410383a529d63b549a392dd2aca1a440538103056e389c10582d1049a2f045f39549175509366fa8233897212742c78ed10e69082e6398cd52a9235f2104c0651c19081e6e293470d2236c4a9a92dd014e36d46d28cbb093a111c2c7839708c63fe434041eb80ca02a20f3c0651b81074e0328c171a6e0acc6448d9101920ef20e7c0651c79070e0328e3e835b1b2408041a98b9e112a0a7c5532279049e3c08d5e8243021c82440c7880a2f8a050c0a117a1030e29680a1819a032460240658b96028416781ad029e070c06387830242019409383d1111a02840d48e27049a1e4425381e70562030c011414f824206b4b09814f0142158c30e41c38142070c3c84127839e23cc0e94065839e019409388f300ca049c0e9c1cf01422fc20e7c0a10b96073c16741a9814201942e582f70352584c1f341cf81421e4409081cf07da06b20e7c0a1049a56043e792ad03864c3c13a41c38142093409081ad2c260f9c05880bf1d4622340e741ad814201940d4c8b31a890486050861e81e306ec12c40e18386089a050c0f101c20e8c05087551856031a078c0a1114a028432080a101c203c406385630abe284c06580a10b0e3852078c0a11091038605080651199028609096d501e206a444680650526049c104856301c216c405096a317f2129c59b849b177906a6078806503a62f62078c1212daa03c414982090ac60194184849101c103c609096d500ca03c41498309125e3522090c06502420a4c09381a88243228c03281eb018e0a4c18480a101c2078423c88af069a0e8c090955329d6081c0d6837b2bdd07ae032881281e3329c032c5cb00ca03c416740f3867e20dc3d2952f0f4d03c60788065055e172c3988849119e0e9c2d488a50ede07ac2af804904661d54171947301e64cf4105853513dd08ce03280f10e62082c119877f078a16cc03285b7059a1762119c065109203c446788a504161cc404381eb0abe0e9c2d4876f0e3208cc37980a7117a040c353881b0f6a565c70a423380ca212407888cf114a082c10782af03d6157c02495630b66467a078c065114a019407883a7046653ac35d92dd014e559408193470d225524105423380ca157c0f5c58d01e20e9c032820b03d6109445281590fa620643ea8805015e0e6410784c90c0a0994348836b2aaa1db42d287190586042c70f41eb80ca1dc434888a5015a09a4ac040f19092019607880650f2103c6078806505f207ac4f9814f0c3907ae078806505f2093413a858d094207ac1198783116a138c0a7873d019e008a119cafb2d22053c06795f681e301943c8835d01e107ae25f824c81e301941f380b10b120be411980f1268e1a44249860481e30194119820f07ce02c42c484a705f202fc1269581006215743ea87d306da1ed4402881901e212fc29781eb039f162425f85cd1b66073c13a41eb8c0a1a4410782af0b4a00b43b581eb0e320cbc75d44bfab021edc44a886904e90d76032823300ca0be44f9824d2b021f4c40c87d5100a02b402e87190d5a0e5c1078ebb067a0d74161810b00c636ca17cc5cb05ee0196149806483cf16c40f3406580ca22ec0328791072e172c17b825505f227cc9a383e70d221624058826b0927201c41892ff04e90be60328791049a1d2413ace150f0636b2126c87916d108ce2f78c5a80cb14c40328d1b094e328415782f9046601249a38c3b041e241a119c065194214c468d87cd017e0be41d382af015622c461d41eba33e42d4382824d216d019617c8531029e09d4032868309b217ac55284a70b1224bcb66864480cb0be413a93470d523b1c2d681bf074e0abc05585311daa259496e82b729d61ce4ac2809b046601941e592dd014e015c1eb866b174e) (q (ReplayFast.packedGroup 6 0x6fc009905d0aea159c9769473008e07bc04d838f021a0f6a009c0910072058c0b385fd01a208141ee820100265bcc9dd855302ea0d1c07e401382ce08041ee80910072058c2fe80d1040a0e9400981dd0ada03f437881f08903081415340fd8aa60c6c16c8480802b0f2c1d281bf0dfe41740fb80fd002a0e3c2b694728dff0f2c1d285670aea1934a39428fa70a0a3a379c29f020a594a365c24d033a1b2a378c09f17fd1b5e974945489e747dc28191e484cf16f40a284f280cb019413346cb80ca1e7a1d9c06507650ace03282b281a3019406842a780ca0a9a16cc06505b11af603288628d770194acf46b580ca1ff2354c0652d191a0e0328cea8d030194b1a464580ca58f2320c0652cdd18f603290548c730194a4d461f80ca2b3230ec065179518360328dca8c0b01946f3453d80ca14f229fc0650a7d17be0328d068bd701945af45e780ca34fa2ecc0651add174e0328d668b9f01946c845cd80ca2c522e5c065166916e60328bf68b6f01945ef45b380ca2f5a2d8c06517dd16a60328d9e8b1b0194652458980ca351a2c3c06515cd15f60328d528ac701946a1455f80ca35722aec065151915260328b1c8a6f0194655453580ca2ee2298c065199914b60328cc08a53019465a451980ca31f2289c065189113d60328c2c89c701945d144d980ca314a264c06518b1130e0328b66897f01945c744ad80ca2dc2253c06516b512860328c88893701945a2449380ca318a248c065095911e60328b7c88bf01946fc445d80ca35da212c06518dd10460328b5487db019468943e780ca38da1f0c0651a990f7e0328e08877b01946f5437b80ca39021bcc0651a6d0db60328cf086630e74473430b9f9a53c2184c30906160cc411f918b0a0649b21aec3590bce15ec89a4331a48e140c8c0430ba4f208fc9254309a43a452c90d42f98b424afc04242e38a8a17141c542b18fc6170c46d42ad8ebe1d840334233872a1f44b3641ed83da2ce40588b3e83db02b40578c26835301945c6415b8b423f1a087c06519561d1c671402789ea009c00140b7807202440ad81ed2af9021601c8091055a0bdc2d695351d8e4d1c3198739075a4b74ab2811500720244ac294a5010a043c05b854909864ebc05382b100ca06a4161959f07aa20cc956823318250b860328cb51612350a12ec06504b90b0e0329692856301942dc42ad8a8e11720d4c0651b3e2fbc6d5853b1b8102862d080392a2e0242021c0651b1900e601c9569033900e6050804303520ac41498039055735846b187791abd09c62a88744835300e40d495a90142010c01c84f9055609c20d4c0391a8904062e383de8073010c050803905260e94a789505056253ac0538103020210146cb87791b2504067248e451b3233e41618c9281530e3ca6f82ad25b2089a01cc04305c20b3c08081a900721e046c980a9183100e661080391b3106a627c81a885c3010c05082ab059a0b3e2a887c6859b0b3416787870efa3912167cdc30ef2371a166ce431c921e046e242ab879a16840df83ad2a6a55942338ec7268e04543198739055614a412b8685005218f49eb966685871a6caa442b1aa0a045408f83c91daa0a4c76583452a7a531c45b863c8087010c0508299852607aa12cc065190908ce9878e08808706b4021420380ca33b2054c33107c1010e03280a10152010c71e40a98386073c03283ad0b761d6c12680a91826080c28980a71c1214ec1708de6840701940dd8e1b0972382498787e51cde27cc6f3412780ca304a050c0a1040655a467f8123840655a40508123040a0e945ec8d631a9e53ac4ca8d408247080cab480a10246569c11941238406096405095690466358c6b08123024d09c62f28857000509661019569014209c4ad3825884e3080cab480a104b2358496e9347014e1a445ec92eb0fba2004abb8ca684b355a46a24233840655a40508d44840702840edc119033b0194101411980ca356a050c0a1023206740ed4215a8ba07dc0f6c37128e906762d082050b8e0a6438d819d28ba07dc1b88407096651d20edc5a10b8e4c5c30692a083a71df471341ad8ec60bda08cc06502321d8c05082af09f20bdcb6883a51daa257c1a588e90e6e0b640f683e929f6420493196472485046608c81010141048e2d085c7037e54d496e8467080e3b1c20893468233019471e80a103d60abc27c85ad075a54d44f98ec728ea5294ac2957f010a07b400141018aa21c6a050c101014204643be8c208233048c08087ab014216f408c854d2aea029c0d680c906f21aca08cc119035b1df469e4119855e1d8c39b80c90efa0464713412381421d8c08083d305ed046638e85188203040476a8119181602840808ed502320e9415787630e6e037438e94fb0e1a1e3c885411982020e94a758ed5023234ac6fd8e27132a360208cc0a102023b5415787630e6e1c7406e8715220104065f881ad020202843b182af042a04640e98d14823315342d081231d2215c49d687430232173c0014119aaea076c0918119016e05740d7806f1019085668a80a10ec60abc2888737019214620e9cda10f3a36b20d6c24d00ca304c0328ed5055e02843b1873705b21b5c10a80651a660e9415784f90bca07b4a7d81d3248606b4105c0650415085603280cb0192347a103c0651a6507b60328b1a835b0f040dd839b0eb2) (ReplayFast.packedGroup 6 0x1784a958d6306ca33fc2d785f30972082c0a280f11a91082e6b082d903f60d946a785bb1aaa14cc2c8962f0196078c3f08b5d0f6a0c2c043875e82b3357c721871d1c3d02ae2a381ae80c717ac1108410806705642a481cf07ce018c00bc19d002e144c27a83b309b2124c1cb80b10eaa026412a83bb0066071c9a383dd0d2206ec2ff84a0806713d412a8493072e136424d81b900663b0c28c84a10bd21092019c49b0776138cb148e5e802f067400b80330c8a0d440e640498b121d542c64033833a005c16080bf074e0a4c04c80ab213a00cc105909e80670fa4aa8803304b9005e042804900ae0a4c4b2810d002e46e4335420b8442082c2f3406387ce073c0ce96d500c60b0c04286810c8a0acc10183d5106a1edc13a8e890351018eb6a819d010a1ab403142c3adaa0932159c2c309860e642b141cd817e0b048504159839e056415981cd049a076c19f819d02f20f9c1a989f3056e43c20e6c159033a046416b81cd0bd614dc0568681072907360d482d7067e073410142d7833a174c29484c30ac60e5c05682e105ad0ace0e78159056605e4180819d0c820d4c1bc8135226a019419a437987ce0de481a80e301ce42848e284b1017d0de60ce80c501020a7495b8103243e10ac21a8673054d0cd62b184a70afa1a0411943019d8e1c6419a83008147028c1c74335818a06740bc82a708ce17241c687f303e90c0629a85b10b6e18e41c99565033a040c3c985b2858320b43a8852c82b3073c0ce82b302b20c0416085b7002617aa180c53500262d3a160c2b302b20cd41f396d506020b0219ac5b30026129a180c7510162004c2dc42c182b20f9c15996d50602004c05f82c104aa0262160c013072e0cd414f8179077e1a443b695550e32169409a80651d320b0474e837910290efe1cb83bf2a7202621dfd6d5002612b41cb829f0ffe201c418847925fe15642ad8379904e0efc25f430187ce5b54149830082b30f9cb6a83790bb2179c29b81590faa1ed422e879b01310de60e383e72daa0de42c6852d02b220b42cb87d50fa6215440c86010e321db434892ff0a610de608c839d07ce5b540e38751017e0e9c0bc829f066a04140e487d310320b0438c876f0b4a226a180c5350b9616cc2db85b90c3a09540588397268e3b1cab2829f066a1a4438c81032a650ad615a847885670f9c29581cf05660a4c0ce85c32daa06ec18091bb0fba081c08c884304050c062ec85ef05421f843d088d708b90ace14982b30286010a159c19d0d52173c1bc855f0566079414f8335060114ae02182f7028607841f3819d0d9605e42958353276e046430381a912ca559400b93128c0f05e40e381050c0d0de606483788f0b28d40ea47839c8a54346c9477f8ebe3242389c145028e2f72182c713060a35b23bdcc210ee31de460f476b8bf65bf2325c2ad0c951da608c87658a920d0412c47619abe2e941078bba8ebf31e438e8c4a8d371d7c34d8c3318d11a6e34d8699184d1d7e6f68c2f0d3e32323aac6cb010a1d542b184a71d6e0ee42af4755810a1b2c12681a900623adc1dc84a08ea302c405684ac8db31d7416643ed820a04245c343c39abe041436c43b5908a177a0f3c3b507da0f0c0f343b587720ed41bc46d7820e15f2183c3070b15133e26786d68e9348b413a42dd8d5e0b7211ec749203e443c11e91088e931d2480d823f20311d26125884a8e87467cb5b879720b11cf693f823f24a11cd68fc9041030645ba398c56928291cbe1ac872e8e071c0c62d472f910617b20f4c50703d1098613092708e3f1404281919486bb04d41ae417ba2de05ec89f46278c4e46a4312919a8c4f18a431391dc8e2b0d0c19d8d688e270c140a18bf48e070d0c19c8c56831b37546b587471bbd06260c6916a82ff1fdc0bf817b031245aa0bfd03b02fe40a237fcd230d7e34f2379cc9318fe101462b46f18ad651da31dc56b28c10e561ca863a8db3357c0848b848d8717142a384548d83167c4dc46838d8222fa287c5330a1d19b61e296d688af166c22b450f867e042447544598b8a1162265ccf3096f33e43bc8cf68903588c36c884088c3000c3ba8224888b010c1998118881f080c107811887bb126c00984e286d7049c00981a8822f045c5584367a9d60d2c1b9866c85af041497386f2853b44d481a827924550a3e48683671c71096e3e680ad16a5081681f90ad01c643f2100c5f7206507be8c8927302fa45720b1c1631831077650d80ad16f1059e20781670d3a143a0b3c8731be1058e3f78bb30d362fea0a0c145028e2f8209dc0ad09950436ab296d5074a16b43b78679021a4bd423392dd2d664ea445b80570e061112086c3a50b5a4bd4351876f0eba06fc1a592dd2aca395c3e083d7071d004e0098205013103f634186b7096e0a3c8f8409983d60a4c103401384de004c38f83cb0b9207dc2308ec3074a06fc362941f2b8a027c0eb81dd26fe15b4a0683da80c30b5c36140138026120200ac7470d9223841b5937a802700541498205012200e40099471079607dc2b392ed0132036c03a88a100c20b7c4088575018a0e940df961101fa0a74b68814103861d6c2a4825902320f7c1038203010e083c1cb86c90786095473394d881fb0e3c19683ef04b5005614b801328e20f2c0fb856725da02640308047027609fc00a4013874a0f2c048803902ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1cb43f087b501d6029ca78860480bf309c02f8b9e838b0714633405f80be31aa0e2c35b09a2096c06680d1010e0b04256829301ba134c0e285c10806125c0689017137a09e423c874d1401134e256825b0526037405f882306b512b61ad84d101a20b041498edd256a021c05f932f2015096e26880d106b60a4c3068c5f197a021c25680bf16d60e74056825b17e63b7495a900a895b317c00994f101ba2fcc0648466858314b416084ad073a076c082820f0eee0cc2268c2cf0c0911e66f18cbf00be3722233c179010e118e9d4901684b70324075894b0f5e15544b941e183c20a4c12d80bf013212d44de85e3214e03441b0808720164ad421182791dba420c852874d09a2121c84a8145178d0d8661a849d186d07861678098818717c43ee87b706920a4c1b0808701860a4c1a48b56818717c465087e10f6a1f743db81e1015a453406180ea86c330f459d914d18490d26149803900a20514a8281030b860f1446283c72a7a0cbc3d18087187508a614981fb0e1a0dac610878b21fd079e25785e08377151437b41ab87460d3409f41a587420d820cfc5190dce138a059c0b30d3e118a07cc19f03ce11e41a596eb069a0b3c1a480f91abe38bc60c8c8b1b261e0c57c40f98692079c23c81ab0bc610dc20f8497034a115c138834d2a0a067cb75834b12be119c0dd822901f2009c6ab422997162e1c5b08b9916ea2dfc2c78447045103e607c80271c6903e61e280271bc203e47024467966e30846078bf91816300c0dc875b0b76119c05785970972111c377949888af178c22b842b0ae2522223cc29b059e079a22dc45b09a50d7e84790a92156133c851434983ce067c0d58272853322a49b442738b8a178c9cb841f2bf108a635f8228840f15ac13941e7833e06ac0d2829906920d2c046808504b211e444f857128d2123c0f381a9023209340e183df040e18241af82752616181223cc29906920d2c042832f056609341a8c127076e0d441ea438589e645b21a8c833255a4c3c1ef429986a20d3495e83850086096414c8099279a16d21c2c34d066903b62e080ec81c30e1407040f3872203ca233c47908cd08861a38220822f0d2408b40698ca601a2222c2af08890dfe1d4837e872f05e4441412384de048a04bc397012d1146360819c8817163c22842298b7619220fcc2ad03f101a6034840b0451130e6fa877d1be5129e70a877d1c250ce61a1833f06723102250c0190f85125681e91ef01ce43ea248c0232aaa119223cc71f2326143494c4027804e1cca233d18f25161414946445d8d1a160a229c441088612bc33c43b5876a1a1c5ce43b58192032c61b42ef8b8a0ed213bc6b70d3607560f690ac80a3034402884b3164653c4068805108ea3b2ca6140518b4254ac02882ef093d01465948b0d00a203442d08ad115e2090413b8ab725462ba425195632da501465868b2301a2004c2d0829300a20e1c048845315ea2b0456b825503aa2382229c3a5048253ec0098293070e03742298ad315762bb410790ec88a7004c552829315c6017c56841dd905a077212dc25b105a32621b5c29301b9071e0e3836a80fb199c03e85c5260d07760ee8cc886c7589c1b1901d210d10463c2902a881f1cf491142c3835e0b0a0bdc17b20810f7639186830dfd0efe0d381450d710de61bc8db687672fc43c08c208733593c19b43978b3e0672000c4910d7a219400087ea839309640ed8399020a071c16081c90fa620643538202871b021c12c435f8b7e033436488d106be12521bcc5331b650dde3bf91ce835b1b840d6803286a306741a8433786ee1c5419b8afa86ef1c0c55b436381ce0394808435380f619da086c10d2bbd0d060ce833485db0bb404c4335881e0962185c48723cd0c0605795fe85f31d8c1d394eb00650b8614192d485af0ddc75992f4858705fc06842ab845a0a52139c5730bbd042e08583430682158a085c4c9067e144a032c0650aba161c08585cc80cb019436b84a684430a8c1e3875684170e8c45541e38b2e21ac3db966b020e14cc25c836308a620a20e9c49b0a26109407c849283a307441b280f105b2004c0f18179026a074c1398b8683a7004c084822083a303c416c820b03c6074c38e82ab172e0e64b3587cf255a0742155c17903c21684a8294f105260374386804726fe43940a283f11c65074e16c8e2503a609cc5c382ab0be5078e16181e3162d0b0e078871d03c62c9a105c0f10a220edc10582d70e3a2c9c0428b97245a0b0c3e742d785b209cc5c382f9162d082e288820b01e21c7428883b70f4e20cc161d2ad26d2384a155c5a107e109ce71281e3162e03c416c81c70b3204147a581350f9e4ab4713822106ca0f149b48dfa844307ec05f932f211d074e7128221170e166471381d301e20b640f181fb162e19b41b242219c4e082c2888013052637ec1b28d2b00be33720e9cddb1c4a03c471381e304424e6c0e98e250b2a004c1498dfb06ca1424695422181a203c40e380af020a04d405f908e83a7074c288420b83a638920f1c2cf05b10746709864f1c9103c616c82ab2b52144416782ab05b2353c25a8ae91aaa03c45ae8107037235843b382ab0b221d6416c85e303c60d940fd8d49194e111c05981d10f9e09cc10541e38bc614bc6aa85910b82078c105c5450be503c61558d551ac20b642d080130526) (ReplayFast.packedGroup 6 0xa4cb2b801700c6017c01984b303f60a4c03a85e30de2037440e842f20d101d61f596bf0a3d018e00a805f002e00cc25981fb2daa0144a82810306d611642f184650a5e05140318f5521ca1f7c0b88231078e56240c94063802e5b54019845908ca00540fd829301920d241684015802a005c01981fb05261c3200ac05f00aa005c01984b303f65b54149806300a254141b584590de2119402b80752a7a0f1c0b880b501c600545d580d917cd00560668b9b002a2ed2071cbc3173a03660a38c9e819b040c12a80cd17aa2f7409796e109fe302c38c95a3101503360a3874704d20c1c5d040b5984630145e88bbf09322f9203ac03300aa005c0fd807504822f6203ac3d7002e00cc03184b30c1e53c4a8281bf00be0a4c1aa940d0d1608a2031c017006607ec02f96d500c501960b883eb271228ca00acbaf06760052031cc1f154a2ef459b8419174d017e167803280af52c4a428149103901561498017006607ec02a84b3055e54c422c805700be03742f196d50a961cdc0e8910080bf03241da80cb041e326a02bc0dd0085015600b803309660abca9881fb0526116406e878f0087467c04a903101ce43b201ec5992cfa4fd2019c099006609541014033807a026400b8043069600cc2d5812328e6045405a80908067080c14980170066076c157803d0086015403283410736026402f85cb01920374876404384b20d0401e803303b60abc00b96d50086015c0318065896254c2031c017013200cc0ed834104b20a4c1578063237201d4b5f941d09622142031c39b00c6017c0d440638b6a14da02bc09900ae0e6c3ac85ab1daa51cc9778103014e018c22287bb058a557429b4063855e0b6202bc2af0d6a16ac1d28ed503be1cdc16c8f8a80870964149801307d2010c0dc80631e91010e01e8ec304b200cc0ed839b0eb20264021853700ae0eec14f95450605010e0098259068200cc0ed839b0eb20264149804300c617ac1dd829f0666540cb4587f90ffe202c12786c701c6162a021c1db00660e6c04c8759068202b413287ff2a06010a02bc10f06d901561498366807b005c02b85ab28e6152402b801303b60abc149803d09c20b7c0db83a5002e16ac0ef809900ca01541eb92ef107217f49bf81270962032480b8ed321ca036432681830d4a1a2c87c8541253d01963b281da80ab015406490f080ab138c12e8120807b015c081812d023a076c1578057002e1da41fc84c7074a16ac0ef801301320a4c6ec85fd024e01541e080c900ca02043de923f00e2063c87990ed21de43d40a28629007a0fd4329946480cb0e3406e901680af096402b81db041e080a02bc03303b60e6c1578099002e0a4c02b9531233e03348188279245644cc032953f256a025202fc0ad00bd033607480cd0936017c27a40cd810e187c2ae805f8d8e573c8a640578962005a019c0172daa073a00bc03300ae033400b805f021a165404c882d0406095434f85570351043606681ce80af033404c805f002e1b841d382f90b4a03443b7871903922d3c15a84be8067033402b805f002e20b405f86e1021a1d8c0ce82f90066034403281352b0e0c6c2a99090821b033402f8017017e067441682d90c25033602b83cb00be005c41680bf0b8e5bac0d1964b096a39cc2f1859b019a043410689bd059e05cc85887372786090401089512d8905ce38c877f074609040b993532499043602f8017017e015c41684b50c1e5bac76e89bd059e4274a5880212a02551c9e9895107462ffa066c05700be005c05f882d021a0334805410d896a5bac76e82930bc6068495a4057821a071402f8017105a02fc066900b00ae0714a7185f90bee50acaeb8293096a1b7c3834057838a033402b805f002e20b405f900d038e507425a919e838f0a4c167963a838b015c02f8017105a02fc1498099038a067484e94ef29e64af484f90ab048a402a0e2c49b0c4613d202bc057021b017c00b8293021a0ed406e882d017e071425a9088838b20b41b0849d168231cc5d08c290b2e5a0cb64410d81320674271863d03a5015e02b801703c1015e02b80cd00be005c41680bf05260b3c068900b096a09e4b1d85e3214e420c2a5849d0192302c3f38aad1661033604382cf01a1015e0ce825d002e0264064805f105a02fc14995e8802f015c0ce8099074a004c02f829329f6005c24e80cd038e03741e085c121da43dc15f86b30e0a02c487d824b09e9005e02b819d074a53ec14981c501a23b5400b83c7021a0b6439b83412351005e02b8099038a034476a8016838b015c0ce809900be0a4c0bc81c50192079412d80870849096e00980eb01de029c24b96f31bb206dc270906883cb026406483c105261b843d787b1255a200415081e50286096c1e3810d06da13f41bd425b806613f429b41c5838e015e0098057038a18b40e280a101a253c4b0896b30526004c3a985a10806021c5d083f1012205bc50041c580ae0a4c00994f10ea6017c24e80cd09d1015e05080d129e24ea4b59829300261d4c02f854f038a2e745d680571f5e2f4427287b0838b029c29d80cb08ce30fa02bc0a12a0a0d143b9805719de1fb416d93a4802f067402f86e10066005c16c8d290a61017e12d8293038a004c06e835b019a1344068805f010e100c16085b88807118ca7842c189a203441ad825b038a004c02f8087019a)) (q (ReplayFast.packedGroup 6 0x2641d28013037e59240b48685281a39843c28e928153005414b83c901de5414a7880470b420e940df953d0e8a1c2c3a796b32c221a142ba940d0151046607785a10231042e8148185007903f605080ee81f7051409340a780ee4c8204cc10b0136026400a80fc8133004c97780a70216005404c812707ce0f0407d410b82160284028410b8b42042c08cc5c50a8a177a086c5e5021a1192085c10b0bca026c087c465010e043606c80028217021ca789505008e026c1d28013078e042c2a5854508ca0f6c0bc83470e6e1dfc9bf8ba7028a45c2085c5a129e2541404d80130e8a042c2e285de821711940438ba7028a043c085810c821f042c8b5410d810e060c78f8f2319222e9c6338c710b7a58bc2ca8885088e13ec3ee410b82f258449c44109810200f40c08188813700540f580a1268e4b7404d84750bc6042408583c900260f7436d80dd0e1a43fa085caef06aa54f2084d5650b5a0e943b784e7002a07ac05092dd268e18cc3ae81bf0482213439c9237052e0e0c14093d30e1e0b8204dc01525ba16b43ae83a5037e0adca3e9527013604241e3953d29ce0a5a084c0152aca4b742d683a528fa026c3b7875d037e395caac838e81f758641ef40f38b3e176a069c0d32a1503be00a82ec80bb07ac00a805d02f21b2c01a812d033a0d641c6829c80bb1b2c0f580ef05ee223408c81c3006a06a42a4824d04060cd41dc8755015a3a34302883500ba200440b85d481df07ac01980c0806f14cc2c98107097216ec0dc83c50be25b5c4d989a70fba1d043db886b0396135c0f18625006e0fcc3cc872081d70f1413340d58a8a15440918023022a154406889f32c26154406884f90a96012406a96050d5a4e541b9837100ba1bc4a4286110b8e5614a529421085a1c1c36f828700ea0cb424f40d582460452060c19d02320934075854904ea06b4075819d01aa042406081352b0e008c299814e818309d4084833f07220bdc4f985ad075a1dbc9a387190d2203cc42c80ef07720f541018605018220d2077c36d077a163c05892ff041103ae0e1824d033a021415981a907721b2c1ea88350f6e1d242be8e890b1903560ce80d5056606a4365824d0d760f544198835255a1edc075930f07c248b422f40eb981648b42d940d585ee0214ab28de512c902de17383fe8147137c07d40898146117201ac035002602240f589f305ed022601a84070966042a01ac0350112168405b4089806a004c0864035806a067401a815b0256046c16983a929da004c08e8294806b034406a80ef006a021c04480eb0217004c14d40eb8b420fc404880d90895022606880d501de00d404385c700260f3c1d7829b00360d641cb873706ed00d604485c70026029c01a83cf268207dc38d80c5027a14bc07587b3046206840ca4035869e40d419c803481df004c06a80d1021603bc1a78259010e40d43de88c300da07d42e482a681df0344009810b01aa03bc087838d2069043e3de889d118503be009835881ab035498b81930b8e16844bd80c5027a040c06880130536043c38d852f03221f2c3da80ef092e101a087c10f06b20e5c07490a081ab07ac00980d102164b7414a83d1009206ec06980d508de0b641ac82c683774ac40f9856703b2247483441a180260e5a0c9c5a10b8e0852044c08900da247446193168113171ca2e81f700d60dc4b24403b8076229c45692f30fd20cac1fa821302120222096c12d0351063e244848521e905ce06f93050649052e3678e048293052c0a441658b8a506c005872482970bfc70941499bda384434f8cce8147028c2c141478bca000c489813b81b231fa097c4c31b4104b608281da8167165c75c94f90165048e00a8b0d03d60344591812d00a22ca42518122825b07ac2ce85c703cd048e5528a9115a2032c09d40f581ea4fd2090c485090e446a057c015025a06740918015025a048430286cb009206a409780af017e431a096c015009203440ce810b06b24714090c3df093a1812024c015096a01241c482f6809312d42588605096a12c40908049025a06a4097c19d0eaa0cbc1598e5f0f6e20d41ea83b906d904b60ce81228093048425a819d0962048c02484930eaa13d2091c5290eaa16a2024c4b5033a12c40908049067a0732090c4b5033a12c4068810b039a12d40ce8358823b123c0b288f8822b188457d410f896a0d641cb91c4807300e404840d781ae1142025c04b08e64dc2086c19d0109038e12b80b881b71c5c3a540d98572315a066c04b087d030e372850a816b13349f4883f264614fa039c0dd01b601ccb7540658ef2324a031c76b0595017e32f86ed0dea49fc11d925e80ab088c02a926b0a1a49ea02ac50304c100f681a91c70306458a00bc4b50375005600b80330966167402a85e1002a00f406580c90066005cb6a82930b8a349c061846480ab00f402f8017006607ec1498386807b005c0198459002e5b542328063002a017c02a8033096607ec14980b5019a0f1c01e82a307460d1c24580d900ca015c03a826304160b94275881c81b3018c14982212d7e0a4c11088a1045e10341a383a3078e00cc00b82a309661674245847f05461aaca10957a807b2bac56a8a87007a2afa066c0b5002a005cb6a846500c6017c01981fb052605c4b2b814b064e2bcc56b803d158102d600b96d508ca00540a2803303f6) (q (ReplayFast.packedGroup 6 0x394074902281eb430c80a90dd2126120c86c40d78bca19743a587170645007600e80af00b700546d6401d80b60074068405b83ce02ba00ec26b07a600740578c03023a006c134805b0eb602bc24b80170066008c29785bb01ae366c6d3840b0975035e2dd875b1b9e37ec2059602803b016c5bf8dcf00b602bc13980bf04a6005c0118497003a36b2018c0d70499007600b85970eba0f142e196030f9e1edc66892ad106a3a3407a96012b8e17c40a5832f1a4604f406280d1024e31c401981fb006215cc6a7825f0756114400e8a0f2d3a045ca35932d098909ce129826884d7016c5bf4253802a02ba058c0fb03c9016e02d849701f6076202dc0af002a36b4048849700b603440df83b9056e5b0c3ee92ad100220cc6e7877d1c261d741d6934719a21a4405883931d1a55dc13587a704e6348c129888f1a9d0ade0f08c0282871e0c00140af828612a405741439bda128c6e7405b80b600e20a0c1411b0e050c6064263a7024ce41a68262856b4e9418a8912830f061c81c42b386ae0cdc1b142a7850a073a150c7791c250a7e1ac808520690a6608e810e85270e04358827084eb03bc0874187a276061c8e242738a2a36b2138c3590a0e0d5a134c4a71b59099e44682cc84cb47dc28091e484c74aecb4c42618e0a04620afc14f0306076a045c08b0802053c0c1843703f6149c29281612c6102be24e8e0e8117053c0458119011a107c21b824b23ca05e427c814f01f209740cc826102be05840c182632506455c29e887d0fd24d1491480af048649540059623279a0a142bc85f7297a097a057c4f9250609949438643015e1854a7142658642495432380af0c2e5404942426382f213e40a780f904ba0664130816123c6186c267853d110222b479e91512c4609ec31f915b015e19bc371824922b254048a44261a4ca49ac93684cf22a5092e0a7824a84bb10ac12740af815e14f212dc3b318310966180884f10b24ab43ec829884af12f41144255905a04ba11ec743047a03940739013201a08fc807424f829e0462079c20903ea1074277402f805e072c3319608806703cc019424da5f200ca055c0ab006505960b2803281ab0354019424b84e600ca11cc457006502860508032845f41ac019405780ae00ca00bc017006508a6a44803280e701cc019407d80fa00ca111c453006508861718032842b20740194213a90a00ca103c2070065083e2b78032841b0bbc019405b80b600ca0d1c1a30065082e3618032841326f401942038de200ca0fdc731006507de31d803283eb545c01941eb84e200ca0f3c2cf00650406080803283cb0fc401941e38e1600ca0f0c4070065077e22a8032805f00bc01941db871600ca0ecd52b0065006e00d803283a7245401941d18e8a00ca0e7ca0b0065073638d80328397182c01941c9aa0a00ca0e3d6eb006507161a2803283875b6401941bb9dba00ca0dcce91006506de7568032835b177401941a99d9600ca0d0d4f10065067ea7e8032833b23740194195a76600ca0c9d373006506269ca8032830b4c0401941838b8a00ca0c0c5d7006505a62a6803282b7152c019414f8a8e00ca096c545006504ae2cd8032824f1544019411d8b8e00ca08dc4af006504662f18032821f1784019410d8bbe00ca085c5db006503ee2d0803281e3167c01940ef8b3a00ca067c0330b360bea064c6d50065030672487471b2d02be9928674810700cc2ba856d000a177a01dc72709b5001605780c100661d742a884350a96106c21984af084e1cdc068813501923bfc002808701063d643388f5f1ed6189c01d939281931d7439b8e8f1cba0fb407840c1806615442a28435009212bc06886d904821794732875d021d02be3ae804900a20b32042c39705e101fe8e391630a06470a036c0710ced015601181710bca0152034c1090215018e18482490476460a02ec6350065010632d8aae806707ac019805d03d60304365807f0a9201042d38085033a0d64093827900d2018c011406989f212f42a18045011e22e491f807100da43c48d691c322c60324065814300d1021603f805d033a152436581eb01820d6481a8049010e471428984c909c6039c1c883b70ba2067c4198543255a27fc01e404180fe06741ac807f0a9204b436581eb226a02140238041214240d407480492389021603f819d00ba1b2c2a4812d226a4e748b182f7010a03ec011408583d6030406780ae80ff067402e824d010a0acc365835080c71d340a2916280a303bc07e805129e2541404c809b00260464232807f00c20514031810d275206dc2a58744821b011c81480f727124dfc3e486352c21018e1d280131dca0f8c151834700c5018600a83a500c204fa070d36d01c1018607785a1021a00540df8013074a026ca78950501fa01fc14b804700c22e9c3a2870b0d6e1d3c9d4868502c615d4a73830d25ae4d4402c410d80260e9404d809901de54142d080fd00fe00542a5810d068e018439b81b706ca414c3bd8760821b005409f40a98ef6306203fc11901de02a42f28015052e0f2407e801302e2026c23280512a0a53c42d08099074a06fca9e806106aa0b2408d9611095e183ca06828304fe0a04021807f087204340a08785047104368b085e522da08fc09d800280ff17940b88465002a01fc001810d08421e143c187430dda40ba08dc3550792) (ReplayFast.packedGroup 6 0x105408c407980fe020c0f3807881070a6c005807980f201c44614079811601e404181d080cf03bc033408b882e196408d80ef0116019e033929f0d4a19fa045c421082e046c315865503b5020e0969305122501fe0c28573023609d203dc41120dd01e608d80570ae609d2039c51702e10196b5f936e80a7014c02cc015025d014e6f68df50ef237ca027c603260d013662d87811925002e093800a8073303c0638c208017002c08c402f8e1a06b2008c0af01de042a005c01101f202040f384970016077caab81a9074e068c2d795d707b60ec41e480dd279a10dc01786db0cd6550c1da81a721fd00be33583b5174259c4627400b892e002c008803901f202040f38465011a046c215841f086e01341d18297257a09bc080802f02ce058c1e29543029100be017882d058e07743bc8dec805f02fc35b90a921a2140c017850121360c84902404d802203e40f3813e80970dccb2d40418792038c148403b99f202b45cc402f900607b486d90d1219a42fc9998f14802300ec020844302361104008807f069a554ca5582472d690046107803b0082110c08d8441001600e40f38011023a06740d181c703760f2c0db81510596012c02694ab005e013c362826f054e1adc2f2932f01ea04ec3c180c102061a6402c402f80760104221811b01061104005803907fe04e42fd81b5169a528a008c20700760104221811b0882002c01c81e700220d2caab94eb036a06cc35b80bf043a0dd402781530422029406e8285005e411c0ea401180161794107803b0082110c08d80830882002c0f3821d00a606d40d783d907ae004403296c500e606a43948b4d071e1a2495440738882087403288df0f2a051a032c1c508ca051c001807904f61e0c13286e90449014e01d800b04460714232802701ee05dc03c81468083002c01c803b023207ac2098041069a0d2c02981b1260a0194983800d2bea070ca4e814680cb17dca4a814680a70f5c1ec834b069a0464041820f00164c1401d807b260e180c2fb8b4d071e01340dd80110436051a026c09f04fe01ca020c1eb00164c1401c803b036a06cc07b807b01be01040bb81a3079606dcaa98139009a411c6338c4b19222d1c61888d318f101061e3832506e653aa01dc03b011601041a581b302ba002c01c955708ca0f1c0f394eb03d60dcc05f86b7064a4f7c98180648083074401d808b03ce3d140058039023210a405f804103560dbc0d4846504c6070c032942926aa014c09c95f280cb0814230816680a7002c01c942926aa04e4b164041801600e405f81e71e8a04740d181c703760f2c0db82cb04c601049819553052e0404a79805303360194902869b046a030c136408b8016195c0f3876b0cfd01963c1813b0182414411a8699031900ee20e81188017002c105814f00ca04ac03f8195097a1074214803b01921c3c0e540658016079c0b4814f00ca0d34055952107b20f5c10780f30252022c18e8113052d02ae0058065069a003ca79808b8442053c050811901e602fc21486cc80cb002c0a7824f083a019432b820c80cb0284032800b03ce19fc318814f011606cc1058263036a0554b70813880cb002c0f3867f0c62053c04581b302c2120410582210082098c0da8125023e011c01790510efe07b486f402f90fe1a6a005c0fd02be02fc005825d0016057c0a784f902f2092c997819906bd002e005834d005e08741a5820b029e07d40cf856902ca0194489877e80cb002c1a6802f043a053c105819f0e6e05e408c9043240246a415d841323d100be005834b0416053c0bc844128360194055802f2a2202d48de904323ba262c90040b58016053c220834b069a0194017820b0efe0194055800b0696053c220941b069a53d448940658016053c1a6820b02f2066c12b873700ca480481e91d9016a47da032c14f0882082c005834d0336095c39b834b283601940a64159972e1de45cc414d88b646f4821824518f101960a7820b00160d340cd82570e6e079c0ac845b1c4e1de4712400b82be01940a7800b00fe06d4111844129565b82032c00b03ce053c15781b31d86148caa983c9105e03740a6400b833e053c0d98161036a082c0f380a101ee060c09c804f009a110428e800b208e322c0328c90835b0f7487f41698ada020c0d641298232107410641039ae21d1c6fa407f82d204a4081834d00fd06c616180f90361040e0f3826680ff08e495d405b8e26194200ec05b1c2a1df47098cd10772079c5868049003a300c0f08b7f015a0e546a7888d1bf608cc1a18c70803b1df47098cd101e20ee40f38b0d009200745bf80ad03b20e547028d4f006e22346fd401d8efa384c07883b903ce2c3402489f31b9e007403f92ad1cee0764702407f99a2079c58687af1f3e31c201ec109007a05e49cf81030232107c03f822f08ca0244446829c8597077c232414d8db61c341ee902122364494895814d22210b1605f82c4858f0b1c41680ad16ed0b1e4168cc6858b095480542c181ba1c3480b42bf890e439a146c28d039d0ae6211842f087201240f386e1010a47048e490a1238a10248e142b783ce034406a81b8856356acadb874a84e7122488a426b890a123488b4269a1ce445c182849d0e25094e51a84c083f70f1415885f0832f01f4983807b0659055e0ab88b90885052e3698196822f195408540e98ac2)))) (q (q (ReplayFast.packedGroup 6 0x1ec06c9277231a12741824019801e506c00f8019006a03ec01f804903ce513c038964906ea0a440ec806c803f003c0f38371003201c4b24401983ce00240688035016201a2007c0b1008200a400c8009006a00fc02481e7009e003c1ac808500fe0a1c00f80d707d605bc04796b300ed007e23481e8801f00fc0208029001200d407d804903ce0ea4b24800f003e05bc02ad3891905007e15183a903ce002406881bf003a00fc02481e9004a0a0c01882f5013e021c73e400f875206fc3b5800f03e20dfc17980bd28d60332007c00f003e05b2027c0b1008200a400c8009006a06fc01f804903ce50a49aa944f04fe0a14255936f03d202543b5804f06b20b24a0682d526960b6c05b8293087d013e01f804903ce4e2cb2780db026e056c2c240418046079c00480d1006a00740248357066e05c42f280ab0082513c03d80d918ce127493b4041816a09a42439186805306fc01f804903ce0dc41be8381079a129419b8289051601fa00cc00d0162002401a803f0092079cb0880410032056c9a5802906b2021411581e92a4a035c03f80db0cf6055a00cc0092c2203ec00c800d03ce2322020c0092c22003400c80b103ce00d4255874d00820024b0880fb003200340f3815b11910106004804903ce110c21e86fd26960d64041402983ce0152004c009007e0124014857300ae013ca2c89f303ce24a405d82f5011a0a1c03e923f0e0e01040de9068811b00740248913085e108c32a86fb011902ee0248701085a1952053c049047a0bd203bc04906c500a607d8028809f012407d810f009e00d4ae680490caa1504004404f807e0a14144803503ce513ca1489f300921c04a8080a7030602ec2218077009e0bd205dc03526aa50a407d804903ce056c46484772c3d029e0dc812d0372012435586a5006a079ca2789f301f606fc25580a7087e11ac17a8007208e180c0fc8270814f029c03b841526de11ea05cc02303ce01ec37940a5850a00fa034c17100d101561ab833700a9027e24e812e80f70d5c19b85e502e2021c03d409583ae52041ac83e481270074707408b8bca050a041c08500ff007403f926904d649d203fc12104e649ba027c04f000d01e60058122808f011cb6580b880d7146c984406787ee1592032c3cf11b23f7a031c12708e1017e34b88bc80b7008c0e2846480530124087400980920462003c1d1000e01e400480290083046c21f402982360024003805b0082017c1e381eb02460fec003800900f20ff40ad8063050a09f4116822b050e52c40ff82ad08921a3caec831f08ee068412f813500520aa432583d9220e484c0c34063808207ac09180ef00c60a6406e4063800e06ec04382c080bf010402f8015052e0a14143812d0bca07ac0918009000e021c00a8495000640e482086eb0f05017e003800900b752c448940418536002400394b11226016c004804080b70fec08882948083001c0f5803f0e0e0a1423b82b3002a0aac05d400980120a6c0968695023610b40ad80ef008218bc0e2810f25ca1952020c2bd1e8a07ac0968123023610b402d800701de01440878573023a195410a817127de019414b80410006011c3c1817b0dda1c2202dc00703d618c4004867f023604b432b9493053613b410b821914a2080409181c503460af41f58f0f2852286404183630f060cec015c4a31af10026024842d0011001e0158007007f005414a402b800e0a5a004c67b0cfa019a003c11b01de076400381cf000e046c07780090872064a004c1eb00d65094142808b0cd5001e0f5944f03d609e43a6808b0236113c02f815b087210bc052803f002a048c02d806f247e09f4a1288c309ee00ac04a81fd2e2a002436e81ef04924554863918724ce024c003883b1e31002610a857f08fa07ac09183c900f2002423281c50d5e50ec061400980c60394004824921c605f48744009a23a444c87380092229018e0318249212e431428690ca80c7437484c850d219d016e0f5803f002a046c02f843904f21d340458079013e25d404a865f00b60ca49c583e501c1016e09185e500c6443402d80c101ca1bd4864405b81560394243805b212d018e11d824904a6460a01fc1eb00be10e413c874d0116046c03c8063007e230c91f829b0046007403f87070516035c1948337015602d415f9186816b143410f8487223902ae8c2878524e101fe05d86fb0cd2089ca9285e480c7017c217807e80bf046c02f843100c603bc412811680c707ac218808b02360f240fb81852a7a4ada02fc1eb04f21d34045811b00f203bc21d85a307f248fc04780ab016a048ca58865f012a018c232849101220e9c16e84770fce017c32e8329018703042518e0481831e0c7018141181a032c875405f8122089c02f95252a3605045c48ce5078602b484640b580f2022c0f582790e9a046c21d85a3247e0fec01180632bae52f40e940ab802a52c403180228117046c08c81eb023603bc217808b021e15cc0c2809f80a24ada045c1eb06ae022c116809e814b16047748212813f17dc0f5842f0872046c03c829b29c600743698203030a1ef4046d4e12992121c4b8408b86b20d5c15183cd025a10bc08d829b01761d2c48c847c81071584074908b01ce4052031c30900c60924121921105fa483a031c08300c608ec92d850324ad020e91a92330a0645f203cc11b00f2) (ReplayFast.packedGroup 6 0x4ea411c81a1245500be0108241030200940c18079001615dc2ba85730ace05fc39a877500061dac18b941712260144250945300d6046c11181c504ed003601083c70056003c0008181030601e4005936d004e01f40368677065a05fc0068051112100ae00b800f0002060401280210016060c08e857107d605c42558319062a0c4c1208003008e033c015802f25ae4d44290891300ba2e9c6458c7100630944633402f804a00841488051005d005e00780250042002c0c1811d0aee15d400b83eb02e212ac18c830f06260904001937f008e07241ec838f00560a04017c0e30eea1f12015c11d0db600ba00bc0010302008403c800b00a2005c120813502fe107c0008181004201e40058051002e090409a817f001e10ac21b808107b204742b38027070a1cfc018802b181602a439d845a8057000424b8025004201e41e281fb2a861ba47074017804a10140c1802100f20474225839f0072007c6c0400f800206040c1802100f2002c028801700564e7c09a82410bca003c20f8026805700840288181030601e4005811d07d64cfc0238174802f06040c1802100f2002c08e802b07d605c400b8241273900ae010804b0302060c03c800b0ace15c4084803d13f6011491f841f004e22242f2401f81d600da000c025004201e408e8001027a051400d803b003e3064251802b0316253c0d48770803f04f40108025030601e408e936d0056007c06e83bf062243fa00fc0250042060c9b6802b04820f1c01a804b003e0c8a01ac11d03061dac18b9417174a1d8410b8043006a244a01dc11d180500ae2518660803700840058183023a1e142254001804a00840058183023a10140008171011600ac8b440018042002c0c1811d000212ac00d906900a201d200dc0210016006a018c18307dd00060188001205100d6010800b023a513a000d169015e113c010800b023a04642119167289e10e421790e522da459424386f5000100ce1208020806304640108079010e0264005815b048204d42bd80210016060c08e913b225a039c25590e0804b0094014c0091c89009670a8025094600840288183004201e471a803b028a03b2012c11d18410086004829a803b0354031401b823a060c023401980120b3200bc571045210ac0ba400f80f2071c22587852052021c09d4009802a01240078275002e012400480bf003a027c12a90a6801f00640248573023a04640078057003600840c1801d007e012400f808c8043005c17a401f850e010200dc1e7002e006401f944f05ea0a14489400f83ce04740078359007e0d5c1e68577002e006400d944f04fe029401a82f4803700fc00c81e7001e0d5c1e683590546005c2bb80090092052c00d80bf02321bec14082870d42007c217802100b1007e00b8019014d006e0c1801d00921c1c01282b1032d005e01f81e7001e0d64004801d00921d7407880312c260eac36980bf05ae129413f8119004a108c834400f807e01240f3800f038204741e8801b003e00a419b82a3009e1d740788017006600c4b0983ab0c06022407f8064809f0bd40f3803f0012003c1e8811d003600a419b82b70686021c6e28b69196e36cc0d295e52cd6041c06287d303e6396c118813d06f20642014c1e70052013c02a80870229015602780290102007c007811d003600fc1e881c100321d74078801700620934b0986a30c061b4c02a80d3208e1134a8083690b0501560249305050a01fa027c029010200fc00781c107a2007c08e800905ea006c024875d01e2005c126961307561a8c05f836304fe14e41524029803e00740248029009e419424e8054809f007c004801d0092079c95b804f00ab0bd4b098c66805340d401f8019001e0124014828d0e0d00a6007811d0036079c00482790fce006400f801d0092575c37d82e90052197c207848500aa108c0e880332785015690d926d047e491a014c03f001e0f44024806f050a07cc03f80292609013e24e882d218d007e0f3800f023a021400e80490312043c8e280ef093a0162007c0090092079c08c815b01aa003c1ae8087053e4adc15c400f8012079c024811901aa056c1048019003a00fc007817109560fac99f801f004a1b443698097008e061c21f809f05ea0fec15a94bd20d1011e13c874c801f01240f3811904120074007944f0846013c19b91c52386121c878400f808e079c024811901aa082400c803f017217b41e6801f286e003c21f866528420152023c00903ce012408c80d502b6082400c961709ee02e400f843f26be4d54023906880ab52c4174404f807e079c1e69437141e593cb8a870f05d501061429305004900d63508912805304b40b5941b003201240f393310885006600c842104c1006600e804900321bf401240198032079c130843900120354096842d02b619ec00e804928524d5425581330e5e4e3c1018031042a0bd404f8618804b1a4c0c7830b21fd006608e8009009204640c480d5021e10e417a80ef010e0b12007c32f07320212004c00f03ce00641ac83a9001203ecb5d400f83ce00641ab835905460ea401f800f001200d407d80b1260e4c2401280550f910066007803501f600640f2801f807e0f340f39305003e12ac1a9822702e5007e982803f079a079c0f4938b0cc6036a00cc00f03ce00240688035003a012419b8019084604b44cc80730046)) (q (ReplayFast.packedGroup 5 0x8403c80cb0012128cb1787e10f6a17d401880068013008400281a90d22068c0068079000200ac00b82590006009a003c021000a06a43488001173209646fa4005800a03bc08d8024800b00040038159000e014c0028237096d001e0028053088e0124000803f005602cc01640058046024a001c15b03a1000600684f901f606fc000801303c2073400280191d8e4d1cab292dd000602740174001800201840048001800214bc05081bf001a004400a801b008a00a400c875d1d8e4d1c003803b00be027402040078eb6003401a850f118200cc013872b000e002a00dc0010022128c006852f002a032c00e962f0fc21ed42fa804c802b01e40a2962f2ac20052008c093007a385404d82a0801b0034232801f00a2006c0498029007e00ac1d08011008e0f14b07822100a5004600d803f005606ec062812d0442004427880528037010c02784b70442014c34e801a809f004c02340438086008c028804f172e18dc1e28e48809f128c02880cb0ef24b1c5cc40239c261de470a401f80320036078800d003e008a01ec03d0125012e6018bf9177a08dc59b403d9b5a1e0470a400d8136068c0d48691001a024c01e802b007209641108026801b068c02582210019003e1ce80ad051e18da006ce05001e003471a404b83521a440d180f10096007e096801e809738140078c0f04b23782004c00904b5012600480ae808f0024054404580122c8a021c0090995000600081e28083000426e403f8012390a01ec0091c5d00ee0048e1e8073002460c40358012370a019c0091abd00be0008582805b0024679402b80122e42013c0091bd90096000810e803f000408640118012000424b80108037002435b80bf265e42b200bc0091832387c5c8801f1c89005604c8e0b0391003e0488b8a8017002464540038e22028a000c017002a00240c185670002124402d86330042024401280790016000c007815b08da1ce409a92d90eea44fa007c1830002008400a809100f2002c08e800f26aa50a425588b9026205fa007c18300020464048856709223b6402d86330ae6003cada81850df1003e00d80210306000423283a7001e0f1c1ed80090ace124402d85770aea539c344811b2551006e00481830002047426a4017802a008400783c70012060c2b380010922016c3198465074e4db4387873907b6056c08c831900590056019800f830600047028009030600040488025023a112c3c1839f001b303c1e2863719cd00060108015004a060c08e800103021014015800d0896179400d8027007235e420088850236040a006c02b002e003c000800d005b00841208181001600b4017811b04f2) (q (ReplayFast.packedGroup 2 0xc6018b7f1c2a17c401b87dd1bf61edc4468d4f020a0cc46684003804200140d18001000e2cdc01c81c50e32003403c8bbd00960e7400180671815001e000800d004201e4065962f0fc21ed400484a30bea2d1c003800300420014004800d00f258bc3ee886b038a1c640d486910aca003c66e4007801a) (ReplayFast.packedGroup 0 0x68001004201e400287630346)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33215 : (runProg 6 (evenMask 217) (s33215,get4 s33215 0) p33215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [12] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h8 h16 h60 h64 h72 h80 h84 h86 h88 h100 h103 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33215 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3528,Z6690,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4594,(R (R Z7476 u16 16) u80 80),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1765,(R Z5288 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2511 113),(R Z5823 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z141,Z3730,Z6881,Z141⟩,⟨(R u88 Z1178 88),(R Z4905 u84 84),Z7728,(R u88 Z1178 88)⟩,⟨Z1975,(R (R Z5407 u84 84) u127 127),Z1975,Z1975⟩,⟨Z2681,Z6004,Z2681,Z2681⟩⟩,⟨⟨Z455,Z4138,(R (R Z7079 u16 16) u80 80),Z455⟩,⟨Z1381,Z5023,Z1381,Z1381⟩,⟨Z2197,Z5523,Z2197,Z2197⟩,⟨(R u88 Z2879 88),Z6184,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z573,(R (R (R Z4304 u60 60) u84 84) u124 124),Z7321,Z573⟩,⟨(R u93 Z1492 93),Z5172,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),(R (R Z5690 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3273 64),Z6350,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,Z6744,(R u65 Z29 65)⟩,⟨Z941,(R Z4634 u103 103),Z7517,Z941⟩,⟨(R u100 Z1852 100),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2528 49),Z5848,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,(R (R Z6935 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u29 Z1267 29),Z4932,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u8 Z2039 8),(R (R (R Z5428 u60 60) u86 86) u124 124),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2755,(R (R Z6042 u16 16) u80 80),Z2755,Z2755⟩⟩,⟨⟨Z497,Z4175,Z7148,Z497⟩,⟨Z1406,(R Z5050 u127 127),Z1406,Z1406⟩,⟨Z2233,(R Z5562 u103 103),Z2233,Z2233⟩,⟨(R Z2968 u60 60),(R (R Z6234 u16 16) u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z600,(R Z4356 u86 86),(R (R Z7404 u16 16) u80 80),Z600⟩,⟨(R u29 Z1510 29),(R (R Z5200 u84 84) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2359 109),(R (R Z5722 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3335,Z6436,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R (R Z6789 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z997,Z4667,Z7562,Z997⟩,⟨(R u100 Z1868 100),(R Z5340 u84 84),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2576 49),(R Z5868 u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z298 u86 86),Z3850,Z6967,(R Z298 u86 86)⟩,⟨Z1330,(R Z4954 u86 86),Z1330,Z1330⟩,⟨(R u109 Z2116 109),(R Z5476 u86 86),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2796,Z6088,Z2796,Z2796⟩⟩,⟨⟨Z517,Z4211,(R (R Z7199 u16 16) u80 80),Z517⟩,⟨Z1427,(R (R Z5080 u84 84) u103 103),Z1427,Z1427⟩,⟨Z2269,(R (R Z5595 u60 60) u124 124),Z2269,Z2269⟩,⟨Z3011,(R (R Z6293 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4427,(R (R Z7434 u16 16) u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),(R (R Z5221 u86 86) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2397 45),(R Z5746 u127 127),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3422,Z6544,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3688,Z6815,(R u1 Z100 1)⟩,⟨Z1113,(R Z4708 u127 127),Z7628,Z1113⟩,⟨Z1947,(R Z5383 u84 84),Z1947,Z1947⟩,⟨(R u113 Z2614 113),Z5968,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4062 u86 86),(R (R Z7038 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1353,Z4975,Z1353,Z1353⟩,⟨Z2174,(R (R Z5493 u86 86) u127 127),Z2174,Z2174⟩,⟨Z2840,Z6136,Z2840,Z2840⟩⟩,⟨⟨Z548,(R Z4251 u127 127),(R (R Z7294 u16 16) u80 80),Z548⟩,⟨(R u29 Z1471 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2304 45),(R (R Z5650 u60 60) u124 124),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6318 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z724,(R Z4524 u103 103),(R (R Z7453 u16 16) u80 80),Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5254,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z5804 u60 60) u124 124),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3464,Z6608,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3536,Z6704,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4607,(R (R Z7486 u16 16) u80 80),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1789 u36 36),Z5292,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2515 113),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3737,Z6893,(R Z165 u36 36)⟩,⟨(R u88 Z1182 88),Z4909,Z7748,(R u88 Z1182 88)⟩,⟨Z1987,(R (R Z5411 u84 84) u127 127),Z1987,Z1987⟩,⟨(R u113 Z2714 113),Z6014,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z475,Z4147,Z7089,Z475⟩,⟨Z1385,(R Z5031 u103 103),Z1385,Z1385⟩,⟨Z2205,(R (R Z5529 u60 60) u124 124),Z2205,Z2205⟩,⟨Z2893,Z6200,Z2893,Z2893⟩⟩,⟨⟨Z580,(R Z4318 u86 86),Z7346,Z580⟩,⟨(R u93 Z1496 93),Z5179,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),(R (R Z5695 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3280 64),Z6386,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R (R Z6764 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z962,(R (R (R Z4639 u60 60) u103 103) u124 124),Z7522,Z962⟩,⟨(R u100 Z1856 100),(R (R (R Z5319 u84 84) u86 86) u103 103),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2532 49),(R Z5852 u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3795,(R (R Z6939 u16 16) u80 80),(R u8 Z250 8)⟩,⟨(R u93 Z1292 93),(R Z4936 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2046 8),(R (R Z5442 u86 86) u127 127),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2771,Z6058,Z2771,Z2771⟩⟩,⟨⟨Z501,(R (R Z4180 u60 60) u124 124),Z7163,Z501⟩,⟨Z1410,(R (R (R Z5055 u60 60) u124 124) u127 127),Z1410,Z1410⟩,⟨Z2238,Z5567,Z2238,Z2238⟩,⟨Z2978,Z6254,Z2978,Z2978⟩⟩,⟨⟨Z607,(R Z4363 u86 86),(R (R Z7408 u16 16) u80 80),Z607⟩,⟨(R u93 Z1532 93),(R Z5206 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2363 109),(R Z5726 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3352,Z6500,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,Z6795,(R u65 Z67 65)⟩,⟨Z1004,(R (R Z4684 u60 60) u124 124),Z7580,Z1004⟩,⟨(R u109 Z1905 109),(R Z5347 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2586 49),(R (R (R Z5872 u60 60) u124 124) u127 127),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3866,Z6986,(R u8 Z308 8)⟩,⟨Z1336,(R Z4959 u86 86),Z1336,Z1336⟩,⟨Z2138,(R (R Z5480 u86 86) u127 127),Z2138,Z2138⟩,⟨Z2807,Z6096,Z2807,Z2807⟩⟩,⟨⟨Z524,(R Z4223 u103 103),Z7206,Z524⟩,⟨Z1442,(R Z5088 u86 86),Z1442,Z1442⟩,⟨(R u100 Z2277 100),(R (R Z5622 u60 60) u124 124),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z3023 u60 60),(R (R Z6297 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z692 u16 16),Z4450,(R (R Z7438 u16 16) u80 80),(R Z692 u16 16)⟩,⟨(R u93 Z1581 93),Z5229,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),(R Z5790 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3434,Z6556,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,Z6833,(R u1 Z104 1)⟩,⟨(R Z1118 u24 24),Z4716,Z7697,(R Z1118 u24 24)⟩,⟨Z1954,(R Z5388 u84 84),Z1954,Z1954⟩,⟨Z2626,Z5974,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z366 8),Z4078,Z7062,(R u8 Z366 8)⟩,⟨Z1357,(R (R Z4988 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2181,(R (R Z5498 u86 86) u127 127),Z2181,Z2181⟩,⟨(R u64 Z2845 64),Z6146,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z556,(R Z4258 u84 84),(R (R Z7299 u16 16) u80 80),Z556⟩,⟨(R u29 Z1476 29),(R (R Z5145 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2314 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3183,(R (R Z6326 u16 16) u80 80),Z3183,Z3183⟩⟩,⟨⟨(R Z747 u16 16),Z4539,(R (R Z7458 u16 16) u80 80),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5259,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2492 49),Z5809,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3489,Z6632,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3542,Z6720,(R u65 Z21 65)⟩,⟨Z906,Z4615,Z7494,Z906⟩,⟨(R Z1817 u103 103),(R Z5302 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2519 113),(R Z5833 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z194,Z3756,Z6910,Z194⟩,⟨Z1200,(R (R Z4918 u60 60) u124 124),Z7804,Z1200⟩,⟨Z1999,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1999,Z1999⟩,⟨Z2734,Z6022,Z2734,Z2734⟩⟩,⟨⟨Z483,Z4156,Z7103,Z483⟩,⟨Z1391,(R (R Z5035 u103 103) u127 127),Z1391,Z1391⟩,⟨Z2212,Z5536,Z2212,Z2212⟩,⟨(R u113 Z2927 113),Z6212,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4334 u86 86),Z7371,(R Z587 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5187 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2335 45),(R Z5701 u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3319,Z6412,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R (R Z6779 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z983 u84 84),(R (R Z4647 u103 103) u127 127),Z7529,(R Z983 u84 84)⟩,⟨(R u100 Z1860 100),(R (R (R (R Z5324 u60 60) u84 84) u86 86) u124 124),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2552 113),(R Z5859 u127 127),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3811,(R (R Z6943 u16 16) u80 80),(R u8 Z263 8)⟩,⟨Z1309,(R (R Z4944 u84 84) u103 103),Z1309,Z1309⟩,⟨(R u100 Z2068 100),(R Z5457 u86 86),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2781,Z6068,Z2781,Z2781⟩⟩,⟨⟨Z506,(R Z4187 u127 127),Z7180,Z506⟩,⟨Z1414,(R Z5065 u103 103),Z1414,Z1414⟩,⟨Z2243,(R Z5576 u127 127),Z2243,Z2243⟩,⟨Z2991,Z6270,Z2991,Z2991⟩⟩,⟨⟨(R Z614 u80 80),(R Z4390 u103 103),(R (R Z7414 u16 16) u80 80),(R Z614 u80 80)⟩,⟨Z1553,(R Z5211 u86 86),Z1553,Z1553⟩,⟨(R u45 Z2383 45),(R (R Z5731 u103 103) u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3393,Z6512,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,Z6801,(R u65 Z71 65)⟩,⟨(R Z1015 u24 24),Z4696,Z7584,(R Z1015 u24 24)⟩,⟨Z1925,(R Z5357 u84 84),Z1925,Z1925⟩,⟨(R u49 Z2590 49),Z5942,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z320,Z3877,Z7004,Z320⟩,⟨Z1343,(R (R (R Z4963 u60 60) u86 86) u124 124),Z1343,Z1343⟩,⟨Z2152,(R (R (R (R Z5485 u60 60) u86 86) u103 103) u124 124),Z2152,Z2152⟩,⟨Z2817,(R (R Z6111 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z539,Z4238,Z7218,Z539⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5101 u86 86) u127 127),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u100 Z2286 100),Z5632,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R Z3049 u124 124),(R (R Z6308 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z696,Z4470,(R (R Z7442 u16 16) u80 80),Z696⟩,⟨(R u93 Z1593 93),Z5233,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u64 Z2449 64),(R Z5794 u103 103),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3452,Z6572,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,Z6841,(R u65 Z118 65)⟩,⟨Z1161,(R (R Z4723 u60 60) u124 124),Z7703,Z1161⟩,⟨Z1962,(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),Z1962,Z1962⟩,⟨(R Z2650 u60 60),Z5988,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R (R Z4112 u60 60) u124 124),(R (R Z7071 u16 16) u80 80),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1362,(R (R Z4999 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2185,(R (R Z5502 u86 86) u127 127),Z2185,Z2185⟩,⟨Z2852,Z6156,Z2852,Z2852⟩⟩,⟨⟨Z561,(R Z4277 u84 84),(R (R Z7304 u16 16) u80 80),Z561⟩,⟨(R u93 Z1484 93),Z5160,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),(R (R Z5677 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3208 u128 128),(R (R Z6334 u16 16) u80 80),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z768,Z4547,(R (R Z7463 u16 16) u80 80),Z768⟩,⟨(R Z1734 u36 36),(R (R Z5265 u60 60) u124 124),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2499 49),(R Z5813 u127 127),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3500,Z6648,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,Z6734,(R u65 Z25 65)⟩,⟨(R (R Z932 u84 84) u86 86),(R Z4620 u127 127),Z7512,(R (R Z932 u84 84) u86 86)⟩,⟨(R u100 Z1848 100),(R (R Z5307 u60 60) u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2524 49),(R Z5842 u127 127),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,Z6926,(R u65 Z221 65)⟩,⟨(R u88 (R (R Z1251 u72 72) u86 86) 88),Z4923,Z7821,(R u88 (R (R Z1251 u72 72) u86 86) 88)⟩,⟨Z2032,(R Z5422 u86 86),Z2032,Z2032⟩,⟨Z2748,Z6033,Z2748,Z2748⟩⟩,⟨⟨Z489,Z4164,Z7122,Z489⟩,⟨Z1396,(R (R Z5044 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2225,(R Z5541 u127 127),Z2225,Z2225⟩,⟨Z2946,Z6222,Z2946,Z2946⟩⟩,⟨⟨Z593,(R Z4345 u86 86),(R (R Z7400 u16 16) u80 80),Z593⟩,⟨(R u29 Z1506 29),(R (R (R Z5191 u60 60) u124 124) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2339 45),(R (R (R Z5706 u60 60) u124 124) u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3326,Z6426,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R (R Z6785 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z988,Z4659,Z7552,Z988⟩,⟨(R u100 Z1864 100),(R Z5335 u84 84),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2556 113),Z5864,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3830,Z6955,(R (R Z294 u72 72) u86 86)⟩,⟨Z1323,(R Z4950 u84 84),Z1323,Z1323⟩,⟨(R u45 Z2084 45),(R Z5462 u86 86),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2785 u86 86),Z6076,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z510,Z4198,(R (R Z7193 u16 16) u80 80),Z510⟩,⟨Z1419,(R (R Z5073 u84 84) u86 86),Z1419,Z1419⟩,⟨(R (R Z2263 u36 36) u60 60),(R (R Z5581 u60 60) u124 124),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R Z2996 u124 124),Z6282,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4412 u60 60) u124 124),(R (R Z7418 u16 16) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1557 29),(R Z5217 u86 86),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2393 45),(R Z5742 u127 127),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3399,Z6524,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3679,Z6810,(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),(R (R Z4700 u60 60) u124 124),Z7606,(R u93 Z1083 93)⟩,⟨Z1940,(R Z5368 u84 84),Z1940,Z1940⟩,⟨(R u113 Z2604 113),Z5960,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3884,Z7020,(R (R Z348 u72 72) u103 103)⟩,⟨Z1348,Z4970,Z1348,Z1348⟩,⟨Z2159,(R Z5489 u86 86),Z2159,Z2159⟩,⟨(R Z2836 u103 103),Z6126,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z544,(R (R Z4244 u60 60) u124 124),Z7260,Z544⟩,⟨(R (R Z1465 u84 84) u124 124),Z5121,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2300 45),(R Z5642 u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6312 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z719 u80 80),Z4518,(R (R Z7447 u16 16) u80 80),(R Z719 u80 80)⟩,⟨(R u88 Z1643 88),(R (R Z5244 u60 60) u124 124),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2472,Z5798,Z2472,Z2472⟩,⟨Z3458,Z6592,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,Z6861,(R u65 Z128 65)⟩,⟨(R Z1172 u24 24),(R (R (R Z4728 u60 60) u124 124) u127 127),Z7712,(R Z1172 u24 24)⟩,⟨Z1971,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1971,Z1971⟩,⟨(R (R Z2654 u36 36) u60 60),Z5996,(R (R Z2654 u36 36) u60 60),(R (R Z2654 u36 36) u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4126 u84 84),(R (R Z7075 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1370,Z5007,Z1370,Z1370⟩,⟨Z2189,(R (R (R (R Z5507 u60 60) u86 86) u124 124) u127 127),Z2189,Z2189⟩,⟨Z2869,Z6170,Z2869,Z2869⟩⟩,⟨⟨Z565,(R Z4294 u84 84),Z7310,Z565⟩,⟨(R u93 Z1488 93),(R Z5164 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3266 64),(R (R Z6341 u16 16) u80 80),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4552 u127 127),(R (R Z7470 u16 16) u80 80),(R Z774 u80 80)⟩,⟨(R u100 Z1749 100),(R (R Z5282 u60 60) u124 124),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2507 113),(R Z5818 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3508,Z6666,Z3508,Z3508⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3530,Z6692,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4595,(R (R Z7477 u16 16) u80 80),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1786 u36 36),(R (R (R Z5289 u60 60) u103 103) u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2512 113),(R Z5824 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z146 8),Z3732,(R (R Z6886 u16 16) u80 80),(R u8 Z146 8)⟩,⟨(R u88 Z1179 88),(R Z4906 u86 86),Z7734,(R u88 Z1179 88)⟩,⟨Z1976,(R Z5408 u84 84),Z1976,Z1976⟩,⟨(R u49 Z2682 49),Z6006,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,Z4140,(R (R Z7080 u16 16) u80 80),Z459⟩,⟨Z1382,Z5025,Z1382,Z1382⟩,⟨Z2198,(R Z5524 u103 103),Z2198,Z2198⟩,⟨(R u88 Z2882 88),Z6192,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z574,(R Z4306 u84 84),Z7326,Z574⟩,⟨(R u93 Z1493 93),Z5173,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),Z5691,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3274 64),Z6358,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3581,Z6746,(R u65 Z30 65)⟩,⟨Z957,(R Z4635 u103 103),Z7518,Z957⟩,⟨(R u100 Z1853 100),(R Z5312 u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2529 49),(R Z5849 u127 127),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,(R (R Z6936 u16 16) u80 80),(R u65 Z239 65)⟩,⟨(R u93 Z1281 93),Z4933,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2040 8),(R Z5437 u86 86),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2762,(R (R Z6043 u16 16) u80 80),Z2762,Z2762⟩⟩,⟨⟨Z498,Z4176,Z7150,Z498⟩,⟨Z1407,(R (R Z5051 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2235,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2235,Z2235⟩,⟨(R Z2969 u60 60),(R (R Z6235 u16 16) u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z601,(R (R (R Z4358 u60 60) u86 86) u124 124),(R (R Z7405 u16 16) u80 80),Z601⟩,⟨(R u93 Z1527 93),(R Z5203 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),Z5723,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3337,Z6440,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R (R Z6790 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z998,Z4668,Z7564,Z998⟩,⟨(R u100 Z1869 100),(R (R Z5344 u84 84) u103 103),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u49 Z2577 49),(R (R Z5869 u60 60) u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z3854,Z6969,(R (R Z299 u72 72) u86 86)⟩,⟨Z1332,(R Z4955 u86 86),Z1332,Z1332⟩,⟨(R u109 Z2121 109),(R Z5477 u86 86),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2797,Z6090,Z2797,Z2797⟩⟩,⟨⟨Z518,Z4218,(R (R Z7200 u16 16) u80 80),Z518⟩,⟨Z1430,(R Z5081 u84 84),Z1430,Z1430⟩,⟨(R u100 Z2270 100),Z5603,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3012,(R (R Z6294 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4434,(R (R Z7435 u16 16) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1568 29),Z5223,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2398 45),(R (R Z5747 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3427,Z6548,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,Z6829,(R u1 Z101 1)⟩,⟨Z1114,(R (R Z4710 u60 60) u124 124),Z7630,Z1114⟩,⟨Z1948,(R Z5385 u84 84),Z1948,Z1948⟩,⟨(R u113 Z2615 113),(R (R Z5970 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4064 u86 86),Z7047,(R u8 Z354 8)⟩,⟨Z1354,(R (R Z4976 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2176,(R Z5494 u86 86),Z2176,Z2176⟩,⟨Z2841,Z6138,Z2841,Z2841⟩⟩,⟨⟨Z550,(R Z4252 u127 127),(R (R Z7296 u16 16) u80 80),Z550⟩,⟨(R u29 Z1472 29),(R Z5140 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2306 45),(R (R (R Z5651 u60 60) u124 124) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3158,(R (R Z6320 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z741,Z4527,(R (R Z7454 u16 16) u80 80),Z741⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5255 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z5806 u127 127),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3465,Z6612,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3538,(R (R Z6716 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4608,Z7490,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1791,(R (R Z5295 u60 60) u124 124),Z1791,Z1791⟩,⟨(R u113 Z2516 113),(R Z5830 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3738,Z6899,(R u100 Z176 100)⟩,⟨(R u88 Z1183 88),(R Z4913 u103 103),Z7776,(R u88 Z1183 88)⟩,⟨Z1990,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1990,Z1990⟩,⟨(R u113 Z2720 113),Z6016,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z478,Z4148,Z7092,Z478⟩,⟨Z1386,(R Z5032 u103 103),Z1386,Z1386⟩,⟨Z2206,Z5533,Z2206,Z2206⟩,⟨(R u49 Z2895 49),Z6204,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z581,(R Z4320 u86 86),Z7347,Z581⟩,⟨(R u93 Z1497 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),(R Z5697 u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3284 64),Z6389,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z6768,Z35⟩,⟨Z979,(R (R (R Z4640 u60 60) u103 103) u124 124),Z7524,Z979⟩,⟨(R u100 Z1857 100),(R (R Z5320 u84 84) u86 86),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2549 113),Z5853,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3797,(R (R Z6940 u16 16) u80 80),(R u8 Z259 8)⟩,⟨(R u93 Z1293 93),(R Z4938 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2050 8),(R Z5449 u86 86),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2772,Z6060,Z2772,Z2772⟩⟩,⟨⟨Z502,Z4183,Z7168,Z502⟩,⟨Z1411,(R Z5056 u127 127),Z1411,Z1411⟩,⟨Z2239,(R (R Z5569 u60 60) u124 124),Z2239,Z2239⟩,⟨Z2979,Z6256,Z2979,Z2979⟩⟩,⟨⟨Z611,(R (R Z4366 u86 86) u127 127),(R (R Z7409 u16 16) u80 80),Z611⟩,⟨(R u93 Z1533 93),(R (R Z5207 u84 84) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2364 109),(R Z5727 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3357,Z6504,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,Z6796,(R u65 Z68 65)⟩,⟨Z1005,Z4687,Z7581,Z1005⟩,⟨(R u109 Z1906 109),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2587 49),Z5886,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3868,Z6990,(R u8 Z309 8)⟩,⟨Z1337,(R Z4960 u86 86),Z1337,Z1337⟩,⟨Z2144,(R (R Z5482 u86 86) u103 103),Z2144,Z2144⟩,⟨Z2808,Z6102,Z2808,Z2808⟩⟩,⟨⟨Z531,(R Z4224 u103 103),Z7209,Z531⟩,⟨Z1445,(R Z5096 u86 86),Z1445,Z1445⟩,⟨(R u100 Z2279 100),(R Z5626 u103 103),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6298 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z693 u16 16),Z4451,(R (R Z7439 u16 16) u80 80),(R Z693 u16 16)⟩,⟨(R u93 Z1582 93),Z5230,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,(R Z5791 u103 103),Z2435,Z2435⟩,⟨Z3436,Z6560,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,Z6834,(R u65 Z115 65)⟩,⟨(R Z1119 u24 24),(R Z4718 u127 127),Z7698,(R Z1119 u24 24)⟩,⟨Z1956,(R (R Z5389 u84 84) u127 127),Z1956,Z1956⟩,⟨Z2628,Z5978,Z2628,Z2628⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4086,Z7066,(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1358,Z4989,Z1358,Z1358⟩,⟨Z2182,(R Z5499 u86 86),Z2182,Z2182⟩,⟨Z2846,Z6148,Z2846,Z2846⟩⟩,⟨⟨Z557,(R Z4262 u84 84),(R (R Z7300 u16 16) u80 80),Z557⟩,⟨(R u29 Z1477 29),(R Z5157 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),Z5673,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3205 u128 128),(R (R Z6328 u16 16) u80 80),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4542 u60 60) u124 124),(R (R Z7459 u16 16) u80 80),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5260 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2493 49),(R Z5810 u127 127),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3495,Z6636,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3543,Z6725,(R u65 Z22 65)⟩,⟨Z907,Z4616,Z7495,Z907⟩,⟨(R u100 Z1845 100),(R (R Z5304 u60 60) u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2521 113),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,Z6915,(R u1 Z195 1)⟩,⟨(R u88 Z1236 88),Z4919,Z7806,(R u88 Z1236 88)⟩,⟨Z2000,(R (R (R (R Z5416 u60 60) u84 84) u124 124) u127 127),Z2000,Z2000⟩,⟨Z2736,Z6024,Z2736,Z2736⟩⟩,⟨⟨Z485,(R Z4158 u103 103),Z7118,Z485⟩,⟨Z1392,Z5036,Z1392,Z1392⟩,⟨Z2219,Z5537,Z2219,Z2219⟩,⟨(R u113 Z2928 113),Z6216,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4336 u86 86),Z7377,(R Z588 u16 16)⟩,⟨(R u29 Z1502 29),Z5188,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2336 45),(R (R Z5702 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3320,Z6416,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R (R Z6780 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z984 u84 84),(R (R Z4648 u103 103) u127 127),Z7533,(R Z984 u84 84)⟩,⟨(R u100 Z1861 100),(R (R Z5325 u84 84) u86 86),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2553 113),(R (R Z5860 u60 60) u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z267,Z3817,(R (R Z6944 u16 16) u80 80),Z267⟩,⟨Z1316,(R Z4946 u84 84),Z1316,Z1316⟩,⟨Z2070,(R Z5458 u86 86),Z2070,Z2070⟩,⟨(R Z2782 u86 86),Z6070,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z507,(R Z4188 u127 127),(R (R Z7188 u16 16) u80 80),Z507⟩,⟨Z1415,Z5067,Z1415,Z1415⟩,⟨Z2246,(R (R Z5578 u60 60) u124 124),Z2246,Z2246⟩,⟨(R Z2993 u124 124),Z6272,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4392 u103 103),(R (R Z7415 u16 16) u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5213 u86 86),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2384 45),(R (R Z5735 u60 60) u124 124),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3394,Z6516,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z87,Z3674,Z6803,Z87⟩,⟨Z1042,(R (R Z4697 u60 60) u124 124),Z7585,Z1042⟩,⟨Z1931,(R Z5358 u84 84),Z1931,Z1931⟩,⟨(R u49 Z2591 49),Z5954,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z340,Z3879,Z7010,Z340⟩,⟨Z1344,(R (R Z4965 u86 86) u127 127),Z1344,Z1344⟩,⟨Z2156,(R (R Z5486 u86 86) u103 103),Z2156,Z2156⟩,⟨Z2820,(R (R Z6112 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z541,Z4239,Z7239,Z541⟩,⟨(R Z1462 u124 124),Z5106,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2291 u124 124),Z5633,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6309 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z714,Z4487,(R (R Z7444 u16 16) u80 80),Z714⟩,⟨Z1606,(R Z5234 u127 127),Z1606,Z1606⟩,⟨(R u64 Z2452 64),(R (R Z5795 u103 103) u127 127),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3454,Z6576,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,Z6849,(R u65 Z125 65)⟩,⟨Z1166,(R (R Z4724 u60 60) u124 124),Z7706,Z1166⟩,⟨Z1963,(R (R (R Z5396 u84 84) u103 103) u127 127),Z1963,Z1963⟩,⟨(R Z2651 u36 36),Z5990,(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨(R u1 Z408 1),Z4115,(R (R Z7072 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1365,Z5000,Z1365,Z1365⟩,⟨Z2186,(R (R (R Z5503 u60 60) u86 86) u124 124),Z2186,Z2186⟩,⟨(R u64 Z2854 64),Z6158,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z562,(R Z4280 u84 84),(R (R Z7305 u16 16) u80 80),Z562⟩,⟨(R u93 Z1485 93),Z5161,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z5678,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,(R (R Z6336 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R Z771 u80 80),Z4548,(R (R Z7464 u16 16) u80 80),(R Z771 u80 80)⟩,⟨(R Z1735 u36 36),(R Z5277 u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2502 49),(R (R Z5814 u60 60) u124 124),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3503,Z6656,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3568,Z6735,(R u65 Z26 65)⟩,⟨(R Z933 u84 84),(R Z4624 u103 103),Z7513,(R Z933 u84 84)⟩,⟨(R u100 Z1849 100),Z5308,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2525 49),(R (R Z5844 u60 60) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,Z6927,(R u65 Z226 65)⟩,⟨(R u88 (R (R (R Z1253 u72 72) u84 84) u86 86) 88),Z4928,Z7838,(R u88 (R (R (R Z1253 u72 72) u84 84) u86 86) 88)⟩,⟨Z2033,(R (R Z5423 u86 86) u103 103),Z2033,Z2033⟩,⟨Z2749,Z6034,Z2749,Z2749⟩⟩,⟨⟨Z491,Z4165,Z7124,Z491⟩,⟨Z1401,Z5047,Z1401,Z1401⟩,⟨Z2229,(R (R Z5556 u60 60) u124 124),Z2229,Z2229⟩,⟨Z2952,Z6224,Z2952,Z2952⟩⟩,⟨⟨Z594,(R Z4350 u86 86),(R (R Z7401 u16 16) u80 80),Z594⟩,⟨(R u29 Z1507 29),(R (R Z5193 u84 84) u86 86),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2356 109),(R Z5717 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3327,Z6428,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R (R Z6786 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z991,(R (R Z4662 u60 60) u124 124),Z7553,Z991⟩,⟨(R u100 Z1865 100),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u113 Z2557 113),(R Z5865 u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3843,Z6962,(R Z295 u72 72)⟩,⟨Z1327,(R (R Z4951 u84 84) u127 127),Z1327,Z1327⟩,⟨(R u45 Z2090 45),(R (R Z5463 u86 86) u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2786 u86 86),Z6078,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z511,Z4202,(R (R Z7194 u16 16) u80 80),Z511⟩,⟨Z1421,(R Z5074 u84 84),Z1421,Z1421⟩,⟨(R (R Z2266 u36 36) u60 60),(R (R Z5584 u60 60) u124 124),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z2997,Z6284,Z2997,Z2997⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4418 u127 127),(R (R Z7419 u16 16) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),(R Z5218 u86 86),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),Z5743,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3410,Z6528,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,Z6811,(R u1 Z91 1)⟩,⟨(R Z1091 u86 86),Z4703,Z7612,(R Z1091 u86 86)⟩,⟨Z1943,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1943,Z1943⟩,⟨(R u113 Z2605 113),Z5962,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3885,Z7022,(R (R Z349 u72 72) u103 103)⟩,⟨Z1349,(R Z4971 u103 103),Z1349,Z1349⟩,⟨Z2161,(R Z5490 u86 86),Z2161,Z2161⟩,⟨(R (R Z2837 u103 103) u127 127),Z6128,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z545,Z4247,Z7261,Z545⟩,⟨(R u29 Z1468 29),Z5122,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2301 45),(R (R Z5644 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6313 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z720 u80 80),Z4519,(R (R Z7448 u16 16) u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5249,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2482 u128 128),(R (R Z5799 u60 60) u124 124),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3460,Z6596,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3725,Z6863,(R u65 Z129 65)⟩,⟨(R Z1173 u24 24),(R Z4731 u127 127),Z7716,(R Z1173 u24 24)⟩,⟨Z1972,(R Z5401 u84 84),Z1972,Z1972⟩,⟨(R u100 Z2660 100),Z5998,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4130 u86 86),(R (R Z7076 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1374,(R (R Z5009 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2191,(R (R Z5508 u86 86) u127 127),Z2191,Z2191⟩,⟨(R u88 Z2870 88),Z6172,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z567,(R Z4300 u84 84),Z7313,Z567⟩,⟨(R u93 Z1489 93),(R Z5166 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),(R Z5685 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3267 64),(R (R Z6342 u16 16) u80 80),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z776,(R Z4589 u103 103),(R (R Z7471 u16 16) u80 80),Z776⟩,⟨(R u100 Z1750 100),Z5283,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2508 113),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3510,Z6668,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,Z6694,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4596,(R (R Z7481 u16 16) u80 80),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1787 u36 36),(R Z5290 u103 103),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2513 113),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z147 8),Z3733,Z6888,(R u8 Z147 8)⟩,⟨(R u88 Z1180 88),Z4907,Z7736,(R u88 Z1180 88)⟩,⟨Z1983,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1983,Z1983⟩,⟨(R u113 Z2708 113),Z6008,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z471,Z4142,Z7082,Z471⟩,⟨Z1383,(R (R Z5026 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2199,Z5525,Z2199,Z2199⟩,⟨(R u88 Z2885 88),Z6194,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z575,(R (R Z4310 u84 84) u127 127),Z7344,Z575⟩,⟨(R u93 Z1494 93),Z5174,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,Z5693,Z2329,Z2329⟩,⟨(R u64 Z3278 64),Z6362,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,(R (R Z6749 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z959,(R Z4636 u103 103),Z7519,Z959⟩,⟨(R u100 Z1854 100),(R (R Z5313 u84 84) u86 86),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2530 49),(R (R Z5850 u60 60) u124 124),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3793,(R (R Z6937 u16 16) u80 80),Z244⟩,⟨(R u93 Z1286 93),(R (R Z4934 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2044,(R Z5438 u86 86),Z2044,Z2044⟩,⟨Z2763,(R (R Z6044 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z499,(R (R Z4178 u60 60) u124 124),Z7154,Z499⟩,⟨Z1408,(R Z5053 u127 127),Z1408,Z1408⟩,⟨Z2236,(R Z5564 u103 103),Z2236,Z2236⟩,⟨(R Z2970 u60 60),Z6244,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z605,(R (R (R Z4359 u60 60) u86 86) u124 124),(R (R Z7406 u16 16) u80 80),Z605⟩,⟨(R u93 Z1529 93),(R Z5204 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2361 109),(R Z5724 u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3339,Z6444,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R (R Z6791 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z999,(R Z4671 u127 127),Z7578,Z999⟩,⟨(R u100 Z1870 100),(R Z5345 u84 84),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u49 Z2578 49),(R (R (R Z5870 u60 60) u124 124) u127 127),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,Z3855,Z6983,Z300⟩,⟨Z1333,(R Z4957 u86 86),Z1333,Z1333⟩,⟨Z2133,(R (R (R Z5478 u60 60) u86 86) u124 124),Z2133,Z2133⟩,⟨Z2802,Z6092,Z2802,Z2802⟩⟩,⟨⟨Z519,Z4219,Z7204,Z519⟩,⟨(R Z1437 u60 60),(R Z5083 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u100 Z2273 100),(R (R Z5605 u60 60) u124 124),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3015,(R (R Z6295 u16 16) u80 80),Z3015,Z3015⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4436,(R (R Z7436 u16 16) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1569 29),Z5224,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2409 109),(R (R Z5750 u60 60) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3430,Z6552,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3690,Z6831,(R u1 Z102 1)⟩,⟨(R Z1116 u24 24),(R (R Z4711 u60 60) u124 124),Z7688,(R Z1116 u24 24)⟩,⟨Z1949,(R Z5386 u84 84),Z1949,Z1949⟩,⟨(R u113 Z2616 113),(R (R Z5972 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4070,(R (R Z7053 u16 16) u80 80),(R u8 Z357 8)⟩,⟨Z1355,(R Z4978 u127 127),Z1355,Z1355⟩,⟨Z2177,(R Z5495 u86 86),Z2177,Z2177⟩,⟨(R u64 Z2842 64),Z6142,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z551,(R (R Z4253 u84 84) u86 86),(R (R Z7297 u16 16) u80 80),Z551⟩,⟨(R u29 Z1473 29),Z5142,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2312 45),Z5657,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3169 64),(R (R Z6321 u16 16) u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4535,(R (R Z7455 u16 16) u80 80),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5256,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2487 u80 80) u128 128),Z5807,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3467,Z6620,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3539,Z6717,(R u65 Z19 65)⟩,⟨Z883,(R (R Z4611 u60 60) u124 124),Z7491,Z883⟩,⟨(R u100 Z1799 100),Z5299,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2517 113),(R (R Z5831 u103 103) u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3739,Z6901,(R u100 Z182 100)⟩,⟨(R u88 Z1184 88),Z4916,Z7785,(R u88 Z1184 88)⟩,⟨Z1996,(R Z5413 u84 84),Z1996,Z1996⟩,⟨(R u113 Z2726 113),Z6018,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z481,Z4154,Z7096,Z481⟩,⟨Z1388,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1388,Z1388⟩,⟨Z2209,(R Z5534 u103 103),Z2209,Z2209⟩,⟨(R u49 Z2902 49),Z6208,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z585,(R Z4322 u86 86),Z7351,Z585⟩,⟨(R u93 Z1498 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),(R (R Z5699 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3317,Z6406,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,Z6771,(R u1 Z36 1)⟩,⟨Z980,(R Z4643 u103 103),Z7525,Z980⟩,⟨(R u100 Z1858 100),(R (R Z5322 u84 84) u86 86),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2550 113),(R (R Z5854 u60 60) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3799,(R (R Z6941 u16 16) u80 80),(R u8 Z261 8)⟩,⟨Z1304,(R Z4939 u84 84),Z1304,Z1304⟩,⟨(R Z2051 u36 36),(R (R (R Z5451 u60 60) u86 86) u124 124),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2774,Z6062,Z2774,Z2774⟩⟩,⟨⟨Z503,Z4184,(R (R Z7173 u16 16) u80 80),Z503⟩,⟨Z1412,(R Z5058 u86 86),Z1412,Z1412⟩,⟨Z2240,Z5573,Z2240,Z2240⟩,⟨Z2989,Z6266,Z2989,Z2989⟩⟩,⟨⟨(R Z612 u80 80),Z4370,(R (R Z7412 u16 16) u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1536 93),(R Z5208 u86 86),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2365 109),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3359,Z6508,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,Z6799,(R u65 Z69 65)⟩,⟨Z1009,(R Z4689 u127 127),Z7582,Z1009⟩,⟨(R Z1920 u103 103),(R Z5354 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2588 49),Z5910,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3875,Z6996,(R u8 Z310 8)⟩,⟨Z1341,(R Z4961 u86 86),Z1341,Z1341⟩,⟨Z2150,(R (R Z5483 u86 86) u103 103),Z2150,Z2150⟩,⟨Z2809,Z6108,Z2809,Z2809⟩⟩,⟨⟨Z536,Z4227,Z7210,Z536⟩,⟨Z1451,(R Z5097 u86 86),Z1451,Z1451⟩,⟨Z2281,(R Z5627 u103 103),Z2281,Z2281⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6300 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z694 u16 16),Z4455,(R (R Z7440 u16 16) u80 80),(R Z694 u16 16)⟩,⟨(R u93 Z1590 93),Z5231,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u64 Z2441 64),(R Z5792 u103 103),(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3439,Z6562,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,Z6836,(R u65 Z116 65)⟩,⟨(R Z1121 u24 24),(R Z4720 u127 127),Z7699,(R Z1121 u24 24)⟩,⟨Z1960,(R (R Z5391 u84 84) u103 103),Z1960,Z1960⟩,⟨Z2635,Z5980,Z2635,Z2635⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z4092 u103 103),(R (R Z7068 u16 16) u80 80),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1359,(R Z4990 u127 127),Z1359,Z1359⟩,⟨Z2183,(R (R (R Z5500 u60 60) u86 86) u124 124),Z2183,Z2183⟩,⟨(R u64 Z2848 64),Z6152,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z559,(R Z4266 u84 84),(R (R Z7301 u16 16) u80 80),Z559⟩,⟨(R u29 Z1481 29),Z5158,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2316 109),Z5674,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3206 u128 128),(R (R Z6330 u16 16) u80 80),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z750,(R (R Z4543 u60 60) u124 124),(R (R Z7461 u16 16) u80 80),Z750⟩,⟨Z1729,Z5262,Z1729,Z1729⟩,⟨(R u49 Z2496 49),(R (R Z5811 u60 60) u124 124),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3496,Z6640,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,Z6729,(R u65 Z23 65)⟩,⟨(R (R Z930 u84 84) u86 86),(R Z4618 u127 127),Z7496,(R (R Z930 u84 84) u86 86)⟩,⟨(R u100 Z1846 100),Z5305,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2522,(R (R (R (R Z5836 u60 60) u103 103) u124 124) u127 127),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z206 1),Z3759,(R (R Z6917 u16 16) u80 80),(R u1 Z206 1)⟩,⟨(R u88 (R (R (R Z1248 u72 72) u84 84) u86 86) 88),(R Z4920 u127 127),Z7808,(R u88 (R (R (R Z1248 u72 72) u84 84) u86 86) 88)⟩,⟨Z2001,(R (R Z5417 u84 84) u127 127),Z2001,Z2001⟩,⟨Z2742,Z6030,Z2742,Z2742⟩⟩,⟨⟨Z486,(R Z4160 u103 103),Z7119,Z486⟩,⟨Z1394,Z5037,Z1394,Z1394⟩,⟨Z2223,(R (R Z5539 u60 60) u124 124),Z2223,Z2223⟩,⟨(R u113 Z2933 113),Z6218,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4338 u86 86) u103 103),Z7386,(R Z590 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5189 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2337 45),Z5703,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3324,Z6420,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R (R Z6782 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z985 u84 84),Z4649,Z7546,(R Z985 u84 84)⟩,⟨(R u100 Z1862 100),(R Z5331 u84 84),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2554 113),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z282,Z3818,Z6948,Z282⟩,⟨Z1318,(R Z4947 u84 84),Z1318,Z1318⟩,⟨(R u100 Z2073 100),(R Z5459 u86 86),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2783 u86 86),Z6072,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z508,(R Z4190 u84 84),(R (R Z7191 u16 16) u80 80),Z508⟩,⟨Z1416,Z5068,Z1416,Z1416⟩,⟨Z2249,Z5579,Z2249,Z2249⟩,⟨(R Z2994 u124 124),Z6276,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4406,(R (R Z7416 u16 16) u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5214 u86 86) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2385 45),(R Z5737 u127 127),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3395,Z6518,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3675,Z6807,Z88⟩,⟨(R u29 Z1044 29),(R (R Z4698 u60 60) u124 124),Z7588,(R u29 Z1044 29)⟩,⟨Z1936,(R Z5359 u84 84),Z1936,Z1936⟩,⟨(R u113 Z2602 113),Z5956,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,Z3881,Z7011,Z343⟩,⟨Z1345,Z4966,Z1345,Z1345⟩,⟨Z2157,(R (R (R Z5487 u86 86) u103 103) u127 127),Z2157,Z2157⟩,⟨(R (R Z2834 u103 103) u127 127),Z6114,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z542,(R (R Z4242 u60 60) u124 124),Z7240,Z542⟩,⟨(R (R Z1463 u84 84) u124 124),Z5110,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2297 45),(R (R Z5635 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3051 u127 127),(R (R Z6310 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z715,(R (R Z4503 u60 60) u124 124),(R (R Z7445 u16 16) u80 80),Z715⟩,⟨(R (R Z1627 u16 16) u24 24),Z5235,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2457 u16 16),Z5796,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3455,Z6580,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,Z6850,(R u65 Z126 65)⟩,⟨Z1167,(R (R (R Z4726 u60 60) u124 124) u127 127),Z7708,Z1167⟩,⟨Z1966,(R Z5398 u84 84),Z1966,Z1966⟩,⟨(R (R Z2652 u36 36) u60 60),Z5992,(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨Z429,Z4122,(R (R Z7073 u16 16) u80 80),Z429⟩,⟨Z1368,(R Z5001 u127 127),Z1368,Z1368⟩,⟨Z2187,(R (R Z5505 u86 86) u127 127),Z2187,Z2187⟩,⟨(R u64 Z2857 64),Z6160,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z563,(R (R Z4281 u84 84) u103 103),Z7307,Z563⟩,⟨(R u93 Z1486 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),(R Z5681 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3216 64),(R (R Z6338 u16 16) u80 80),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4550 u127 127),(R (R Z7466 u16 16) u80 80),(R Z772 u80 80)⟩,⟨(R Z1736 u36 36),Z5279,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2505 49),(R (R (R Z5815 u60 60) u124 124) u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3505,Z6660,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,Z6737,(R u65 Z27 65)⟩,⟨(R Z934 u86 86),(R Z4628 u103 103),Z7515,(R Z934 u86 86)⟩,⟨(R u100 Z1850 100),(R Z5309 u127 127),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2526 49),(R Z5846 u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,(R (R Z6932 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1254,(R Z4929 u103 103),Z1254,Z1254⟩,⟨(R u8 Z2034 8),(R Z5425 u86 86),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2750,Z6035,Z2750,Z2750⟩⟩,⟨⟨Z492,Z4170,Z7126,Z492⟩,⟨Z1402,(R (R Z5048 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2230,(R Z5560 u103 103),Z2230,Z2230⟩,⟨Z2965,Z6226,Z2965,Z2965⟩⟩,⟨⟨Z595,(R Z4351 u86 86),(R (R Z7402 u16 16) u80 80),Z595⟩,⟨(R u29 Z1508 29),(R Z5194 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),Z5719,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3328,Z6432,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R (R Z6787 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z992,(R (R Z4663 u60 60) u124 124),Z7555,Z992⟩,⟨(R u100 Z1866 100),(R Z5338 u84 84),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2558 113),(R (R Z5866 u60 60) u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3847,Z6963,(R (R Z296 u72 72) u86 86)⟩,⟨Z1328,(R Z4952 u86 86),Z1328,Z1328⟩,⟨(R u109 Z2110 109),(R (R Z5473 u86 86) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2787,Z6080,Z2787,Z2787⟩⟩,⟨⟨Z512,Z4203,(R (R Z7195 u16 16) u80 80),Z512⟩,⟨Z1424,(R Z5075 u84 84),Z1424,Z1424⟩,⟨(R (R Z2267 u36 36) u60 60),(R (R (R Z5585 u60 60) u124 124) u127 127),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R Z2998 u124 124),Z6286,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4422,(R (R Z7420 u16 16) u80 80),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1565 29),(R (R (R Z5219 u60 60) u86 86) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),(R (R Z5744 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3412,Z6536,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,Z6812,(R u1 Z92 1)⟩,⟨Z1101,Z4704,Z7618,Z1101⟩,⟨Z1945,(R Z5371 u84 84),Z1945,Z1945⟩,⟨(R u113 Z2612 113),Z5964,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3886,Z7025,(R (R Z350 u72 72) u103 103)⟩,⟨Z1350,Z4973,Z1350,Z1350⟩,⟨Z2165,(R (R (R Z5491 u60 60) u86 86) u124 124),Z2165,Z2165⟩,⟨(R (R Z2838 u103 103) u127 127),Z6130,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z546,Z4248,Z7266,Z546⟩,⟨(R u29 Z1469 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2302 45),(R Z5646 u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6314 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z721 u80 80),Z4520,(R (R Z7450 u16 16) u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5250 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2483 u80 80),Z5800,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3462,Z6604,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3726,Z6869,(R u65 Z130 65)⟩,⟨(R u88 Z1175 88),(R Z4732 u127 127),Z7718,(R u88 Z1175 88)⟩,⟨Z1973,(R Z5403 u84 84),Z1973,Z1973⟩,⟨(R u100 Z2666 100),Z6000,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4132 u86 86),(R (R Z7077 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1377,(R Z5011 u127 127),Z1377,Z1377⟩,⟨Z2193,Z5515,Z2193,Z2193⟩,⟨(R u88 Z2873 88),(R (R Z6174 u16 16) u80 80),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z568,(R (R (R Z4302 u60 60) u84 84) u124 124),Z7314,Z568⟩,⟨(R u93 Z1490 93),(R Z5167 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),(R (R Z5686 u103 103) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3268 64),(R (R Z6343 u16 16) u80 80),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4591 u103 103),(R (R Z7472 u16 16) u80 80),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1751 100),(R Z5286 u103 103),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2509 113),(R Z5821 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3512,Z6676,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3533,Z6696,(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4603,(R (R Z7484 u16 16) u80 80),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1788 u36 36),(R (R Z5291 u103 103) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2514 113),(R (R Z5827 u103 103) u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z158 8),Z3735,Z6890,(R u8 Z158 8)⟩,⟨(R u88 Z1181 88),Z4908,Z7739,(R u88 Z1181 88)⟩,⟨Z1984,(R Z5410 u84 84),Z1984,Z1984⟩,⟨(R u113 Z2713 113),Z6012,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z472,Z4146,Z7084,Z472⟩,⟨Z1384,(R Z5030 u103 103),Z1384,Z1384⟩,⟨Z2203,Z5527,Z2203,Z2203⟩,⟨(R Z2887 u128 128),Z6196,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z579,(R Z4314 u86 86),Z7345,Z579⟩,⟨(R u93 Z1495 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),Z5694,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3279 64),Z6378,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z6756,(R u65 Z32 65)⟩,⟨Z960,(R (R (R Z4638 u60 60) u103 103) u124 124),Z7520,Z960⟩,⟨(R u100 Z1855 100),(R (R Z5318 u84 84) u86 86),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2531 49),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3794,(R (R Z6938 u16 16) u80 80),Z247⟩,⟨(R u93 Z1287 93),Z4935,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2045 8),(R (R (R Z5440 u60 60) u86 86) u124 124),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2768,Z6052,Z2768,Z2768⟩⟩,⟨⟨Z500,(R (R Z4179 u60 60) u124 124),Z7159,Z500⟩,⟨Z1409,(R (R Z5054 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2237,(R (R Z5565 u103 103) u127 127),Z2237,Z2237⟩,⟨(R Z2972 u60 60),Z6252,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z606,(R (R (R Z4360 u60 60) u86 86) u124 124),(R (R Z7407 u16 16) u80 80),Z606⟩,⟨(R u93 Z1530 93),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2362 109),(R Z5725 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3351,Z6496,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,Z6793,(R u65 Z66 65)⟩,⟨Z1003,(R (R Z4683 u60 60) u124 124),Z7579,Z1003⟩,⟨(R u45 Z1873 45),(R Z5346 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2579 49),(R Z5871 u127 127),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z303 8),Z3861,Z6984,(R u8 Z303 8)⟩,⟨Z1335,(R (R Z4958 u86 86) u103 103),Z1335,Z1335⟩,⟨Z2136,(R Z5479 u86 86),Z2136,Z2136⟩,⟨Z2805,Z6094,Z2805,Z2805⟩⟩,⟨⟨Z522,(R Z4222 u103 103),Z7205,Z522⟩,⟨Z1440,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1440,Z1440⟩,⟨Z2275,Z5620,Z2275,Z2275⟩,⟨Z3018,(R (R Z6296 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z671,(R Z4439 u103 103),(R (R Z7437 u16 16) u80 80),Z671⟩,⟨(R u93 Z1580 93),(R Z5227 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),(R (R (R Z5751 u60 60) u124 124) u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3432,Z6554,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,Z6832,(R u1 Z103 1)⟩,⟨(R Z1117 u24 24),(R (R Z4712 u60 60) u124 124),Z7689,(R Z1117 u24 24)⟩,⟨Z1950,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1950,Z1950⟩,⟨(R u113 Z2617 113),Z5973,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4074,Z7057,(R u8 Z360 8)⟩,⟨Z1356,Z4986,Z1356,Z1356⟩,⟨Z2178,(R (R (R Z5496 u60 60) u86 86) u124 124),Z2178,Z2178⟩,⟨Z2843,Z6144,Z2843,Z2843⟩⟩,⟨⟨Z555,(R (R Z4254 u84 84) u86 86),(R (R Z7298 u16 16) u80 80),Z555⟩,⟨(R u29 Z1474 29),Z5143,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),Z5658,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3171 64),(R (R Z6322 u16 16) u80 80),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4538,(R (R Z7457 u16 16) u80 80),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5257 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z5808 u60 60) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3488,Z6624,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,Z6718,(R u65 Z20 65)⟩,⟨Z894,(R (R Z4612 u60 60) u124 124),Z7492,Z894⟩,⟨(R u100 Z1800 100),(R (R Z5300 u60 60) u124 124),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2518 113),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3741,(R (R Z6902 u16 16) u80 80),(R (R Z188 u72 72) u84 84)⟩,⟨Z1193,Z4917,Z7803,Z1193⟩,⟨Z1998,(R (R Z5414 u84 84) u127 127),Z1998,Z1998⟩,⟨Z2731,Z6020,Z2731,Z2731⟩⟩,⟨⟨Z482,Z4155,Z7101,Z482⟩,⟨Z1389,(R Z5034 u103 103),Z1389,Z1389⟩,⟨Z2211,Z5535,Z2211,Z2211⟩,⟨(R u113 Z2921 113),Z6210,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4326 u86 86),Z7364,(R Z586 u16 16)⟩,⟨(R u93 Z1499 93),(R Z5186 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),Z5700,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3318,Z6408,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,Z6775,(R u1 Z37 1)⟩,⟨Z982,(R Z4644 u103 103),Z7527,Z982⟩,⟨(R u100 Z1859 100),(R (R Z5323 u84 84) u86 86),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2551 113),(R (R Z5857 u60 60) u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3800,(R (R Z6942 u16 16) u80 80),(R u8 Z262 8)⟩,⟨Z1307,(R Z4940 u84 84),Z1307,Z1307⟩,⟨(R u100 Z2067 100),(R (R Z5456 u86 86) u103 103),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2777,Z6064,Z2777,Z2777⟩⟩,⟨⟨Z504,(R Z4186 u127 127),Z7174,Z504⟩,⟨Z1413,Z5064,Z1413,Z1413⟩,⟨Z2242,(R (R Z5574 u60 60) u124 124),Z2242,Z2242⟩,⟨Z2990,Z6268,Z2990,Z2990⟩⟩,⟨⟨(R Z613 u80 80),Z4386,(R (R Z7413 u16 16) u80 80),(R Z613 u80 80)⟩,⟨(R Z1552 u86 86),(R Z5210 u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2382,(R Z5730 u103 103),Z2382,Z2382⟩,⟨Z3392,Z6510,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,Z6800,(R u65 Z70 65)⟩,⟨(R Z1010 u24 24),Z4694,Z7583,(R Z1010 u24 24)⟩,⟨Z1924,(R (R Z5355 u84 84) u103 103),Z1924,Z1924⟩,⟨(R u49 Z2589 49),Z5926,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z316,Z3876,Z7003,Z316⟩,⟨Z1342,(R Z4962 u86 86),Z1342,Z1342⟩,⟨Z2151,(R (R Z5484 u86 86) u103 103),Z2151,Z2151⟩,⟨Z2810,(R (R Z6110 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨Z537,Z4229,Z7213,Z537⟩,⟨(R Z1460 u84 84),(R (R (R Z5099 u60 60) u86 86) u124 124),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u100 Z2283 100),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6306 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4458 u60 60) u124 124),(R (R Z7441 u16 16) u80 80),(R Z695 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u64 Z2447 64),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3451,Z6564,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,Z6837,(R u65 Z117 65)⟩,⟨Z1148,(R (R Z4722 u60 60) u124 124),Z7701,Z1148⟩,⟨Z1961,(R (R Z5392 u84 84) u103 103),Z1961,Z1961⟩,⟨(R (R Z2649 u36 36) u60 60),Z5986,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R (R Z4111 u60 60) u124 124),(R (R Z7069 u16 16) u80 80),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1360,Z4997,Z1360,Z1360⟩,⟨Z2184,(R Z5501 u86 86),Z2184,Z2184⟩,⟨(R u64 Z2851 64),Z6153,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z560,(R Z4270 u84 84),(R (R Z7303 u16 16) u80 80),Z560⟩,⟨(R u29 Z1483 29),Z5159,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),Z5675,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3207 u128 128),(R (R Z6332 u16 16) u80 80),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z767,(R (R Z4544 u60 60) u124 124),(R (R Z7462 u16 16) u80 80),Z767⟩,⟨(R Z1733 u36 36),Z5263,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2497 49),Z5812,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3498,Z6644,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R (R Z6733 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R (R Z931 u84 84) u86 86),(R Z4619 u127 127),Z7498,(R (R Z931 u84 84) u86 86)⟩,⟨(R u100 Z1847 100),(R Z5306 u127 127),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2523 49),(R (R Z5840 u60 60) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3761,Z6921,(R u1 Z207 1)⟩,⟨(R u88 (R (R (R Z1250 u72 72) u84 84) u86 86) 88),(R Z4922 u86 86),Z7813,(R u88 (R (R (R Z1250 u72 72) u84 84) u86 86) 88)⟩,⟨Z2030,(R Z5419 u86 86),Z2030,Z2030⟩,⟨Z2743,Z6032,Z2743,Z2743⟩⟩,⟨⟨Z488,Z4163,Z7120,Z488⟩,⟨Z1395,(R (R Z5039 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2224,Z5540,Z2224,Z2224⟩,⟨(R u113 Z2934 113),Z6220,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4344 u86 86),(R (R Z7398 u16 16) u80 80),(R Z591 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),(R (R Z5705 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3325,Z6424,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R (R Z6784 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z986 u84 84),Z4655,Z7550,(R Z986 u84 84)⟩,⟨(R u100 Z1863 100),(R (R Z5332 u84 84) u103 103),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2555 113),(R (R Z5863 u60 60) u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z291,Z3823,Z6953,Z291⟩,⟨Z1321,(R (R (R Z4949 u60 60) u84 84) u124 124),Z1321,Z1321⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R (R Z5461 u60 60) u86 86) u124 124),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2784 u86 86),Z6074,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z509,(R Z4194 u86 86),(R (R Z7192 u16 16) u80 80),Z509⟩,⟨Z1418,(R (R Z5070 u60 60) u124 124),Z1418,Z1418⟩,⟨Z2255,(R Z5580 u127 127),Z2255,Z2255⟩,⟨(R Z2995 u124 124),Z6280,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z618,(R (R Z4410 u60 60) u124 124),(R (R Z7417 u16 16) u80 80),Z618⟩,⟨(R u29 Z1556 29),(R Z5216 u86 86),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),(R (R Z5740 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3397,Z6520,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,Z6808,(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),(R (R Z4699 u60 60) u124 124),Z7599,(R u93 Z1082 93)⟩,⟨Z1937,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1937,Z1937⟩,⟨(R u113 Z2603 113),Z5958,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3883,Z7014,(R Z347 u72 72)⟩,⟨Z1347,Z4967,Z1347,Z1347⟩,⟨Z2158,(R Z5488 u86 86),Z2158,Z2158⟩,⟨(R Z2835 u127 127),Z6120,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z543,(R (R Z4243 u60 60) u124 124),Z7248,Z543⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5112 u60 60) u124 124),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2299 45),(R (R Z5640 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3105,(R (R Z6311 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4504 u60 60) u124 124),(R (R Z7446 u16 16) u80 80),(R Z718 u80 80)⟩,⟨(R u88 Z1637 88),Z5242,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2466,Z5797,Z2466,Z2466⟩,⟨Z3456,Z6588,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,Z6857,(R u65 Z127 65)⟩,⟨(R Z1169 u24 24),(R (R (R Z4727 u60 60) u124 124) u127 127),Z7710,(R Z1169 u24 24)⟩,⟨Z1969,(R Z5399 u84 84),Z1969,Z1969⟩,⟨(R (R Z2653 u36 36) u60 60),Z5994,(R (R Z2653 u36 36) u60 60),(R (R Z2653 u36 36) u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4123,(R (R Z7074 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1369,(R Z5004 u103 103),Z1369,Z1369⟩,⟨Z2188,(R (R (R Z5506 u60 60) u86 86) u124 124),Z2188,Z2188⟩,⟨Z2867,Z6164,Z2867,Z2867⟩⟩,⟨⟨Z564,(R Z4288 u84 84),Z7309,Z564⟩,⟨(R u93 Z1487 93),Z5163,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),(R Z5682 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3237,(R (R Z6340 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨(R Z773 u80 80),(R Z4551 u127 127),(R (R Z7468 u16 16) u80 80),(R Z773 u80 80)⟩,⟨Z1737,Z5280,Z1737,Z1737⟩,⟨(R u113 Z2506 113),(R Z5816 u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3506,Z6664,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,Z6742,(R u65 Z28 65)⟩,⟨Z936,(R Z4631 u103 103),Z7516,Z936⟩,⟨(R u100 Z1851 100),(R (R Z5310 u60 60) u124 124),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2527 49),(R (R Z5847 u60 60) u124 124),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R (R Z6933 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),Z4931,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2038,(R Z5426 u86 86),Z2038,Z2038⟩,⟨Z2754,Z6036,Z2754,Z2754⟩⟩,⟨⟨Z496,Z4174,Z7146,Z496⟩,⟨Z1404,Z5049,Z1404,Z1404⟩,⟨Z2232,(R Z5561 u103 103),Z2232,Z2232⟩,⟨(R Z2967 u60 60),(R (R Z6233 u16 16) u80 80),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z599,(R Z4354 u86 86),(R (R Z7403 u16 16) u80 80),Z599⟩,⟨(R u29 Z1509 29),(R Z5199 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),Z5720,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3333,Z6434,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R (R Z6788 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z993,(R (R Z4664 u60 60) u124 124),Z7558,Z993⟩,⟨(R u100 Z1867 100),(R (R Z5339 u84 84) u127 127),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2575,(R (R (R Z5867 u60 60) u124 124) u127 127),Z2575,Z2575⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z3848,Z6966,(R (R Z297 u72 72) u86 86)⟩,⟨Z1329,(R Z4953 u86 86),Z1329,Z1329⟩,⟨(R u109 Z2115 109),(R Z5475 u86 86),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2795,Z6084,Z2795,Z2795⟩⟩,⟨⟨Z513,Z4206,(R (R Z7198 u16 16) u80 80),Z513⟩,⟨Z1425,(R Z5079 u84 84),Z1425,Z1425⟩,⟨(R (R Z2268 u36 36) u60 60),Z5593,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨Z2999,Z6288,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4426,(R (R Z7421 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1566 29),(R Z5220 u86 86),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2396 45),Z5745,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3417,Z6540,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3684,Z6813,(R u1 Z99 1)⟩,⟨Z1102,(R Z4707 u127 127),Z7619,Z1102⟩,⟨Z1946,(R (R Z5382 u84 84) u103 103),Z1946,Z1946⟩,⟨(R u113 Z2613 113),Z5966,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4050,Z7028,(R (R Z351 u72 72) u103 103)⟩,⟨Z1351,Z4974,Z1351,Z1351⟩,⟨Z2172,(R Z5492 u86 86),Z2172,Z2172⟩,⟨(R (R Z2839 u103 103) u127 127),Z6132,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z547,(R Z4250 u127 127),(R (R Z7293 u16 16) u80 80),Z547⟩,⟨(R u29 Z1470 29),Z5133,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2303 45),(R (R Z5647 u60 60) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6316 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z722,(R Z4523 u103 103),(R (R Z7451 u16 16) u80 80),Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5253,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z5801 u127 127),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3463,Z6606,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3729,Z6879,Z139⟩,⟨(R u88 Z1177 88),Z4904,Z7719,(R u88 Z1177 88)⟩,⟨Z1974,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1974,Z1974⟩,⟨(R (R Z2676 u84 84) u124 124),Z6002,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4134,(R (R Z7078 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1380,(R Z5021 u103 103),Z1380,Z1380⟩,⟨Z2196,(R (R Z5518 u60 60) u124 124),Z2196,Z2196⟩,⟨(R u88 Z2876 88),(R (R Z6176 u16 16) u80 80),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z569,(R (R (R Z4303 u60 60) u84 84) u124 124),Z7318,Z569⟩,⟨(R u93 Z1491 93),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),Z5688,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3272 64),(R (R Z6344 u16 16) u80 80),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4592 u103 103),(R (R Z7474 u16 16) u80 80),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1763,(R Z5287 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2510 113),(R (R Z5822 u103 103) u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3527,Z6680,Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33215 ok33215)
