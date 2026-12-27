import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s30323 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 3825606665) (lf 864774696976515096) (lf 3825606665) (lf 3825606665)) (node (lf 1646665) (lf 1130537660042870852) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 9076843001849941131286) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 4899151881) (lf 16913031292) (lf 4899151881) (lf 4899151881)) (node (lf 7583834161) (lf 900815588220796974) (lf 7583834161) (lf 7583834161)) (node (lf 8707854109071898083468) (lf 1107960283042938888) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510795824) (lf 140753461166112) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237015) (lf 105563317338136) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 1080976068271833164) (lf 31339772813337) (lf 31339772813337)) (node (lf 5839069209) (lf 828739301008474124) (lf 5839069209) (lf 5839069209)) (node (lf 2056427) (lf 1098969576328527910) (lf 2056427) (lf 2056427))) (node (node (lf 12617678988) (lf 112163071557696) (lf 12617678988) (lf 12617678988)) (node (lf 4362592303) (lf 1130512368188047382) (lf 4362592303) (lf 4362592303)) (node (lf 843811) (lf 9003083042754686468110) (lf 843811) (lf 843811)) (node (lf 3162407) (lf 9002947957855609290808) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 8855446045267516456984) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259970569) (lf 1130533264412213352) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016382146554406048989228) (lf 1071946878649925664) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624270987) (lf 1080971124496269356) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740197) (lf 7379562419573154644020) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396716465226540220488) (lf 8560036922513145774088) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1153054011597586640) (lf 882795691481890852) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 118208171548823) (lf 10603839518) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543129) (lf 1130494775062216712) (lf 4362543129) (lf 4362543129)) (node (lf 1810643) (lf 9076473702282449567758) (lf 1810643) (lf 1810643)) (node (lf 210014640521278) (lf 9076861025044543668262) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 35736342749209) (lf 117661435084876) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 17181925408) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 9076536755975767752724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 8560226106682844512324) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 846771849111306380) (lf 9298077834343338311710) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 936859236700815496) (lf 140754334679156) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8855504637150434525356) (lf 130849266073632) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961448981879698046982) (lf 918839888039215168) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002857884217955877012) (lf 8265042165009354391606) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1089988771729391762) (lf 7231952413996934955016) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104664461493) (lf 9076626836764408348708) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1253401) (lf 131952938975276) (lf 1253401) (lf 1253401)) (node (lf 516139) (lf 1130504670935449612) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 7305649321597894688782) (lf 8389369933) (lf 8389369933)) (node (lf 3260675) (lf 936857579513495600) (lf 3260675) (lf 3260675))) (node (node (lf 810742502000967812) (lf 131956428636256) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 581699) (lf 1130512369261789222) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 6789140491931134230550) (lf 15906676901) (lf 15906676901)) (node (lf 3195205) (lf 9076843028238220197958) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764852231) (lf 13423108168) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 900814488709169196) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 7231799291609604079624) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957436268718) (lf 1062958370958917664) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 14161207443) (lf 13086916686) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 8855355999663247949896) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164759) (lf 8560181037701221892104) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805928128694) (lf 8707908128071660404772) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 2214797321) (lf 12080234548) (lf 2214797321) (lf 2214797321)) (node (lf 8389140541) (lf 1130537656418992142) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 891790796242944014) (lf 15101321431) (lf 15101321431)) (node (lf 3244303) (lf 1099009158747635760) (lf 3244303) (lf 3244303))) (node (node (lf 3288653861) (lf 6715398552731947221016) (lf 3288653861) (lf 3288653861)) (node (lf 8412634141899923931268) (lf 138005219033136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 140747555078166) (lf 15638257831) (lf 15638257831)) (node (lf 3539279) (lf 9076897090125446414440) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 155659) (lf 3178861) (lf 155659) (lf 155659)) (node (lf 10920940896786848202788) (lf 8265060162915189489688) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 40136939708425) (lf 1130531063107223622) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 1153052356557783062) (lf 16040960235) (lf 16040960235))) (node (node (lf 83572078723204) (lf 819744752580083736) (lf 83572078723204) (lf 83572078723204)) (node (lf 12148170899) (lf 8855337970971087274030) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806735) (lf 6789140484234552836104) (lf 61028331806735) (lf 61028331806735)) (node (lf 141303419363565) (lf 747687701318516772) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 47830836387863) (lf 10201235480) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543159) (lf 131948912214094) (lf 4362543159) (lf 4362543159)) (node (lf 696393) (lf 7305649320498383061004) (lf 696393) (lf 696393)) (node (lf 1711436585662906428) (lf 7674674288259443916838) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 120958896734348) (lf 123158187999296) (lf 120958896734348) (lf 120958896734348)) (node (lf 4228309023) (lf 140754333909014) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 6051207677487115059220) (lf 1990885) (lf 1990885)) (node (lf 3457321) (lf 9076843020541638803512) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 33538393350157) (lf 8264916051025648255006) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028745) (lf 140754334580840) (lf 7047028745) (lf 7047028745)) (node (lf 139104127639725) (lf 91262686642208) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1206988890263601156) (lf 864786796906020910) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 134702322573461) (lf 7527172400960118521908) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556937) (lf 9076545756577952743432) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662515) (lf 1062939679261065252) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985488019) (lf 131951999451166) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719513) (lf 1130512367248523272) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827019) (lf 78068547059726) (lf 1827019) (lf 1827019)) (node (lf 141304224686273) (lf 891813885987192880) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10625756967207516225560) (lf 688206) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 11806208975238779568160) (lf 1130511269615927332) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258181) (lf 9002839851673342902292) (lf 7047258181) (lf 7047258181)) (node (lf 3391803) (lf 8781695121958818873412) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 13086916643) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763625100) (lf 1080950779504394270) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044949476249731208) (lf 639585916024897544) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1957999) (lf 1044936275599491104) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911367) (lf 1135012670153392192) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508519) (lf 1135007169977679926) (lf 65424767508519) (lf 65424767508519)) (node (lf 7852433477) (lf 8707691939896383438856) (lf 7852433477) (lf 7852433477)) (node (lf 134706416615604) (lf 7674737337554715590692) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 31338296188951) (lf 105564793733166) (lf 31338296188951) (lf 31338296188951)) (node (lf 1548467) (lf 1130534357749841932) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 8781388847497343172622) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 140750776483888) (lf 3514795) (lf 3514795))) (node (node (lf 8412526040113556504708) (lf 711652309242986520) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 1130534359494672422) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 8560027923010472411158) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342661) (lf 9076897071433748742214) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 13691805772) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260750) (lf 8855337969871575646252) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871749) (lf 8707538817509052563464) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946281) (lf 1044949469739221024) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182981044251920580612) (lf 138549404860500) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135801968418983) (lf 1008916274136858696) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951430) (lf 8707800026287440527368) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986913385) (lf 1153049058962374692) (lf 7986913385) (lf 7986913385))) (node (node (lf 101715094462613) (lf 131953475846196) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559221) (lf 137998641790996) (lf 12953559221) (lf 12953559221)) (node (lf 6510223393) (lf 140747018207246) (lf 6510223393) (lf 6510223393)) (node (lf 3195157) (lf 140753998102576) (lf 3195157) (lf 3195157))) (node (node (lf 3825606695) (lf 8855220865286147522584) (lf 3825606695) (lf 3825606695)) (node (lf 98531217821735768226848834) (lf 1130517868027969592) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781959) (lf 9002839852772854530070) (lf 16577781959) (lf 16577781959)) (node (lf 3342673) (lf 1153056760375722092) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 1080947480969461784) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047028807) (lf 1130538759688732742) (lf 7047028807) (lf 7047028807)) (node (lf 15772246187) (lf 747687700647411744) (lf 15772246187) (lf 15772246187))) (node (node (lf 109961364447366) (lf 810737553727979550) (lf 109961364447366) (lf 109961364447366)) (node (lf 8929043885775664726162) (lf 963865983540903982) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 8560027915313891016712) (lf 1712209) (lf 1712209)) (node (lf 141303419363537) (lf 7674593222366639472676) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84023517438318590189256710) (lf 138548666662936) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362543157) (lf 1008923970718318676) (lf 4362543157) (lf 4362543157)) (node (lf 794649) (lf 891789696731316236) (lf 794649) (lf 794649)) (node (lf 141304224719069) (lf 8560172046994641551398) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86441664369572614550798350) (lf 13422411848) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516127) (lf 138001863180320) (lf 516127) (lf 516127)) (node (lf 1990887) (lf 828743699054985236) (lf 1990887) (lf 1990887)) (node (lf 3457325) (lf 1153052358839484472) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238059478307651620) (lf 9297969747952281223198) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035271) (lf 1108015258624950299) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507057823917) (lf 1098969576328445984) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13758472331) (lf 864790095440904244) (lf 13758472331) (lf 13758472331)) (node (lf 134702591025317) (lf 8855337974269622157364) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734856) (lf 891787497708060680) (lf 123159329734856) (lf 123159329734856)) (node (lf 9224480056519836713138) (lf 140748494602276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171532423) (lf 100067101294636) (lf 118208171532423) (lf 118208171532423)) (node (lf 864792845495992472) (lf 1130534357481406472) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056395) (lf 1062927584633028622) (lf 2056395) (lf 2056395)) (node (lf 141304157569216) (lf 1071957873766367280) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1351843) (lf 16912449614) (lf 1351843) (lf 1351843)) (node (lf 141300197744825) (lf 1130533259848810532) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564517) (lf 738672804677025814) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 9076861041537218084932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 10603749406) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026184060943) (lf 7895990184446622285868) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980235) (lf 8559928836122088685576) (lf 13758980235) (lf 13758980235)) (node (lf 62129856700463) (lf 891820483057057824) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 95668115988618) (lf 963880282359513160) (lf 95668115988618) (lf 95668115988618)) (node (lf 93696104730989123407855654) (lf 8265042170506912530496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 1153022668803866632) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 9002902910864219226148) (lf 974935) (lf 974935))) (node (node (lf 3825410071) (lf 11677630510) (lf 3825410071) (lf 3825410071)) (node (lf 1564843) (lf 1130494775464869902) (lf 1564843) (lf 1564843)) (node (lf 6510338127) (lf 747675606690611214) (lf 6510338127) (lf 6510338127)) (node (lf 3211529) (lf 1062977062656868400) (lf 3211529) (lf 3211529))) (node (node (lf 100617059360903) (lf 8855148807692109463576) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926090784102505085681668) (lf 138001057775664) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986864231) (lf 9076536757075279380502) (lf 7986864231) (lf 7986864231)) (node (lf 3260743) (lf 1153049061915164752) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134610055) (lf 1597524) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622125) (lf 1135001672419541036) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724033677) (lf 738665108095631368) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913457) (lf 1099005860212703264) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268876947) (lf 1080981571400237142) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 1008916274136907848) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 9003056017858387312648) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974905) (lf 1153055656032239652) (lf 974905) (lf 974905))) (node (node (lf 84122707067016) (lf 112162400469046) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685058221) (lf 1130533258775068692) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942032) (lf 7305793436785970806798) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277079) (lf 1153029269094957112) (lf 3277079) (lf 3277079))) (node (node (lf 7046897703) (lf 7896017195049270280216) (lf 7046897703) (lf 7046897703)) (node (lf 127008023060679) (lf 1130537659237564472) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584161865) (lf 7674737329858134196246) (lf 7584161865) (lf 7584161865)) (lf 3342681)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 1134990677303263256) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 1130534362313244752) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930637) (lf 891802890870751264) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9597722763) (lf 1134996726899245086) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 8855401021365870575662) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192783) (lf 747672308155727880) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419314385) (lf 9002758795676143108132) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 100615582834835) (lf 100066161770526) (lf 100615582834835) (lf 100615582834835)) (node (lf 466997) (lf 1135039055815114836) (lf 466997) (lf 466997)) (node (lf 761939) (lf 6051198666989325418510) (lf 761939) (lf 761939)) (node (lf 9445872513899808129212) (lf 8781587019075087368230) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 122056462221454) (lf 131954818023496) (lf 122056462221454) (lf 122056462221454)) (node (lf 12819292335) (lf 138004547862560) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 7674584206371291693076) (lf 1925315) (lf 1925315)) (node (lf 3375413) (lf 8560181070686570725444) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 8265006123018195828766) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 1130538762373087342) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127590573) (lf 107756703318048) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891447050372) (lf 1008906383028650038) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6936804533563976614036) (lf 864791189650931766) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 1071931485487235080) (lf 5839167571) (lf 5839167571)) (node (lf 8389566517) (lf 8560118002699601379364) (lf 8389566517) (lf 8389566517))) (node (node (lf 7895918115861830975622) (lf 11543363628) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516157) (lf 1130481581190922252) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 6125057700878335901710) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 936856480001851440) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 16912449620) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 140754334023716) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241477) (lf 1071939182068498454) (lf 15638241477) (lf 15638241477)) (node (lf 3506497) (lf 9076734941847163109446) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 12080930868) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 9297969755648862617644) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388872717) (lf 6789068426640514777096) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058031) (lf 1107993268392067104) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3422740499) (lf 1135017070347386952) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957927) (lf 1008911876090396736) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 8707745983091911983112) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805995245751) (lf 8781587017975575740452) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 31337759285257) (lf 138550143057966) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056363) (lf 1130512367651176462) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 8781397854696597929998) (lf 6376054815) (lf 6376054815)) (node (lf 3244301) (lf 140753058463792) (lf 3244301) (lf 3244301))) (node (node (lf 1035927981531652258) (lf 774702704428941336) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125907840344261) (lf 138004279394352) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 9076545764274534137878) (lf 6912794663) (lf 6912794663)) (node (lf 3457357) (lf 9003074085033454960744) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355901063) (lf 15033983072) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446959) (lf 819750794927980590) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898132676) (lf 882780298318970888) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722499121) (lf 1099008059235991584) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12147957909) (lf 94568200896536) (lf 12147957909) (lf 12147957909)) (node (lf 9076653868811560468630) (lf 8855446071655795523656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839167513) (lf 1153055654153191432) (lf 5839167513) (lf 5839167513)) (node (lf 860217) (lf 891803990382477350) (lf 860217) (lf 860217))) (node (node (lf 101165338624136) (lf 123157516910646) (lf 101165338624136) (lf 101165338624136)) (node (lf 16980091053) (lf 1130494776001740822) (lf 16980091053) (lf 16980091053)) (node (lf 140752589668560) (lf 9076689875064563744782) (lf 140752589668560) (lf 140752589668560)) (node (lf 3490079) (lf 9002902921859335503928) (lf 3490079) (lf 3490079))) (node (node (lf 7046832165) (lf 8855256894083166552088) (lf 7046832165) (lf 7046832165)) (node (lf 963880284776317062) (lf 1130517868833275972) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132506789388489) (lf 8781587010278994346006) (lf 132506789388489) (lf 132506789388489)) (lf 3490139))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 90117) (lf 90117)) (node (lf 7046897713) (lf 7896071238244798824472) (lf 7046897713) (lf 7046897713)) (node (lf 44535120453701) (lf 1130538759554515012) (lf 44535120453701) (lf 44535120453701)) (node (lf 131957033582792) (lf 1153049058022850582) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 9740205143286557491204) (lf 774708756306296856) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1466419) (lf 900815588623450158) (lf 1466419) (lf 1466419)) (node (lf 44535523139655) (lf 140746615422984) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488242360368) (lf 1108019656671526944) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 17044108140563) (lf 109961363914776) (lf 17044108140563) (lf 17044108140563)) (node (lf 3825655861) (lf 1135019264605585484) (lf 3825655861) (lf 3825655861)) (node (lf 712729) (lf 936825693675978764) (lf 712729) (lf 712729)) (node (lf 2072701) (lf 1107976775717486630) (lf 2072701) (lf 2072701))) (node (node (lf 14765162636) (lf 12885540928) (lf 14765162636) (lf 14765162636)) (node (lf 4362592287) (lf 1130531059885998102) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 1153052356020912142) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227943) (lf 1153035866164822072) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3408249) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 9298167903037351002136) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047094345) (lf 1130534363923857512) (lf 7047094345) (lf 7047094345)) (node (lf 139104396091627) (lf 1098968476816801824) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624500363) (lf 1135001675037114412) (lf 13624500363) (lf 13624500363)) (node (lf 101716973740181) (lf 864790090139303988) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716473473078771788) (lf 8707610875103090622472) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7986913395) (lf 891802890870849572) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615582834823) (lf 10603888670) (lf 100615582834823) (lf 100615582834823)) (node (lf 466969) (lf 137997836484616) (lf 466969) (lf 466969)) (node (lf 1810635) (lf 1153003977508569102) (lf 1810635) (lf 1810635)) (node (lf 210014103650366) (lf 1153052357631524902) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 53328528793625) (lf 123158993305676) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738221944865) (lf 1130494776941264932) (lf 35738221944865) (lf 35738221944865)) (node (lf 1876069) (lf 828743699055116308) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 8707800059272789360708) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763674276) (lf 963857187447881758) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560226109437932765320) (lf 140754334695542) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9298240007368015970476) (lf 134148203610144) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9961593105863866925062) (lf 105564055699520) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9002857885867424645268) (lf 8855337975369133785142) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933445) (lf 7305739390291907379208) (lf 5704933445) (lf 5704933445)) (node (lf 138554908754148) (lf 7305793448880598712356) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13745439023113) (lf 138550008840236) (lf 13745439023113) (lf 13745439023113)) (node (lf 417835) (lf 1130511268005314572) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 7674584203072756809742) (lf 15101305037) (lf 15101305037)) (node (lf 3416479) (lf 1044943972181000240) (lf 3416479) (lf 3416479))) (node (node (lf 1026919682631049378) (lf 138553498501216) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1614019) (lf 1130517866820010022) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 7231862349700968775702) (lf 16443547845) (lf 16443547845)) (node (lf 3227973) (lf 9076861042636729712710) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617434119) (lf 13423370312) (lf 2617434119) (lf 2617434119)) (node (lf 855780147877691534) (lf 900814489111822380) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724082885) (lf 7305586267904576503816) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957436235950) (lf 1071965570347876384) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 945853788350218387) (lf 117660831105102) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101717107859607) (lf 9298077857433082495048) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 8707754990291166740488) (lf 135804653068487) (lf 135804653068487)) (node (lf 1112522164304265398) (lf 8781695104366632828964) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3825475609) (lf 12080283700) (lf 3825475609) (lf 3825475609)) (node (lf 4094074925) (lf 1130538755930636302) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 936826793187737614) (lf 15101321375) (lf 15101321375)) (node (lf 3260687) (lf 1108016358136594480) (lf 3260687) (lf 3260687))) (node (node (lf 3825524773) (lf 7527055291976643887128) (lf 3825524773) (lf 3825524773)) (node (lf 1026930679425286276) (lf 17181925424) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577847527) (lf 7305739397988488773654) (lf 16577847527) (lf 16577847527)) (node (lf 3178833) (lf 1153055660595642472) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940896786177097736) (lf 83568521494552) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 5436416071) (lf 1130533262130511942) (lf 5436416071) (lf 5436416071)) (node (lf 15906726091) (lf 9076897045045469675542) (lf 15906726091) (lf 15906726091))) (node (node (lf 900803497552822404) (lf 864780748853870616) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16308936883) (lf 9298059828740921819182) (lf 16308936883) (lf 16308936883)) (node (lf 61028197523471) (lf 7231862342004387381256) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192107217) (lf 6789149506826970382372) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 47832447000599) (lf 117657945423896) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655833) (lf 138546787287118) (lf 3825655833) (lf 3825655833)) (node (lf 5704851481) (lf 7674584201973245181964) (lf 5704851481) (lf 5704851481)) (node (lf 1711436585126035516) (lf 8560118003799113007142) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1302559) (lf 131954281152576) (lf 1302559) (lf 1302559)) (node (lf 516151) (lf 137999715434528) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 1153003977911222292) (lf 1876163) (lf 1876163)) (node (lf 3309867) (lf 8781713129760258621496) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 783713201815928862) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614661) (lf 1071986461069115419) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307900154029) (lf 828753594659684384) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9887797121270128132100) (lf 918829992434565166) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103916265447589) (lf 900818886755680308) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178579145) (lf 1153012773199069192) (lf 132505178579145) (lf 132505178579145)) (node (lf 16577880275) (lf 1071946878650023972) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532435) (lf 138549069316126) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288703129) (lf 1130517864806744072) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056415) (lf 882783596853854222) (lf 2056415) (lf 2056415)) (node (lf 141304224555201) (lf 936849882931986480) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 303139) (lf 14362001486) (lf 303139) (lf 303139)) (node (lf 11806208975238779502624) (lf 1130512369127571492) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7852630117) (lf 1153022669609173012) (lf 7852630117) (lf 7852630117)) (node (lf 3440955) (lf 9003056050843736145988) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074183301) (lf 10939990040) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 1134993975838146590) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 6051171642093026263048) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 1098979471933243424) (lf 7584211051) (lf 7584211051))) (node (node (lf 783713206178758790) (lf 918844288233209928) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508503) (lf 8855401025763917086774) (lf 65424767508503) (lf 65424767508503)) (node (lf 5704818709) (lf 8781478916191355863048) (lf 5704818709) (lf 5704818709)) (node (lf 138554908639412) (lf 8560181053094384680996) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 2214797335) (lf 109962840309806) (lf 2214797335) (lf 2214797335)) (node (lf 1548459) (lf 1130537656284774412) (lf 1548459) (lf 1548459)) (node (lf 1810637) (lf 9002749776382260445198) (lf 1810637) (lf 1810637)) (node (lf 3547567) (lf 1044949469739221040) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 711652309645639704) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1130537658029604902) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 8707601875600417259542) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 8707908152260916215888) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 1335374) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664227982) (lf 9298059827641410191404) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 112713566560397) (lf 8781325793804024987656) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946257) (lf 1062963868517138464) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10182981059645284720658) (lf 138551552344148) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 135802505322663) (lf 1080973869248528456) (lf 135802505322663) (lf 135802505322663)) (node (lf 999917328870719638) (lf 1153035862943596552) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 974965) (lf 9076861023945032040484) (lf 974965) (lf 974965))) (node (node (lf 101715094462601) (lf 138550545711156) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559213) (lf 1130512368053829652) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600452128) (lf 8560117990604973473806) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3277077) (lf 7305793459875714990136) (lf 3277077) (lf 3277077))) (node (node (lf 3288653833) (lf 6715425574329711493144) (lf 3288653833) (lf 3288653833)) (node (lf 98530627489893313900199942) (lf 1130531062167699512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781927) (lf 9076626829067826954262) (lf 16577781927) (lf 16577781927)) (node (lf 3424599) (lf 1153056760509939822) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 1134990677303214104) (lf 11745468587) (lf 11745468587)) (node (lf 4899528713) (lf 140754334302278) (lf 4899528713) (lf 4899528713)) (node (lf 9224444023324234301610) (lf 90163174998048) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 109961364447364) (lf 819744752982736926) (lf 109961364447364) (lf 109961364447364)) (node (lf 1482805) (lf 1080959575597367342) (lf 1482805) (lf 1482805)) (node (lf 44535523156041) (lf 8707601867903835865096) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303419347177) (lf 8560036937906308562980) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 84023517546404981246148614) (lf 94568603549726) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953542169) (lf 1080981565829988436) (lf 35737953542169) (lf 35737953542169)) (node (lf 598041) (lf 8707691942095406694412) (lf 598041) (lf 598041)) (node (lf 141304224719037) (lf 8560181054193896308774) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86441664369572064459407374) (lf 13422461000) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 138001997414432) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 1107966880112705556) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 9076897063737167347768) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307651596) (lf 819741998834958366) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455614601) (lf 1130538762238869612) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104396091597) (lf 1107976775717404704) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11610988677) (lf 1008905283517022260) (lf 11610988677) (lf 11610988677)) (node (lf 134702591025301) (lf 9298059832039456702516) (lf 134702591025301) (lf 134702591025301)) (node (lf 131955422757064) (lf 936823494652854280) (lf 131955422757064) (lf 131955422757064)) (node (lf 2007157) (lf 7231952429390097743908) (lf 2007157) (lf 2007157))) (node (node (lf 118209782210711) (lf 105564659515436) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717040857240) (lf 1130537656016338952) (lf 101717040857240) (lf 101717040857240)) (node (lf 1126021967398977738) (lf 1071934784021987342) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 141304157438144) (lf 1098979471933243440) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1368227) (lf 14362001492) (lf 1368227) (lf 1368227)) (node (lf 141300197728441) (lf 1130534359360454692) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778560549) (lf 82466593570838) (lf 6778560549) (lf 6778560549)) (node (lf 3375425) (lf 1153051260133146692) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 11544059948) (lf 1105927) (lf 1105927)) (node (lf 61026049810471) (lf 7379508371979579588652) (lf 61026049810471) (lf 61026049810471)) (node (lf 1053954476615417994) (lf 5534689829625983565832) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449731119) (lf 936856480001851424) (lf 7449731119) (lf 7449731119))) (node (node (lf 95668115988614) (lf 963880284506996808) (lf 95668115988614) (lf 95668115988614)) (node (lf 93696104730989123407855638) (lf 9298059838636526469184) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986667591) (lf 7305793433487435923464) (lf 7986667591) (lf 7986667591)) (node (lf 974903) (lf 9076689887159191650340) (lf 974903) (lf 974903))) (node (node (lf 18143619751945) (lf 117659421818926) (lf 18143619751945) (lf 18143619751945)) (node (lf 2056383) (lf 137998239137806) (lf 2056383) (lf 2056383)) (node (lf 794719) (lf 7305658328797149446158) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 1071984262045827120) (lf 3326217) (lf 3326217))) (node (node (lf 127005875364007) (lf 9297870665461944008728) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 138001863180336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 1153011674626949142) (lf 7449927751) (lf 7449927751)) (node (lf 3293511) (lf 8781713142954398154832) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 14362001443) (lf 11208351879) (lf 11208351879)) (node (lf 62125695688749) (lf 9298167914032467279916) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306155323533) (lf 747672307484590088) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856716849) (lf 1108013059601661984) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516071190675) (lf 1135024764781297750) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925142) (lf 1080973869248577608) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 9076842994153359736840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958569) (lf 1153056755543883812) (lf 958569) (lf 958569))) (node (node (lf 101165338640532) (lf 12214452278) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548469) (lf 1130534358286712852) (lf 1548469) (lf 1548469)) (node (lf 123709958095056) (lf 8560172033800502018062) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359007) (lf 7674737348549831868472) (lf 3359007) (lf 3359007))) (node (node (lf 7046750217) (lf 8855247886883911794712) (lf 7046750217) (lf 7046750217)) (node (lf 118210990497927) (lf 1130538758749208632) (lf 118210990497927) (lf 118210990497927)) (node (lf 925801) (lf 8560181045397803286550) (lf 925801) (lf 925801)) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (node (lf 15772016811) (lf 8265105198911463276568) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 1130537660848177232) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930605) (lf 936838887815544864) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476770955) (lf 810742501865848876) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 7084369478396991160372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192781) (lf 6789149491433807593480) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919587536) (lf 9076545771971115532324) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118207768879251) (lf 105563719991326) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639449) (lf 1130480481410842632) (lf 3825639449) (lf 3825639449)) (node (lf 778267) (lf 6051207674188580175886) (lf 778267) (lf 778267)) (node (lf 9335178535360133824700) (lf 8707908129171172032550) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 122058542669974) (lf 138551887888456) (lf 122058542669974) (lf 122058542669974)) (node (lf 12819292319) (lf 138004682096672) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 8560027921910960783380) (lf 1925283) (lf 1925283)) (node (lf 3391797) (lf 8707755023276515573828) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125925) (lf 7527172388865490616350) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 140754334629998) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127393965) (lf 108856349163552) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171471) (lf 1080963977066709046) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 8265006136212335362102) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 1098953083654111240) (lf 16309215443) (lf 16309215443)) (node (lf 7852433461) (lf 8707691955289546227748) (lf 7852433461) (lf 7852433461))) (node (node (lf 7896026205551489900690) (lf 11543412780) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499763) (lf 1130484879725854732) (lf 499763) (lf 499763)) (node (lf 8389402717) (lf 738668407435853838) (lf 8389402717) (lf 8389402717)) (node (lf 3195139) (lf 1044942872669356080) (lf 3195139) (lf 3195139))) (node (node (lf 3557138469) (lf 123159664394326) (lf 3557138469) (lf 3557138469)) (node (lf 140750441922744) (lf 137999849750566) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241445) (lf 1107967979624333334) (lf 15638241445) (lf 15638241445)) (node (lf 3522881) (lf 8707908146763358076998) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764803079) (lf 12215148598) (lf 4764803079) (lf 4764803079)) (node (lf 96218744414351) (lf 864785692092792876) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162573) (lf 1153002877594271752) (lf 59928820162573) (lf 59928820162573)) (node (lf 131957436268774) (lf 140750642249760) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10134659219) (lf 112163272900684) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 1135012667535818816) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038389123694614) (lf 9076680864566774104072) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135805189939383) (lf 9002947946860493013028) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1677893641) (lf 105565196386356) (lf 1677893641) (lf 1677893641)) (node (lf 1126004373065187498) (lf 1130517865209397262) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778319) (lf 9076545759876487626766) (lf 778319) (lf 778319)) (node (lf 3260685) (lf 1071986461069115440) (lf 3260685) (lf 3260685))) (node (node (lf 1035923583015338118) (lf 7895981166252251250712) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713432342661) (lf 138004547862576) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 1153012774138593302) (lf 16040927463) (lf 16040927463)) (node (lf 3490125) (lf 9076861061328427384936) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13356032135) (lf 16107462768) (lf 13356032135) (lf 13356032135)) (node (lf 4362477613) (lf 7896026214343152943150) (lf 4362477613) (lf 4362477613)) (node (lf 8117504253868195217548) (lf 891787497707929608) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454063665) (lf 1108015258624950304) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516071190661) (lf 95667712540696) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 9298167929425630068808) (lf 1515577) (lf 1515577)) (node (lf 6510272585) (lf 1153056753664835592) (lf 6510272585) (lf 6510272585)) (node (lf 1693418338862825528) (lf 936839987327270950) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 253979) (lf 131953610063926) (lf 253979) (lf 253979)) (node (lf 2072765) (lf 137998776008726) (lf 2072765) (lf 2072765)) (node (lf 140752589652176) (lf 8781587005880947834894) (lf 140752589652176) (lf 140752589652176)) (node (lf 3244321) (lf 9076689898154307928120) (lf 3244321) (lf 3244321))) (node (node (lf 3825508361) (lf 7379562404179991855128) (lf 3825508361) (lf 3825508361)) (node (lf 1035937878814244998) (lf 1130531062973005892) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1080992019110461640) (lf 9076734915458884042774) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 155653) (lf 155653)) (node (lf 7046832137) (lf 7896107267041817853976) (lf 7046832137) (lf 7046832137)) (node (lf 4899528773) (lf 140754334285892) (lf 4899528773) (lf 4899528773)) (node (lf 131957033566408) (lf 9076861016248450646038) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 110511187370119) (lf 783715955561054232) (lf 110511187370119) (lf 110511187370119)) (node (lf 3691421747) (lf 7896107279136445759534) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806791) (lf 6125057697579801018376) (lf 61028331806791) (lf 61028331806791)) (node (lf 13577312604388730732592) (lf 140753863868448) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 17044108140551) (lf 112160387203096) (lf 17044108140551) (lf 17044108140551)) (node (lf 4362543159) (lf 8265105227498765598796) (lf 4362543159) (lf 4362543159)) (node (lf 794709) (lf 1107962482066194444) (lf 794709) (lf 794709)) (node (lf 1711436585663037532) (lf 140748628820006) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 14765490324) (lf 12885590080) (lf 14765490324) (lf 14765490324)) (node (lf 532543) (lf 1130534358420930582) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 9076897040647423164430) (lf 1892581) (lf 1892581)) (node (lf 3260711) (lf 8781695115361749106744) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 9298239960631389061144) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416009) (lf 1130537662458789992) (lf 5436416009) (lf 5436416009)) (node (lf 132507057873101) (lf 1107975676205760544) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 909820592747806859) (lf 810743601377476654) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702591025331) (lf 8265006135112823734324) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396716473473078771784) (lf 8781397851398063046664) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16577896691) (lf 936838887815643172) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879239) (lf 117658348077086) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719541) (lf 1130504670667014152) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 738668406630514702) (lf 2056413) (lf 2056413)) (node (lf 1720439936224313406) (lf 1153055656166457382) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 53330676293663) (lf 131955086458956) (lf 53330676293663) (lf 53330676293663)) (node (lf 35737953509409) (lf 90163174998043) (lf 35737953509409) (lf 35737953509409)) (node (lf 7315726437) (lf 140747420860436) (lf 7315726437) (lf 7315726437)) (node (lf 3424567) (lf 1153035866970128452) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 1062944631225090188) (lf 1080950779504345118) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044945627757707400) (lf 6124949611188743929864) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298226494919463764140) (lf 135247849455648) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961593105864873598982) (lf 963875884313002048) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1499191) (lf 9298059833138968330294) (lf 1499191) (lf 1499191)) (node (lf 5704933397) (lf 7674674271766769500168) (lf 5704933397) (lf 5704933397)) (node (lf 1135041812513980596) (lf 7674728330355460833316) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1677910037) (lf 98967723868206) (lf 1677910037) (lf 1677910037)) (node (lf 11584834534455200006170) (lf 1130517865075179532) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 16980386013) (lf 8560027918612425900046) (lf 16980386013) (lf 16980386013)) (node (lf 3449251) (lf 1062958370958917680) (lf 3449251) (lf 3449251))) (node (node (lf 1026915284114751620) (lf 138554572243056) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 1130531060959739942) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 7305649325995941199894) (lf 16443547813) (lf 16443547813)) (node (lf 3260741) (lf 9076870049835984470086) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764917767) (lf 13690830883) (lf 4764917767) (lf 4764917767)) (node (lf 1071961176664260774) (lf 7896107278036934131756) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306155323595) (lf 7674521149379438624776) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407344877742) (lf 1107994367903711264) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1220629) (lf 131954482479182) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 109956800561224) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 1153030365385375752) (lf 122609976533143) (lf 122609976533143)) (node (lf 135805122822326) (lf 9003056033251550101540) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 3825410057) (lf 117659824472116) (lf 3825410057) (lf 3825410057)) (node (lf 8389107765) (lf 140754333843470) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 1044913185855242254) (lf 14967038111) (lf 14967038111)) (node (lf 3293455) (lf 140753461166128) (lf 3293455) (lf 3293455))) (node (node (lf 2617548809) (lf 783709903281045528) (lf 2617548809) (lf 2617548809)) (node (lf 1026932878448541828) (lf 1130511270958104632) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 7674674279463350894614) (lf 16040911047) (lf 16040911047)) (node (lf 3211601) (lf 9076870070726705397868) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 963853888912998424) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 1130534361642156102) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726059) (lf 1153055655092715542) (lf 15906726059) (lf 15906726059))) (node (node (lf 109960357789828) (lf 774708756708950046) (lf 109960357789828) (lf 109960357789828)) (node (lf 12282388627) (lf 8855355985369596788782) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465358) (lf 7305649318299359805448) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419363561) (lf 7231871364596804927524) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 47832447049751) (lf 123155503644696) (lf 47832447049751) (lf 47832447049751)) (node (lf 466999) (lf 1008923970718318670) (lf 466999) (lf 466999)) (node (lf 696345) (lf 8560036924712169029644) (lf 696345) (lf 696345)) (node (lf 14020088509751603462204) (lf 1153022670817132582) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 18144022421519) (lf 138551351017536) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228243487) (lf 137999849668640) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 738671705165398036) (lf 1876131) (lf 1876131)) (node (lf 3391789) (lf 9003074058645175894072) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 810734799982854174) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 1130534364192292972) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091621) (lf 1044926379994693664) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1207006484530044932) (lf 1008901984982138926) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 103916265447573) (lf 900818887158333492) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353741) (lf 828737101985349640) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577880243) (lf 1098968476816900132) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145171) (lf 95669054717996) (lf 118209782145171) (lf 118209782145171)) (node (lf 864792845495992472) (lf 1130531058946473992) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728715) (lf 891790796242812942) (lf 1728715) (lf 1728715)) (node (lf 141303419248833) (lf 1044936275599491120) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 319523) (lf 15033172046) (lf 319523) (lf 319523)) (node (lf 11806208975238511067168) (lf 1130517866685792292) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7315693637) (lf 8560181044298291658772) (lf 7315693637) (lf 7315693637)) (node (lf 3473723) (lf 1153049061109858372) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221666949) (lf 10603487262) (lf 13221666949) (lf 13221666949)) (node (lf 26941189316623) (lf 9298239963929923944478) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 6124958618387998687240) (lf 5302231115) (lf 5302231115)) (node (lf 7584211023) (lf 1107986671322202144) (lf 7584211023) (lf 7584211023))) (node (node (lf 86871016292486) (lf 109964249645128) (lf 86871016292486) (lf 86871016292486)) (node (lf 65424633159703) (lf 900825484228100160) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852433429) (lf 9002839845076273135624) (lf 7852433429) (lf 7852433429)) (node (lf 2023543) (lf 8707755005684329529380) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 112161863598126) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056381) (lf 1130538755796418572) (lf 2056381) (lf 2056381)) (node (lf 2072797) (lf 9076536752677232869390) (lf 2072797) (lf 2072797)) (node (lf 3383707) (lf 1062963868517138480) (lf 3383707) (lf 3383707))) (node (node (lf 3691372583) (lf 7895918115857467949080) (lf 3691372583) (lf 3691372583)) (node (lf 46734412161093) (lf 1130538757541249062) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 8781388851895389683734) (lf 7047274567) (lf 7047274567)) (node (lf 3211591) (lf 8781695128555888640080) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208302727) (lf 1597518) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 8855355984270085161004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 9076473698983914684424) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946225) (lf 1071971067906097184) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 83418980840614172431630340) (lf 1008923975214694486) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135801968320663) (lf 1135017065582280776) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 8707908112678497615880) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974953) (lf 9076870031144286797860) (lf 974953) (lf 974953))) (node (node (lf 101715094446217) (lf 105565330604086) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581245) (lf 1130517865612050452) (lf 1581245) (lf 1581245)) (node (lf 141302345490641) (lf 8781478919489890746382) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162391) (lf 8560172056890246201400) (lf 3162391) (lf 3162391))) (node (node (lf 7046832167) (lf 7084360455804573614104) (lf 7046832167) (lf 7046832167)) (node (lf 98531217785703672605851654) (lf 1130533261190987832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 1153022669743390742) (lf 15503777959) (lf 15503777959)) (lf 3211609)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 1008889885857841176) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 1130531063778312272) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 828752495148040224) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 864780749256523806) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 1135002771931168814) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412365) (lf 8781388844198808289288) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057856721) (lf 8707610890496253411364) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84023517546408279848181766) (lf 95668115193886) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362543157) (lf 1135024762163740756) (lf 4362543157) (lf 4362543157)) (node (lf 12691792315561036808216) (lf 8707754992490189996044) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 141304224653501) (lf 8781541983078813581350) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 105014031999119) (lf 117661166649416) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575599) (lf 138002668584992) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 738671705970737172) (lf 1892515) (lf 1892515)) (node (lf 3506479) (lf 1153055657374416952) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238057828838834188) (lf 8264961087021922041886) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595147913) (lf 140754334613612) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091565) (lf 140748628738080) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13758472325) (lf 864791194952532022) (lf 13758472325) (lf 13758472325)) (node (lf 134702859460757) (lf 1008905279020630068) (lf 134702859460757) (lf 134702859460757)) (node (lf 131956429430988) (lf 1044909887320358920) (lf 131956429430988) (lf 131956429430988)) (node (lf 8389566579) (lf 7305739405685070168100) (lf 8389566579) (lf 8389566579))) (node (node (lf 118209782145159) (lf 109962706092076) (lf 118209782145159) (lf 118209782145159)) (node (lf 105565532897432) (lf 1130538755527983112) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810525) (lf 1107963581577822222) (lf 1810525) (lf 1810525)) (node (lf 141303352131776) (lf 1107986671322202160) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1400995) (lf 15033172052) (lf 1400995) (lf 1400995)) (node (lf 106115624304824) (lf 1130537657895387172) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906709733) (lf 828744798566613014) (lf 15906709733) (lf 15906709733)) (node (lf 3408193) (lf 8560226107782356140102) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006706695) (lf 11543273516) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 810742496564248620) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 666607513789169672) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 1044942872669356064) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1204243) (lf 1080973874818842696) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 105558754050112) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839052823) (lf 7674728314962298044424) (lf 5839052823) (lf 5839052823)) (node (lf 7986667575) (lf 8560226089090658467876) (lf 7986667575) (lf 7986667575))) (node (node (lf 31338296188949) (lf 123156980039726) (lf 31338296188949) (lf 31338296188949)) (node (lf 1466539) (lf 1130504671069667342) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 7674593210272011567118) (lf 6510338079) (lf 6510338079)) (node (lf 3178765) (lf 1099005860212703280) (lf 3178765) (lf 3178765))) (node (node (lf 127005338427527) (lf 7379472332187444281368) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681115941660810297348) (lf 138001997414448) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798663) (lf 747680004737122326) (lf 7986798663) (lf 7986798663)) (node (lf 3342663) (lf 9076861048134287851600) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 14362894422) (lf 13355835527) (lf 13355835527)) (node (lf 4362477615) (lf 7379508373079091216430) (lf 4362477615) (lf 4362477615)) (node (lf 130306960629957) (lf 74770012176392) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722695761) (lf 140753058463776) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12147925139) (lf 1135030262339436640) (lf 12147925139) (lf 12147925139)) (node (lf 9076626847213796245654) (lf 1135017065582329928) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510272597) (lf 1153049057083326472) (lf 6510272597) (lf 6510272597)) (node (lf 7852597305) (lf 828753594659766310) (lf 7852597305) (lf 7852597305))) (node (node (lf 828746454143238280) (lf 12214501430) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980091061) (lf 1130537656821645332) (lf 16980091061) (lf 16980091061)) (node (lf 140752589668572) (lf 9002893891570336563214) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408159) (lf 8560181064089500958776) (lf 3408159) (lf 3408159))) (node (node (lf 3825606693) (lf 7084369463003828371480) (lf 3825606693) (lf 3825606693)) (node (lf 127007083520135) (lf 140754334187576) (lf 127007083520135) (lf 127007083520135)) (node (lf 860233) (lf 1153030366324899862) (lf 860233) (lf 860233)) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 8633859947400709554314) (lf 8855401009271242670104) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047028805) (lf 1130538760359821392) (lf 7047028805) (lf 7047028805)) (node (lf 62129722466349) (lf 1044925280483049504) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624254603) (lf 819749701120606252) (lf 13624254603) (lf 13624254603)) (node (lf 93091568007182266614972436) (lf 7379517383576880857140) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 101553901350691461298487368) (lf 7231871349203642138632) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1153054011731837136) (lf 1153012775078117412) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 87421443301511) (lf 109961766567966) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543129) (lf 1130481580922486792) (lf 4362543129) (lf 4362543129)) (node (lf 12765570287955020955674) (lf 7305586271203111387150) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 210014640652382) (lf 9076843010646034153510) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 122058542669966) (lf 13690847308) (lf 122058542669966) (lf 122058542669966)) (node (lf 12819226783) (lf 138005084799008) (lf 12819226783) (lf 12819226783)) (node (lf 1990851) (lf 8781388850795878055956) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 9002902928456405270596) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125901) (lf 900806792127774750) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 1108019656671526939) (lf 128107132035209) (lf 128107132035209)) (node (lf 9298240007368016167116) (lf 114354578391072) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 43432789794827) (lf 900825489529700416) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002857885867424759956) (lf 900819986669961270) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 1107960283043069960) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 8781478931584518651940) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7896026202252887867526) (lf 117659287601196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499755) (lf 1130494775330652172) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 6789140487533087719438) (lf 6241820749) (lf 6241820749)) (node (lf 3219847) (lf 1098986069003108400) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414894044026257412) (lf 131955757547606) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441906360) (lf 1130504672680280102) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443613413) (lf 6125057705276382412822) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 8781695123058330501190) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543626759) (lf 12886237248) (lf 1543626759) (lf 1543626759)) (node (lf 131403384971431) (lf 8265006130714777223212) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551661581) (lf 675614713043927048) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080995317913796782) (lf 936857579513495584) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013707411) (lf 963882483530252364) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 918844280381472840) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164807) (lf 1153029265873731592) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805928259798) (lf 9076734923155465437220) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 3825410069) (lf 109963242962996) (lf 3825410069) (lf 3825410069)) (node (lf 4362575925) (lf 1130531059349127182) (lf 4362575925) (lf 4362575925)) (node (lf 6375989279) (lf 1153012773601722382) (lf 6375989279) (lf 6375989279)) (node (lf 3293453) (lf 1099008059235991600) (lf 3293453) (lf 3293453))) (node (node (lf 1035927981061849222) (lf 8855211858086892765208) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026932878649893058) (lf 138004682096688) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577798375) (lf 891795194289455126) (lf 16577798375) (lf 16577798375)) (node (lf 3408207) (lf 9003083092232709718120) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7305658333200028598407) (lf 16107724912) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7583703085) (lf 7379562416274619760686) (lf 7583703085) (lf 7583703085)) (node (lf 8707800064226900869260) (lf 1044909887320227848) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992464) (lf 140753326932000) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147925125) (lf 98966247473176) (lf 12147925125) (lf 12147925125)) (node (lf 35737953558581) (lf 1080976068271784012) (lf 35737953558581) (lf 35737953558581)) (node (lf 794711) (lf 6051171644292049518604) (lf 794711) (lf 794711)) (node (lf 2072827) (lf 1044926379994775590) (lf 2072827) (lf 2072827))) (node (node (lf 12684796045) (lf 138550679928886) (lf 12684796045) (lf 12684796045)) (node (lf 1564735) (lf 1130504671606538262) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 9003056021156922195982) (lf 843877) (lf 843877)) (node (lf 3277089) (lf 8560226100085774745656) (lf 3277089) (lf 3277089))) (node (node (lf 7046897701) (lf 7527136356769936703512) (lf 7046897701) (lf 7046897701)) (node (lf 8486466154191170060422) (lf 1130533261996294212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957033582820) (lf 1153035863883120662) (lf 131957033582820) (lf 131957033582820)) (lf 3375457))))) (node (node (node (node (node (lf 90119) (lf 3309923) (lf 90119) (lf 90119)) (node (lf 7046897673) (lf 918817892102406168) (lf 7046897673) (lf 7046897673)) (node (lf 57729259987013) (lf 1130517868967493702) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 9076870023447705403414) (lf 7449976939) (lf 7449976939))) (node (node (lf 110511187370117) (lf 810737553325326360) (lf 110511187370117) (lf 110511187370117)) (node (lf 12282405043) (lf 8265042160611307880494) (lf 12282405043) (lf 12282405043)) (node (lf 44535523106831) (lf 738665108900970504) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192107241) (lf 140753998102560) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 30238650343447) (lf 10201186328) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558553) (lf 8855401037858544992332) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510256153) (lf 6789140486433576091660) (lf 6510256153) (lf 6510256153)) (node (lf 1711436585663037500) (lf 7305739406784581795878) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14765490316) (lf 117660629778496) (lf 14765490316) (lf 14765490316)) (node (lf 4228309039) (lf 1130537656955863062) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 675621310113693716) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 9003056044246666379320) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 774706002963824670) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 1130538761970434152) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873069) (lf 140748494503968) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1155085) (lf 819750800632234030) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 9298023803242437673012) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716473473078755400) (lf 9002758780282980319240) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16443662547) (lf 1044925280483147812) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782161559) (lf 123155906297886) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974297) (lf 1130511267736879112) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827027) (lf 747675606019473422) (lf 1827027) (lf 1827027)) (node (lf 141304224686305) (lf 882806686598234160) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 53330676293657) (lf 138552156323916) (lf 53330676293657) (lf 53330676293657)) (node (lf 11806208975238779568176) (lf 137999715532836) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852597349) (lf 7305739396888977145876) (lf 7852597349) (lf 7852597349)) (node (lf 3359035) (lf 8707908145663846449220) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763674252) (lf 1134993975838097438) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044949476249747592) (lf 8559919828922833928200) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9298240007367613317292) (lf 17180262432) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 96217938911371) (lf 1080969474624847936) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772796951) (lf 963870381587415094) (lf 31339772796951) (lf 31339772796951)) (node (lf 6241820693) (lf 8560117987306438590472) (lf 6241820693) (lf 6241820693)) (node (lf 138554908754100) (lf 8560172045895129923620) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 18143619768329) (lf 100067235512366) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564861) (lf 1130531059214909452) (lf 1564861) (lf 1564861)) (node (lf 1843421) (lf 8707601871202370748430) (lf 1843421) (lf 1843421)) (node (lf 3482023) (lf 1107994367903711280) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682161262724) (lf 6346391613663047041048) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663171) (lf 1130533259983028262) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 7674584207470803320854) (lf 15369543845) (lf 15369543845)) (node (lf 3293509) (lf 1153052359779008582) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 13691543628) (lf 4765048839) (lf 4765048839)) (node (lf 1071952929991475342) (lf 8265042159511796252716) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912724082829) (lf 8559964864919107715080) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 140750776483872) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 138551552344142) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669463) (lf 963880277192065096) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 8560226073697495678984) (lf 135804116066455) (lf 135804116066455)) (node (lf 1112522164304265398) (lf 9076843009546522525732) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84122774184073) (lf 123157382692916) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107757) (lf 1130494775867523092) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 1071934784022118414) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 140753863868464) (lf 3326223) (lf 3326223))) (node (node (lf 7046750245) (lf 8264925054926368129048) (lf 7046750245) (lf 7046750245)) (node (lf 1630279) (lf 1130512370469748792) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 8560117995003019984918) (lf 16040911015) (lf 16040911015)) (node (lf 3244369) (lf 9076897092324469669996) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 1008889885857792024) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 1130537660177088582) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 1153056754604359702) (lf 16040943819) (lf 16040943819))) (node (node (lf 900803497552822404) (lf 783715955963707422) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16308953267) (lf 95663149400110) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929432590) (lf 7674584199774221926408) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192074449) (lf 7305658340891777351716) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84022336846697872777953286) (lf 131951596797976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3825655833) (lf 1080981565829988430) (lf 3825655833) (lf 3825655833)) (node (lf 794697) (lf 828739301008605196) (lf 794697) (lf 794697)) (node (lf 141304224719085) (lf 7305793449980110340134) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 86441664369572614550798358) (lf 112163608428616) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516143) (lf 16844718112) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 81367081943060) (lf 1925351) (lf 1925351)) (node (lf 3440941) (lf 9076861034940148318264) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 90671650296583557193433100) (lf 8264952079822667284510) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 110514274869385) (lf 1130537662727225452) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823949) (lf 1071947978161569824) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11610988683) (lf 1135002774548742190) (lf 11610988683) (lf 11610988683)) (node (lf 101716973625493) (lf 8265042163909842763828) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353737) (lf 882780298319101960) (lf 132506252353737) (lf 132506252353737)) (node (lf 16309182643) (lf 1107975676205858852) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985488007) (lf 98967589650476) (lf 100615985488007) (lf 100615985488007)) (node (lf 105565532897460) (lf 1130533257969762312) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056403) (lf 936826793187606542) (lf 2056403) (lf 2056403)) (node (lf 141304157569248) (lf 1062950674377408560) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 352291) (lf 16107044942) (lf 352291) (lf 352291)) (node (lf 11806208974138999439392) (lf 1130531060825522212) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 7852564549) (lf 9076861015148939018260) (lf 7852564549) (lf 7852564549)) (node (lf 3522875) (lf 9003074065242245660740) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 10940039198) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060967) (lf 7379481350381815316524) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772262603) (lf 639585917098639368) (lf 15772262603) (lf 15772262603)) (node (lf 7584210991) (lf 140749836845088) (lf 7584210991) (lf 7584210991))) (node (node (lf 95667109314694) (lf 109964249694280) (lf 95667109314694) (lf 95667109314694)) (node (lf 93694038668630720082395158) (lf 7896107289032050409536) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 9076626821371245559816) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896983) (lf 8781541981979301953572) (lf 7986896983) (lf 7986896983))) (node (node (lf 1677910025) (lf 11677581358) (lf 1677910025) (lf 1677910025)) (node (lf 1564851) (lf 140754333827084) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 1153011674090078222) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 1071971067906097200) (lf 3178761) (lf 3178761))) (node (node (lf 88859811120685952352403462) (lf 8264852997332330070040) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943860034904130) (lf 140754334040102) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274535) (lf 9002749780780306956310) (lf 7047274535) (lf 7047274535)) (node (lf 3227975) (lf 9003056057440805912656) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355786375) (lf 1335380) (lf 13355786375) (lf 13355786375)) (node (lf 3288719405) (lf 1008900880974118956) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323589) (lf 1153003977105915912) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913489) (lf 1107999865461932064) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10182981059645284720644) (lf 1008923977362178134) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 7010591510958326464662) (lf 963880277192114248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 8781695088973470040072) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986815033) (lf 9076897052742051069988) (lf 7986815033) (lf 7986815033))) (node (node (lf 828746454143238280) (lf 109963377180726) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980123837) (lf 1130531059751780372) (lf 16980123837) (lf 16980123837)) (node (lf 141302345474257) (lf 9002839848374808018958) (lf 141302345474257) (lf 141302345474257)) (node (lf 3211543) (lf 9002893914660080746552) (lf 3211543) (lf 3211543))) (node (node (lf 3825524745) (lf 810731501447970840) (lf 3825524745) (lf 3825524745)) (node (lf 98531217821732469624815622) (lf 1130534360702631992) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1153029266813255702) (lf 1908841) (lf 1908841)) (lf 3277145)))) (node (node (node (node (lf 1138823) (lf 3309935) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 1080947480969510936) (lf 15772000427) (lf 15772000427)) (node (lf 5436416069) (lf 1130533262801600592) (lf 5436416069) (lf 5436416069)) (node (lf 68726792478797) (lf 882795691481792544) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2885804043) (lf 900827138461597726) (lf 2885804043) (lf 2885804043)) (node (lf 93089501971846011145191444) (lf 8265105211006091182126) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843434573) (lf 9002749773083725561864) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419347153) (lf 8781397866791225835556) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 87421443301523) (lf 98966650126366) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 1135030259721961556) (lf 3825639449) (lf 3825639449)) (node (lf 778333) (lf 9076861010750892507148) (lf 778333) (lf 778333)) (node (lf 9445872513900345000124) (lf 8560226090190170095654) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 104464276177038) (lf 123158724870216) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953575583) (lf 138004279394336) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 7305649324896429572116) (lf 1990891) (lf 1990891)) (node (lf 3522863) (lf 7674737355146901635140) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 90673421238059478307602444) (lf 9297978755151535980574) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035269) (lf 1130537662861443182) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057627309) (lf 101158828245024) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13758734477) (lf 963870386754863158) (lf 13758734477) (lf 13758734477)) (node (lf 134702322458773) (lf 9298167918430513791028) (lf 134702322458773) (lf 134702322458773)) (node (lf 1080987069898653896) (lf 1062924286098276360) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8389566549) (lf 7674674287159932289060) (lf 8389566549) (lf 8389566549))) (node (node (lf 6715326495144419672198) (lf 112161729380396) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565532881048) (lf 140754333794312) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510321749) (lf 140747018076174) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 140749836845104) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 16107044948) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 1130538757407031332) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 891795194289324054) (lf 16443580645) (lf 16443580645)) (node (lf 3473729) (lf 8707800060372300988486) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1543577607) (lf 11678277678) (lf 1543577607) (lf 1543577607)) (node (lf 91276186993368266130636814) (lf 8264952087519248678956) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162629) (lf 666607514862911496) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192090799) (lf 1071964470836232224) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1543675923) (lf 1135017068199903304) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 963875879145603136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7986667543) (lf 8560172030501967134728) (lf 7986667543) (lf 7986667543)) (node (lf 7986667575) (lf 8707800041680603316260) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214797333) (lf 131953073193006) (lf 2214797333) (lf 2214797333)) (node (lf 2056371) (lf 1130511268139532302) (lf 2056371) (lf 2056371)) (node (lf 778327) (lf 8560036925811680657422) (lf 778327) (lf 778327)) (node (lf 3195149) (lf 1108013059601662000) (lf 3195149) (lf 3195149))) (node (node (lf 819750800901554310) (lf 7527046284777389129752) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115943859833552900) (lf 138002668585008) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798631) (lf 8560036930209727168534) (lf 7986798631) (lf 7986798631)) (node (lf 3391821) (lf 8781713156148537688168) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208417415) (lf 15033720928) (lf 11208417415) (lf 11208417415)) (node (lf 7583703087) (lf 7379517380278345973806) (lf 7583703087) (lf 7583703087)) (node (lf 130305886822541) (lf 828737101985218568) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722695729) (lf 1071986461069115424) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268876933) (lf 86871619387416) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 8265105225299742343240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 712789) (lf 9076861008551869251592) (lf 712789) (lf 712789)) (node (lf 958521) (lf 882796790993518630) (lf 958521) (lf 958521))) (node (node (lf 101165338640520) (lf 117659958689846) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548461) (lf 140754333892628) (lf 1548461) (lf 1548461)) (node (lf 1153045214564942032) (lf 8560181040999756775438) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473695) (lf 8781541992974418231352) (lf 3473695) (lf 3473695))) (node (node (lf 3288637449) (lf 7896026202248525037592) (lf 3288637449) (lf 3288637449)) (node (lf 1035945575462789314) (lf 1130512371275055172) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 132506789404873) (lf 8560226081394077073430) (lf 132506789404873) (lf 132506789404873)) (lf 3473755)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 9298122867041077215256) (lf 1417261) (lf 1417261)) (node (lf 4899512329) (lf 140754334384208) (lf 4899512329) (lf 4899512329)) (node (lf 68726792233005) (lf 1062939679260966944) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476787339) (lf 864785697394393132) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593222676) (lf 8264961099116549947444) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12396644407632502292552) (lf 7674593206973476683784) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1153054011731804368) (lf 828752495148138532) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 100615985504407) (lf 112160789856286) (lf 100615985504407) (lf 100615985504407)) (node (lf 532537) (lf 1130493675550572552) (lf 532537) (lf 532537)) (node (lf 1827037) (lf 8559964868217642598414) (lf 1827037) (lf 1827037)) (node (lf 210014640652350) (lf 1153049059096592422) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 999903581552427150) (lf 13690896460) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 864796144030826654) (lf 138005219033120) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990819) (lf 9002749779680795328532) (lf 1990819) (lf 1990819)) (node (lf 3473717) (lf 1153030369411907652) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 8265060166213724373022) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747652) (lf 1130538762775740532) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9298240007368016167084) (lf 127550328537120) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 43433863667727) (lf 900827140743299136) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002839869819446395028) (lf 7896107283534492270646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309182611) (lf 140746615554056) (lf 16309182611) (lf 16309182611)) (node (lf 139104664576181) (lf 9002839860469435924516) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026205551489900678) (lf 123156845821996) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516147) (lf 137998104920076) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 7231862345302922264590) (lf 8389369941) (lf 8389369941)) (node (lf 3227907) (lf 140750642249776) (lf 3227907) (lf 3227907))) (node (node (lf 125906229502117) (lf 138552827412566) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 1130511269750145062) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 738672805482364950) (lf 15906676933) (lf 15906676933)) (node (lf 3178821) (lf 9003056051943247773766) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617368583) (lf 13087801408) (lf 2617368583) (lf 2617368583)) (node (lf 131404458746023) (lf 7527172396562072010796) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344237589254090412032012) (lf 6789077433839769534472) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080995317913796782) (lf 1044943972181000224) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161191059) (lf 1080976073842098252) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 918844280784126024) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 7674737322161552801800) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805928259766) (lf 1153035864822644772) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 31338296188937) (lf 112162266251316) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362575917) (lf 1130534357884059662) (lf 4362575917) (lf 4362575917)) (node (lf 778271) (lf 828740400520232974) (lf 778271) (lf 778271)) (node (lf 3162383) (lf 1108015258624950320) (lf 3162383) (lf 3162383))) (node (node (lf 8486322024707295297670) (lf 9297933715856727310360) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 918844288368394372) (lf 138005084799024) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257863) (lf 1107967979624464406) (lf 15638257863) (lf 15638257863)) (node (lf 3457359) (lf 1153052362060709992) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1122313) (lf 16912769148) (lf 1122313) (lf 1122313)) (node (lf 62126769446957) (lf 7527172397661583638574) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854109071898132620) (lf 1071931485487104008) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510992432) (lf 1108016358136594464) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 810731505810817156) (lf 100065759117336) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825655861) (lf 1008918473160163404) (lf 3825655861) (lf 3825655861)) (node (lf 712777) (lf 6051207673089068548108) (lf 712777) (lf 712777)) (node (lf 2056435) (lf 1071947978161651750) (lf 2056435) (lf 2056435))) (node (node (lf 14832279693) (lf 109964048269376) (lf 14832279693) (lf 14832279693)) (node (lf 4362592311) (lf 1130511268676403222) (lf 4362592311) (lf 4362592311)) (node (lf 876647) (lf 9076861011850404134926) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 8781587028970692018232) (lf 3309861) (lf 3309861))) (node (node (lf 7046733833) (lf 864774696573861912) (lf 7046733833) (lf 7046733833)) (node (lf 1035945575395639430) (lf 1130534361507938372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110461640) (lf 9003056025554968707094) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p30323 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x433e29d8704a19b0efc1e943e987820fa2864c8290f9538fe71f90c91c5a078470e50c983f207b47084e3f9c2638fc0f38e288cbf098c32f42a58d1216f4387863f0c7a1cc4397836b0a8643242b9823d0a56034c82c900d20961b14152835aa1970efc2d4841907a54326398836b01a64164806904b04261b1415882408e930e6c3a450c782f60e24083818ea18b05ec1c680bf0321430e1b3861f0e1543062b583ab0ffe20043dc47198a921c621dec6fd0e2e1c6435285bd0b410eee0d880410b8a0ac40e34093877a0d1c1dd40918126003404850bf809a0f7a39ec00b0e7a1cea307c60f08a542f604e846701710ffe03c83fea17715ac3918ffd0ff90ffe1e284e70bd20ffa859c4e721653d5e79686f11ead42e637c86ed1e6942de2dc83dca16b06cc17181dca1670bb484d50b18b6e17f2857c5e90d4a0b9c37150ad851e0d6a855c3c50862177c1fe50a9850e0bc2853c04d01fd429606d813ca14710b484b50a18426090284fc82b0ed120464148810a13b171c02783e08f8f1fec3e3509b8d4a1b8a84cc431212f177c849509581ba0d6a3f7c8150fdd028605080cc87f30f141fc5093878a0fea847c5e50bda09926c0c1b31b0142161e2908e9b0307742f085ed08891dce84287728eef192413447478e8e1dda3efcd810fbd4246304865aa11f17b41fd508d8bd60772845c0db026d42262548572a10f151c1d75085907a1ff2841c21304d142062f4907f878a0ffa83ec3c50bda0ffa83dc1b30bda077a83cc36d077141de2a184a908f51d664108758a0eb0dbc1dc50738f8a1dae40a876a901b208440650718d4a1b0a837c54308f5419e37e8718a09b20ac3e050178bda07727f8c80d10421f0a3a3c7470fbd2bb6418878c8fd71d143f54ac586da061a53ec36b208120ee3e0882b0fd91d362a58ff08e871534562444b895a12a4248844b1332150c53e872b15da252c1c7864f1322266c2ad872310761d3440c86810c361d0a576c94b04e61d0a53eca7d12fe09e44a54a7d94fa2642562c37b030d29f65628385071e29f2562c64d0ab61c8c41d874d103217cc34148d78d720d94384444b895a12a44cc8543095212b422590170e56235c1b49067076a0c943018ff1092206140c382b308e624d45628aed15ca186c2f986b71fb12b168268ac4a0db0db41da48d78a8612a425690170e560db483386031fe241140c38473126a413446b8ab3038241ae2f981bb1d4d413630d85f31ea12b1656286d3209941a68288680a0cf26647f8827d12691a9e37f86a70a6541962f1865aa0c720ec41e8798a0c3084c132505f8bba17ea82ec5850dbd181637986f71c91180e30185850c0941362f9904ca0b7392c37c8e70a0b316442cb865aa0af16142c3865aa0ab156c80750538bc61b7a826c64d209a1a0c828c83b107a206240ec7471039413e7fe882ca09b156c326871ca0970dac1da504786563fea80bc44b095a12a42b685430e62412c4bf8999208e1bf48148ff106f6061c0c290452086119c058853301be009c8178991126a24742ad864d06be0e140d08723120620ec07c874d202e2572825c4ad0952150c4bf8999208e3fc44c8893506be3fda824c2f906aa09b2823cff1203d411605a8186a08706d40db835aa07f40fc1d450418426091a81fcff30e453fde3268ff6a03f407c4cc503d88a214ca81dc281133140e637e83790c761c6a81bc37f0ef140d680d83a8a067406c1d3503186c20d7c535502f81920672816c0e1033540ae3da879b90621e6a814c3c7079214ca813c86310c2009a812c61b0465408e143902184260dc41ad501f84fe24d280ec3150d720e9c383901b905e1ed280cc373200703e40c249d5932202fc48e4781830e060c1b980fe8ef30a141694749823e066a331c5c307c519864148780889712b425485430922112c4c8899906fa0d1c326855b0e4620ec422874d0e921ecc3bc8661072a0e741cc897f123a25bc0bd818f0612041c19c83a904fe2752330c99113320df44a5866112fe0e5c48e80bf2005198613c864d0ab61c8c41d874d0f66206419c86f90d05123e7f9833881a719842c7866281a3034400b80d2889712b4254856d0a861244225848ea02f0c543d983a68f77211c1d3874b8e961eea3cbc74b0f2d201632786d30e3d1ce639c88050b05360640f884293ab0d744ea448f86fa26644bf8991091e24741cd839d12de252c18486d30ca209e42ad872510761d343d983a706be1d0e7f88934891f0df41a381a112063fc40c280f9126a03944c9895d06be09fc18a86bb074e1ed43a1879b03760a7a225c37d06a6150c395839707620e4c1ca89991336264448e896f12961574326817b017e1c8c42188450e8e1d243ef8779091a123c0c9844b07ce0404083810d0a66240c4ca817709e212ec36f89930b0a178c35b86c31b0201a406950158e4609644218793903e1e4a809c64f2023157c391500f8c9a1c8a4eacff1030a275407c8a52a01b0e54398500b81b6009a417c831105d402603480cca00f1ecc802c83d0ee5400e2ae817b0c9a0e443918191200321147ffc8010ef13ff641e883a9ff70da41da4ff986e2090a7fbc3850ab61c8c7fac3ab1fe720ec41e87b29fe302dc1d7c377030d0eb62cb858706f615340c2871b01f21b2219cc3af06720eb27f7c44f08f13fb6183837f0759) (ReplayFast.packedGroup 6 0x19426a80d90bb20fbc3e6882b0ed2082c0448029007e0a746cc420b89aa0f0403283ef0f9a20ac3b4816d1b32035c01c820a81b33b246e384d500ca3b5406a8c8f07823a4406c81b30bc207740b682c505ca366476e80d7228127c62db868d21a11e7e01a829d81ae082e26580e881b33b246e384d500ca3b5406a82fb07823a440d985e103ba0b141728edd09de44fc3e8820b0dd620543c48edb0ee2207c089879f01b2035c14e8d99056627c28d0c565072e06723b0c5dd2135002603083c109aa06341f791430f9e0024060c8210ec203028b9c08d008600fc7628d990996264a76fc3c307c51c4675b871102c6386a76bd10d027a0e6c88e47119d6e1c442d1917308763b142d68edf1dad46660619195a26e1f3a76fc6f11dbe3b74349919ca2e7465475b47119d6e1c446e391732331467e2db919d8bba17f28b9c1b30bc245cc0ee50d586da0602388ceb70e224662685c35504c51c46764806521aa3adc1e081b30bc246340ee81db1d8a0b1426a91891b3200fc04483990bc2386c75283a51d8a342c18c86f70de23b6c76e8edf0b6e1a9438885fd0d263b5c240845d1302411c4af519b8bfa168410d865704d1435675b90d523333a448c7c1e91d49435675b81b30bc207748c78ec90bc206cc0ed824b03ba0b1475b84d500ca0f0437b8edb1dbe16dc2fe86670d261a3476b8ed90ba6181c1f787d30fa21fec40a88170ee2195408a848b031643528cbc03d011946563788edd0dee177489c8edaa32713541f7519187260bbc1a483b4a31f371c8b9c2ed22e545662e99158a31b17848c5c43b07a5462601c84cb01ae0f5408987bf230f20a43b6518585ce04f28b4c3c3009245a28c0c2ad066d45e615682a306b545d63038620a2db17f430185b9088145a623b83e089bb137429940d59daa03548bf85a3036617840ee85fd0c020b148b68edd22ea3adc85a8dc722f23b142d691691dad45e621687c11d9145b62f09180a29b016c8aa47cb8d520d6a174c2e905d60d6a06ac0d51da91f060a785d50f95035606a87c10bc245fa3e0c5b522d91b960d981dc81ab45fc8bc86e51dba460c76285df078a3b5c0d981dd03b645cc16283991d6e42d416c8dc709ae0352372d1831d8a00bc8c28e9100b207bc75b86e50f8220ac3a8914d010546162ef9181836646040ee51838bbe10b41e9c5b90c0103560a78057175a0efc01780830ea21d3c41588290f821db41e983d50226117426580d51a1636640228027013605f41ad518185ca45d475b51799d9245d475b917922ff3a448bec1eb1d4945de15986c88f97016c1e084d507de1f2c3e88829102a1d3c3b89176a2f7026c013517980b60f040d985e1216a07746e382c505ca3b7489f84d90f961f4441488150e9e1dc40a7917781060014089517584023a928b9c6f11db945c61278654a2df0b940ee50a582d242928b6d1690bf945ae352870f0d8545a63498edea2cf093c75246e5877e1b928b2c5b907c5139627285328dcb00bc1ea914b09961b9476d82b31b31458e10d835aa2c300bc8a546e5805e452c76d85b70dc9457e38986c48e231c44361515d8d4a1b728adc5e12169456676c91578d1a3b7a8aac3c10baa134c1f75153a09a1f328a8c52908f1453e2cb8664a29b058470d514b877e16bc26483d4a1ab42e46a144f1878a10bc86a44ef89de149c278514980f642128a3c6a50b8616828a2c4cb07a9450689f91410225198e1e18662a2870f041f78111228344cc3e8513f8baa13641f742f78bd201bc1fe42f585ea0d3c17b513d807a443a89dc05d031a044289cc5b70c0144de4108760a26b0044006813687ef0f141fb5133902a1dc2161c07507f50afe1618349057d44c62b08572a02f01ec80b512f824215942764d91886e16e42fd4a5986c20d741af8a58827f05940ad8d90827704fc00c813aa25b0c44365512ba25644b470e81fb1c9144b60ff82071c2944ae63e8c7703fa31c2894c1b1008e0702365c323063e27b2363c6cb0b121b1a323c01f01621e02321c6470b0e190a893c4a90a861202892c8350f23207c3c84adb8d721aec56d512381c6009a890c6090cb9447e1a3911d8ac6067288dc5450e610b6e17082db06b544662a390fa83bf0e6c1ce81dea22f0e64177510d81b604e27e7c5850b0e19723eec653091a1f5c41887dc8f1b44343c64f819f023f3c37b8f7c9f031be43798f80a22b1a94829511381b603fa888c099019d443e04c80b89e9f1bf439946e58d4a1b22370c6e10b221b927a6cf4d1e9e19a47a5510d906220fa816d02d0a65420e1ca9082a2170ddc121457b8786150c1f245798af6147c2bc47bd908e1ebe1a287bd0f5d4426169910790821e9641387a4a20b0f0c2e183e4a207161432e51018786171c1f250ff8dbe1b7417684eaa1fb0b9c27550fb8ac615ca85cc09901993d5e85c8f56a1f306d410a8026a1ef176c32d50f5849a2522879c395076943c600d85a0a1df17641f6c3c107d93e4e37986f91f2543b62f2865aa1d70f0403383eea1d30a1c1ad50e78366179c2d050e58bce01b40ed496ba1ca25ac35b8962a1cb1ae435d89b8a1c743243f150e18f9620a43a750df8032007c06650dd97be1ba45f050db8dd2307286cc21304c5435e2438990a1ab010c1f150d38b421bfc3558532a1a3176c2fe482587020e9a3a2c7451049)) (q (ReplayFast.packedGroup 6 0x10342018ec6a35f115422c845b1d863b342df83e0a34b1bc48d251ad8cf619e477042f187320bc28d5c06b011946a63468602a34f44046a084891d9d469637c8ee6a31f0fe441e80bca31341648b651598e5a024a76bc0db1dad451e2ed9090a2873b7c2e18d4aa27f15a44cb912d8a8e060a880c487090a352287fc4d31d5d42168428ea703d23a4a842c1f104063a2282dc5e703b5411620b840b1d8540de751867b1d9540be162813aa04b1dac005483d8846102c76543fd8bda0ff2418c5df07f920ae0a29188905340a48ac48278bd643fa410c0652285202e2e9880a8f3f055c3cf481f809e4402152c60905490eb638083ac902b0d9c81246058c0a416a403c3c3231d1f0633687c090030f0c8a347ff878244fa3fdc3a1225906460bd81908ff3152c82241bd835606f21e7c3bf079d0f461df83d087af0efc1eb47f785fa40da0c9c17b0325063e0bd818e839f06b40e743ef87820fba3fac39d205d0fae1e083ea8fe7107484247ab90021eaa3edc8010ffd1ec640087da8ecf1ec43b347538f621d4a3e9c7fb0fa51d963fd87648ebb1fec3ae47d9903e1f623c4c81f0f111e76413879c8f5320c43d4474190621d023ebc8310fad1eb641e87ac8f4320f43d0477d902a1df23f3c8210fcd1dee410877a8eaf20ac3ab473790521cda2c1c8070b0514763fb851c8f5b1fcc28e47ab8ff214723d4c7f50a390d163d583448f171eb41a247418f520d12108c78b0421002e3a0800a8e7f1cfc00547378e6e002a8d1c5d900ce121c1f6411180c2044217bc3c505ed4536209914c85870f1416150ef80ce43ba307c3c70c1d1c6637e8718a18b157486250bf878642fa825c395209542de1e190b68d631bfc358421d836a08720edc1b303b507660d981d888a70f1c22941c9836207220e3c1b1038d070e0d881c2838b06c40e241d78366075a1efc3c307bd0f961e183e48c271c0430947178dfa1c5a1fec3c507f90a460db829089830f2426041c18362070238dc6fd0e350f861e183e087bb0f0c1ee42ed80ee0bb26e3c5e91b8d456e03b915aa0f701ec83d509d8786427281cc5492071464e03080671a71463e23883e0a3030d541a882f0a2ff0984069517d822e009a124c4e7215d0916122834b049145a607281728ee31dc440a8762a28b01bc83f50e58bd2424a842c0392289408e2f290929dbb01bc8424eb78c1218f2752c5bf22d13a461cc902283bb01b40d990e50bce097412f81dc991f0ecc8c040bd991e02f437c86ed1d6e3b748b98ea51d2145ce03687a68f0f1ec43c3429d8a420a720eec1dd22df0b641ad4ea59d4a02f28b6c5e30db93a960f68ea4a177154c85d516b8112423600780ce85db06cc176908c83bf06cc0ef8196a2cf06cc17285eb03b1191e2a586468f4f06cc3d35145877e16a48a251658782464a84dc5eb05ca426a8acc6a70a660384260515780f641f21eac3bf07a9405e1ba835a9db30b9c3704c8f991e3a9276ac5bd22d5323e05e8205191d3b160d98ec49d9306cc17290169d8b0b8c80b4e1b80ea41fa5d6c6a50b8645da3d3c5eb22dd1cee35283fb8bd61b721f1c0d7028a044a05eced50e76177c1e280bd08020f8c1fd8c8e89c705b43d343e39daa1cec1e280bd0802107c76285b907c62eb226ec4e309b9371e1e2807909ce0ff26ccc5df1a870f141fdc06f07f52eb639d80bd0802425c76a473b8e76003400e8ec9017a100476a840522ca3b12405c48b0c0e19b432a4785803a0f8e00683e28edb20ac405473b9d9202f42008ed50eda104c202873b191e3b147488043231606b403385d9011e176c2ee814102d605b476c8edd1b8e366426980d7059a044c3b888150f0a459c0e7475f90521d7a409c82110251f0611585ad08ba45d23b6cec90e761db23d3c03f011d1cee05e8ed508261014647918d1d890a8e11580ac81ab20f43d38344817b035405e806f191e01ec8bf40bd81aa3b2405e806d1d2201a46a18ea5049a17640358dc71c3600260a5800881db035c0a284cb007203b205eced501aa02f4748917d191d02f6647873b003601dc039915700ee371c0398d430e7617847648053003613540a78bad22b202f40018d990f820ccc19a81d905460ab41ca824b06b6097476c848b233204423e0c2c505ca1f0476e515987822eb404187530f621f5489f81111dba3b641728333066a07641b4839504ba0d6c151828b1b321b8c26880bca2af1784764916d1b8e323c6a181410bc2386c8ab82c503b2092c8ac8008a2af371c6a18e1b031a1f0476e82e503b224648a0c39d032d02f601680d7017a020a39dc73b00da1db6748918f1d6d1cee75b8c8f0e7607bc748473b9d92323c03b8dc709aa01cc6a18eb702ca014c3b680051c3606348a185d30e751db67648c8f00e6350c75b816500a6020c3a987b10faa044439dced90bc2455c8b645818b6a18243438640821f0b1408741118ba6122c1f640bd8e9e20a43b687530f621f543a8882b0e760f041f7811107d6160405e800a9db70e5c0cb40d98d4a1b7a06ac0d5191e3b5406c8a03878a177c21a83fa8ed306cc80b4711807e022214ec51f09d1082e1d2827d1406412c4ed40d981aa323c06c8141011200fc6cc81571c35030606087ce81b33b5406a8c8f0e2245cc21d8ec501b205ac044803f1b32132c48440d981aa323c76483c11b8e) (ReplayFast.packedGroup 6 0x475470c8ea3049a175c6e291d7029606347678783237e15e48f08ecd0d1a19e44e845d785ee173c02f843523863a8c1268e19017a475421d806b139e140c0ab8d97007e2c1476b910d01b623b44778a97073a175a4e7cec3017a475420089cf1d9e46fc76684570cf216b425387e5209a0f3c27b84cb14363b5c6cb49cf817a47548fe8ec31b2e132c5054783939e45044f345d7a2f6098a152d05721a1017e02f80bd05ee10041529203087e01bc6cf8e3f0ad2175c7538dc9239209340a580c50ec61d7c3be87e303520a0425245d783da1bb48408eae854b20c48e0805f017a173c17b84011b3e38fc2b48d9b1d4e0934152813b066a0e5c0ce8563161a140c50742a5817a0b141738ee70bae1bac0e78ee51dd21e0c3f384a5235a0a948d94d9b83da1bb43798eaf215e3ab26c4c18b205e073a2e7c2f7017a173c6c484351d1e121c4d584d509a636f474d816b1d161bdc41e8e989b13173c05e82f708023a4c6c4848700c217341f687cf0fce366a6c4c5cf05ee3a3c2178ee31d1a05ac6ce45cf85ee050420090ff02d605b42e7843508761dec05e91a30f9e1f9c3e6904d090e36223bdc0bd1b8a47547518e191b2e3b0c0c684cb007241cc76791bf1d9a115c1e8918f0ef546fe2ed85b50d0e17f23bdc4a707a20a043e1877b0351173e87f816d02d60bdc0a084010b9e43fc0b58d9d24063b1c0f68ea0a1ff02f417b8401106210d421d91c3090e468c8df87cf0fce43fc2b48e1303d2385287fc0bd240226ac25284570cce43fc0f486731d76451c75e50ffa1fe47ec75451c7831a03128dfcea103d23aca6a5cd4b1a99362605e9209094a199c4d584d521ae36242ee91bf0bf93bb606b913a8ec338943b08e22960b02f47618d0908b2443476b90a505be0b9c0ce8ed30a3e14a423d86d11609373e6e78dd09b3f01bc6cf4ee3a40e3a4a6d0d18f0941367605e82f7079610fc0378d9f1b3a3a4c8e386f91d1605b48394d9f89123b8c83f86ed0bd23bb26cec2f7079610fc03784011b3a4724839816d23d936766ce86f30dda38948f98e229b3b1bcc37686f900be02f42b485f3094a1f943f1904d0ebe1fcc6ce816d234a3afc8e291e5018a095475e4d9d80be36246cf8da1031a479406282551b393bb62f28eec904313540a58a0c8b9f02f48d187cf0fce0f9c2e784871042366e05e920923c520866e491c91b36135406b8820a41313f44d552078df23a2a902ce1d0df23852901c2f7017a10bc7658e191b8a1be437686f3031a3ad47698ed1175a47947679072a40343bc871849ea3ff132c1e851fd9dae283a8fdc5dd158f16d42fe4a439486041c56351f9a0b21b9a8fbc7e7094d475e05e8e191b8a06348eb4dcf9b9a47946e751f5872a0eda8f9c5e922b947c628884fd121547be6de86ed0de63a6c8578e98a3db42048d24d4ba3ca352a8f5c54308f147a6244907f0bca3a5a771c48920fe179477151e7a1c61282865c03521954796352916ca3c717cc25251df89ae3aba8edc0430fd316e41f044a38cf2128a2e7c5cf0bb23b2a3b3c5dd0c010bde17b80908947031425187670fd1475e8ea814b141e47844e4513f832e0e6c1ce81d699ff0db40c242f7a3a633fc6a0913f1a36135417b8994a37f16e42db8dc31b9e46be01c914a99ff474c17b913f19fd435e2698dd099ff02f467f90d71b89454e8ed8e18a28725bc0868994a10b0a24071504594ee043454242f7817a0bdc82250739242065c0cc834719fb147c0c24a799522043453c4ae980da023241ec5dd22b90bde8e982f7007a02f48e8883c9063421475c8e8b03da3a7a3cfc54b03050bde8a1913f017a41143cf8cfd1a7e346c17b8d4100ca13544188d45017a41148ef4831806a1734865915307dd0bde037883105ee35123cfc0bd0f3e473c8a19045227e2ba467fd1e31c3206348eb91e112392ba605e8cff1b6237146e18569090e11645748add0a8611ec81bc5290ae51e7e8e980bd2286411489f91bf0f3e00fc8f18ec31d9634248ea91af006a432c3e187e7206e129a3cfc0bd227e450c82291d3237e478c7618ecb1a1238646cb8035219641cc3cf51e3890e135457351dd89aa135c76951bf99fe36c46e48dc51b8615a42438459006a432c24f918f8fce1f0a822d04500de20c48df5143a3ba463c8a18d4523bf44fc68d91cf1a8213544ca514380861bcc8a142f785ee1bb46a651dda3ba473c8c780bd23be15e48d48ecf132147768e991dd02da44b48ef51e18ac606628efc0bd231e475a8eed1d3231e02f44c8848723b1476e26a8db0a3b33b2c37c8eb4a3af265c86b91d58ad23862767c489090e3b3a8e9c06f07f146968d28ec10dda3ae28c7c043231e47462dc8edea39f01bc418518f817a463c037883ca39b114405251cb975614ca824c399209147266e4818d1c39471e6de818d1c2147166e0818d1c2946c622c90cca35743342be83eca27f471403591b1106246ac01f803d227e02f28e2c06b236220c48d58043208a02f28e1ce8f1d6a07a475151c19d963a3c0f68ea2a363470405e91ab008600f48d8803f227f264489f8d25090e38628d8c06b2361470603583f8a3630fe48d88ecb08323b0a8dfc423082e3b1a8dcc667237146f68da90eea37717341f651b98fce12928dbc5cd0cf60fb48dad0e3094946ce33d86731dc5432e22c90caa363))) (q (q (ReplayFast.packedGroup 6 0x9c447c40a99ebe02ec0538e05015236bc01f816d1cf63e3c1d2818d09f6246c074836b076a0d4412340e99ebe381473d818d074a246c39f8eeb017630c4074822904460b1c82381c0858f0df41ca8393122a246412882c70f7a1c7a27dc197033247841cb856512fe262427d89868e7f02ec05381b9044a0914074c9331db6244a054c1411ebe0254702805d014e035c018916901d23bac12281ab044a215405487590e7d03a670280d700820eec0468fe700de13347e184ef01d20f0426a88732049208602184390119202e2e381c48fff01ac0b580888f0f01040e0478380de1df621a808c8ef701bc5014771a0fa3c823b1c10107ce121c26a84ef13551d8684c8fc28e77010c21d808c8c1b03e41b985d78a9606122e7c1e703e212067758f8f07761bcc7f3447d88fa148c24044bf807247fa17bc6370d35097e130905a841712fc35680e2818b01948b2405f818a017c17b8401017a175c6a085cf0c1a346c03284d5041645cc6a687ff0fa244cc12f9101141a052c692425f80da179c37282c507c61c4468c420b818a175c6a0860d1a36135405e805f0b9e34f40a8820b22022832105cd3d00da179c0ed8d3b04be080c6a2873b143a082c692473b8d1a353a306c0c505ee02f402f85d71a820bb46a68d25080218346a2915b0de234f2306c2ed1a9a134c2b485d500da18342f386e51a760b8c1018d3c8c1b3524880866f236a0fa22e7c0c50b9e346c69282f70bae350402f806d080202f42b484d5135626ec88085790bce076c3728d3b04be0b143068d450d1a26f413e8281127a261c1b586f586520ed2306c4d500ca173410183ef1a7a1f440b6913307c634622e7c0c500be05ac1768d3d0de2353210ec23d0c1a0872251c03508b2077e25087e50fc6413486491aa83bb01840888251233106a633d866f1d5505262f581da822b086c2d040c580be01b417b8401017a077c1f3848700c204548b980c5171638942ea83ed0f9e1f4440991330b9e17848ad81db0dca454c6d886eb04960b141f18e231c4e36342db816d191e17f40ee8e130d2638844058e1e818b017c08a917303be018405e848700da0bdc20081490bc2456c0ed824b035203143e783eb09aa435a062c06d0bc2076c125915b226e1f9c062856911de12920a4c0bd00be04548b981df00c2121c17b84010ad21d8477384d3135504560ef80bd090e0f9c02f806d0366045470a81490bc2076c37286f70de20e647118e250b6e1a94176919b22a6238a0a4ce151c3a1bbc37a8e250e76388a08ac0bd03be017c03682f7080205242f0843b03b61b9412582c50efa1b3417687630c9246fc03084870ad2045474f8eb31d76471422b84a2822b018437b81631b9e063426a87830ee204523b1c24b017a121c2b4877b0ec616d43e791b90bf91df617b840100be077c0a4843b0bc202f4030877d237e15a43c38ec11d3e3acc75d915508ae19e48fb87ce8f0f1bdc3788eef1de616dc34685fc8efb0bdc02f81df029201b42f086e503b60e6405e8061090e09a41a583b5080215a43be8ec11d3e3af48aa867323691df63788eaf074a260a3bdc4870ad21d8c3e791370fce1e0c2528dcd0cd6372a3b1c06102220fac26a8dcc8293077c02f806d05ee02f42438401234a15a42f582ed03b6092c3b18eb91d4e0e940a447638b9a1be40048dc08ec346dc3b041a980c23abc6df8783232a1ffa0a4cdc9239205243c181a90efa1d8a389c7130d8d087604d821c83bf017c3c385d71d961dec0ef88211d69077e2f08e1900da456c8b981de8ef7017c3c382f70bae3b2c21d840102821dec410c6f70de23b4441e8ed28ef73ad48ad816d0ef51e1e02f85ef0bae476437691731da5077e6e281df031a052c8ee89cc8f0701748e345cf8b9e38723b0c6f90dda3a7c8b98eae8baf017c036907c8b9f481437691731c4915f61cb83b880bf02f417b840100be34e469d857d1a82173c2ec91931a4a15a48de91010bae351421d8d3f237e351c22b85ad094e1f943f1904d21920f3c27b83ee8baf1bb43798d4a8b9f19ec33c86731a8a351c8df8d488afb34ec21a81ed1a89017e02f8061017a121c17b84010b9e3a2470885d71d2610ec74685690ec212943f287e3209a43241f6811107d615f474b84f7237e0f3c22b8e948ec302f433c86731d2a46fc74b45d79c22018424384010b9a19ec1f687cf0fce15a425245cf817a017c03084870b9e0bdc20085d923461f3c3ea91370f0e175c21d8821049a03143c188ed00c2468c3ea87870bb209340e782c5090e1f3c89b8783018a030c00187e70f9a41348a588ef094a15a43b08db091df19e433988ef139e46fc0c68e1e8ec30b343b049cfa37e372a477ce21031a3732476ce17031a370a410d1a30faa1e1c3e787e7226e121c7098ea10ad2480425284570cce3aa447688211b7d23b62ec80610f06092c12a8eab0bb644822ebc2f70802017c05e91a30faa1e1c3e791370bb2018424385cf0bae0934062878303da47223c1cd890189175e7538e1305ee100402f80bd23461f3c3f3848707ce15a421f9201094a115433386750cde3aa47558eb10b7e182431e870f0de63ab202fc2f7080202f402f8e891c223a3c2b4843500de47a4749867b094a1f8c3af8ee30dda1bcc8f78e9b1d3201740c691e5018a094474b405f8b9e0bdc05e805f086a) (ReplayFast.packedGroup 6 0x15dc1dc899109220e541c9844d129625bc4ea8653020e37323a3c747091937e64ca896f0dae26444c789990966193424b8dfb1bf2178c8fc4fd58ac23f0e28189949f6324740d089029f1f158c3a44e978dae0a1474b4f5f87221c84790d00103213bbe2f483f69ddb156c22687de9dd71a9c3644ee38ca61c8a6e6cdcd09193b6e41f882f11ad1f7e39187df09193b5e29f86b70e113b4e3698fea9d9f413c38447458e8a2102761d04f1c093b062b085748f571eac4224ebd8a8a1cac1b7871720ce2c362de8b0d0c813a5e3de87249d1b0e541dc4e1f9c3e1e6273dc54719fd388e36b87209c3f3ff47024e178ab638161c58dcf8da61c826e6c74703251f862f081d88f2f1e5c3f048378bd2350a3d8c7b1106d372e1c990789b8b114c2994dc38b7a1b142cb863c9b830e4c1928ffa9b7b0c645584db1809607026d7c1010d9a0bca6cfc5bb038536762a38ac49b37151c0c34d9780f20fe26c6c39306520eda6c4c39922de09b26bfc1672219353e48388fb017e23da6a6c5bb1a9701040e24d49886a473a0bfc17f0a65351e038900a9a831b243618287202d34fe06e82909a4b011405c4d1b80ea408a67bc68f0bfd097e039825e961b165c364476f8b72013476f4029808e0712005c00b19ee00a47af8b0d0ede3f6c0fb8d191dd521ce02588729a3316ec8684d178d520a42114c5c7009e08a2647c07721690ade02585c5056e071a619c449212530c602483de961b3d7c0148b0d1fb61a347f44b0d8016081467b4b058b2e161c3644a978b8e013c76f476380921d8a507c42b100d273e2dc8437100d23be02782c691db013433148078092201a439c5bb10cb0abc0e3485580f6428a3bec079212d1dc62d990cc8ec3177c42a44bf8b6646c2089c44f0c25035e14382f280533f940058cf70ec21dbc7ed87710052345c023877c80531dbc7ed8029001a002c67b8f5f03d608040fb8f211f1e3bac2f0915b009e012c3728e051f6236bc16280570286035c04187510e9e41348c3811309a212fc7ea90ab09aa3f0a25fc00b19ee00ac25f8fc290ab10c416144bfa1323f5422c84be8ee31dc477585bb0802002c67b8f5f03d63c84428c5e10c011dc6005877119ed1dbe005876f19ed21362f681da8edf08147af402b8ba6016c01584850ede0fb23b0c00b19ee1d843beceeb0ee307dc7af411180aa04423b0c00b19ee1dc47c787611e4207ac7af4771801633dc1008f5e8ec33f940058cf71ebe08143b88fdb1faa16ec2f087610bf91dc60058cf7186608147ed85bb058e456c0e3805300f601cc70282af1f8635fc6d7840f005a050c088c1110edf4384041476388e20f7a3b0c6991fd11cfe2e281c68e6f147c27645cf8b0a424a27dc11b01c5023e035816b011d1396020806d058d12062dd81c48207149c2b9400b8206002a087c4cb07a9040e0358f5f1866040c77580410ffe3e3c10181e9021d040e0fc81e103ea3f6c790915b1f1d02a626f84e48017002c68b803d02063f0c03780a90efa3f6a054c1031f8601bc05484d10b9e1dc2054cf5f0e6e040c7e1806f1c0a02a46bf805d0016345c01e8481080210bc7d883bf0b5202243b482c5105613ec6d7473d892a241a240c1031dba3f0a081ce05015235fc0058d17007a040c2408ae91e41120626a805d007a3d7c2ec81ed1fb612043e8913303d23e3c048814102da39ec7768dae890313541f780c1080a3f547d885b9100d040e7af81031fb6120439bc1ed1e4112062008e0509aa35fc02e81031fb617341f787cd209a01b42408fd508723ec43f98daf09f60222240ce050ec635fa081ce051afe10f43b18fd48153002c68b803d1c0a3d7c034808d011210040818f2100c612047e184d50bb20fbc3e6904d03d23e3c0b68daf03c202a47758fdb077610ec7f391af1f6112067af843503da3f6a081c0690016345c01e8089011a02647af81b304be3f940818fc3078a10bc21a84330bda1da40138fb11fb61a6c0ed8399051a19c4179816d1b5e132c4db410380d2097c7f2800b1a2e00f4046840101323814619806509aa174c1f787cd209a02a47ed843b058e17847d88eeb03b616cc01d90cd04b6115488580b88183135420583ee8017002c6bf80c100d2029c7af808d008601047d88eeb048a089449a8417083a10147ea87611fb503060058d7f00d2029c7af80c11f8610bc21a84331f623f6c7ea847d0cf611644d2869b03da097c79040c19c0a0f9c26a84ef018202a47ed40c1814e10ec21e8fb11faa11f422c89a081533d7c10181f90901002e702809501521004005818b0206030401f87370111030602e8f5f00de01b47e18f2109aa176412680c107dd1cde05d8f5f010a05b473d913f032e3e3c1d28f21073a0e5c87a41038176029c0cb83470301002e0548e050206021c04284fb1b5e035c018800a89f73d7c619816d1f1e07d410181e91dd6043e7ed82c71e41002e0428141012a0174053810f1cf606344268851001644b48998927124613d489d42c78bc216ec114c6e503b6071c74881c4821f050402e8f5f02da39ec7c7818d109a214410181e90e7a3f6c790876f0bc2043c372410381520254702805d02063f0c27784d51216052c73d42238b8e071a081c0a7085e10d42198fb11fb63f5423e83bf006a11648658865123e24143df81030e6d02a6054809081d3)) (q (ReplayFast.packedGroup 6 0x36f4558872b06fa0e54561855f20d229da186c36d157a299c37a830d01260ee417d832b06fa0e545458ac1150e2abc2af90689517471c54e430d8dea2a2c186896e95171bd457d83950762478c1be896f0dea1b4c6e7883f105e3cd454583671dae2a0a8f1cac1150e1b4c1868f3584de073479a8ef51c3f17ac0ec4afb8dea0ed482382fb153a0d8c8e38afb15821ae42af82850376387c14c51c792de2be41b18389050a471c0dd8298a38f471c3cc4ec38a76235a57cc6b91d852af65338abd15f214145794abd8e52024c195836f1d1a1bd42a68743030a1c5c8f180a7225203940b686150c5a1b243528abd155e2a1c5608cfb84de1e3a55eccfb0a0a2af267dc6d31de633ec0fb8f68953b2abc5598a9d0aaa0d9c29d8e05205e3b3a8f6c0f1097a038a532ca6520e508de0dd823694cb29d48e78a64a3d30dbc3958d8c94cb25bc4308a6514e9478e1b7906694cb24d413e836d0a8e36740c280a714ca039407c878f12b947761b791d78e560ee28eac5470ae946f62af83910dae46f28e7c36d0de9472603981d6a0230e448084a6794ce141453151c79ffa373a809c38d20250a7e1b181bb06320a7a3cbc0f90301123605f82590f2e123282dc395208d3f9e05f8d6694eb24744308a751206068c7f38a6520b546de395906694cb151c1b689350c362994395899aa0b7218448e8a751206068c7f38d9d06da151c49a905b2392266c1b391c7236d4726395906708e615e282dc9350cce263c8e4899b0e56416a8e4c3670a821c2c8e3c82d1ffa403c4c851c38a821c2a8bbd177012541ae13e906a8f7b1b4c14287bd0e4147061718077211546f60868725159b40040c94a7590c2247453a836d133224d43968e8d1322252c2ae838d159a266c1b386530e4620fc8dcc82f236f3b5c4c94acd86da1cb4746894b0a8e264405f80d120ce15e43458acc9bab1b4c7074a75932e068c481477781761dda3cac79504b1299630a861b20ce266a3c7c363050a0bfc0dd82970f1e08da3c5c5c10385095e0e6838902f60d143c587a50f26095a527ca75149e29940e686d71bb129d66ea81cd14ea2a146ce81bb0dae44a46e84dd59bb2375413786d715091e567ff8794a36b09f40dd823123670d0c14c51b18e52024a8d6c5c50b821c6a8d5c32b0125373e2a98dcea34b083c1398232a34712448ca50c386f6419a85ac54121850d061af90b50f6a0e9c1a0833f04660a6c3c7c79d0f1d42d6576879b2169466e1a18221053146662268460a32b15842bb50b584660d0c14d50af870a19342ad8fd4a02f0e9c3d98ffd2169400e0e8911690c3218448e46278c62189c2d04dcd870a348e2ab90b495a70e143904acf86222092566c6531b051bd61c986f493f70a141819098917b154c70248619b9a348c801886113f622f4550d0af15a122f65668377117e22f42a39143030a03e4550901715a61af427b8acf024a05dc03486c7063237a40c68d6ea02f0ddc2a3874d159a405c86b84f7159d464e1c890b4a30f0de480b500f8aba0e44807514186220a041d350f58c9e1c8a870c52908fd40ee2df8ede90c30e0c1bb913f0a8e3ec40c290f501ca03e44c9886112de0a1481d4861a00644fc7d890f506ee151c0c280f913261aec3a6886110c64504072838320760a0c7d88123131e14f41ae817700da445c188894b04ea43844cd914ba0661c22870d01721c140ee35d831106ba452c14d899b0f36405c3da903b074d44fe0d28996a00744fc0d29003132d409e14286bd2131400e89f8fb1204e400c14290f4a2f720b47fe91698abe381287ac3770a8e061407c895ca00743d41b885472005459630c83a722a7406c38550f5a04e44fc1c482fb12ba0ddc2a3818506ba264c07286bb21ea0a6a8a5c95d06ee1d342a38185131e264c072853d2131450e2a39141a10e061402280af01e2009a89fcd2312fd44ee1429098a26f072c168509986ca426280bc545202d44862f381d8a1ff151c0c250f58f323ff42af8dce8e8b1b4c39087450df5409e691897f05f63ec41c181a5132e25bc1bb874d0a8e421c05980af13260c9c0c2895d01ca03c40b6835d0d76409c87a8999202e266c3638ffb106620e43ce874b053e0e9c0f081f704ea329c0e8894aa1eb199c870c4f7132a435e2b084b30ae5433e0f28efca02f1c9c80b50b58da21c82857c50515990b3e41688d684af0b3c0c68256a1570904851c5c1038d426614d879d10661c22840c36b1d19348e691907295eb2bec2828af4a0e741cc4c9507d839a0b42839c505132d41a614286d3039a0b443d288411c09409636886d3157d3b0e35d8af49bf301cc0134a77951629d45418a771d863fea691cd230e5a1d341b590251bf2151c0c280f90e561b1c30184b31f02263c4cc8497132137e6691872d0e9a12cc812854706d6061419481690ae615848a18df89a4740942a3836b030a0ee40498395072605a42ba856101a2252c8a189d51a45416e2598578a05f1adc35c8aaca04b373448150178c6a419a805ce050d6e20fc41790ce9ff714fc46b4fe9905e1adc3824fe78a1a2bc27edc2b30d8d3f5683487229b9b068c4cb908706ee151c053874d131e06844bf8fd50722157c6e68fda9fcb2ccc0a38b869fb726644c789910966113432684970aee1cac391899b107e150430c87d708c137362af83910e5a) (ReplayFast.packedGroup 6 0x14842754ee38ab63b8a077c06900e205c2075c12507e613ba002c0ef000a03aa6d7d2151b5e063a923c1b72491483e1c2920e8eef40443bb91c4a453147c870520f905a20e49079228a2fb04748be434380d20232168c0b7248d094e1a1825305a10326064924c955303f4554525d83720ae292dc4ab05ed48d60ce80992469076e179807703b5496636182bc9fe33fc4310525781ea03f40135255a00e0642929c023019949463048242a49f114491a411586aa0d2c08a524d818e009a925c19b205a04f2924c289004d1e56862838d0f294836036920ca48f152c0c4524581ea009a921d145001a010c83f8446a483099491e82689a4b06146928186822b410c08a835a946b0e0c1bf8a34a47f01cc3d3523d80e61b9291dc187030a0114887428b85160d6a91cc3c3078a10fa371c5890b0a1b8a916c371245948de8db90c6a46b066c0ce8071019d48ce02483e4a4631aac2d051458892451421f522f80da075a916c24324570a841ad4113842e044a914c74b0751489e1bb80b7048d48961bb80b72081470e30c91c2a447202c0e280410891488607c83730311487e1b98184a3370dc40df90f58426090a32bc6570cb216823a2c38b0e89128e20184a2a0170d8c8cd4f5f8aa6402a323c00f0c8d2aae2e18aaa94cb0e3c87a44bf86322992108c55f1ebd00ae207802a818301940604033806612fa087c039021d06be0d78210a42b157c90a4e238716388a3b8c03b0ee1070e2e281c2a2c3107c8b051c182d247026bfc06b1afd48761cb911ca03b0d8480e51ff891619b42e982510c0e19527c9c6ed1f250cfe2e0833e85530aa48ff51fd8b8647f2405c04f10150d161b783449543153455051db8876476a1fec07b07f948661c890051ffa486290dc397157948662af9215031e1b3408084eca36714e424d856a845f46cc1174ea5a13a3a941205217830e3a5405c521587221c82711c5571c45484e2a19211895a15c2555c3dd0a962aaa907c55f200a3ff40c782cb0e41450e1bb9142a41b01a4133520b86420ce2904c3470485481e2ac8109031d481613c8824a0eb1ca483a5203870a193c13c8fd49bf3099413480991bf111d61b08ed6867f011c11f81c885af11a423a853285ab0b5c19f82d4a3ff037468b51fd809a0f92627cc4f23fa08140f98d50a3fb35940f58d56989f313462781ed18a147ee62681e1189547e669d8d5103ca313a8fbc00d212547ce237863c93ab27544a550f1803a43c28f7c46f213929e60238a788eaf16d43ab51e3824e05ca8e3c167011129e62e0823f038928ae12a848b14f228aa547c4cf151d47162af8190a373463c86651b7a00e0ea2426c07b109946d62af91692002431a8c9c18d09aa24928c0c6950bf944fe21e8602a1871214003c459000d1d5e34985fc800f100c01a84a109461f940038757015542be2f085fca0cf419c857893304e6262a857c27104f22502833c92d12ae09fc4a441dd89160772822c05b07dd407e30490e6a02f0b9436f4fb1812a02aa7d6c80f0f8e43327d2c5e103b53cd61c183a89dc317b403d822883870ac40e1462f8c4a18bc2d04edd836a06cc1314e958e8601143424dcf89560f6c2244dbd825604c40134d5b843209a2360c6bf0d82168269ec39b0aca04cc0cd4afb8b2216143644acd8736047c0cb4ac38aca04840cc4abd8aca04840cd4ab18bee0fc421f4aab8b8623b476f8aa9816a0622296c52d0a5213b220cc41b083233d2533cfa519ba109c7d6423794ce08dc7d84aa186f61c5a186c391159908de186891d046e44fc5504a9d8a9a430a342c54d0d0929de1af827114ed2a2e6498ee103e63a52230c5c5039109ae2a6846084cf09ac1a882668f2f0dcc3cb4a77841e08ca529c559232508de186823712fd21868c08264846f264c27b8861123a0e0c2af8a5313260d7411b8721107e211c4178ed714ed2a1e092817694ef294c1ae83150e960e9c2a389950ac215d44cd8727203d08de11b86cd0da626544b7812709de05dc76e82f494d3471469e4a6184fe187452cc497215d294e28e895c846f08dc28ec5472031118607c8684846f0c3448e886114b208dc4bf83830abe151489882fb126a26542bc872713320d7c13f9016846f15140bd8491046e1c9c2568991131e0dec3a1855d089a419c05389930c2a14f42ba84610ac21f644ca84b90a3908de4bf82370c2a0e0c2a2837b0e861a1438d8a7701ca1acc529901f14c1294e5298ab10c3a2aa2530c2fb06ba0e9c3d987b51ffa1e6c14f8a6920aa298211bc23712fd1a161bd8184846f1244543901f06ba0e0c17d83a70f6a1edc576881d0d0a29a43a180a7046d1a162f98684950f294c5588aab04fe42ba53ac37b14ea1d0a53bc44b14eb11cc38c4a5994b2299e186897e94cb1ae41b3861b0e0e20cc41a879d0f2246d252cc2fb10c229644cd8861126a24741c18a6504f60e9a532d1b90f69293e2b087998e6215d2186c36d06191bd63d08798868b15148db430d90c2247453a8a65061a151c0c280e501f21bd417d8329068a1cb4746857901ee367425680b9002e075c88785750ac21b840b4896f0da6293c0c69045039a356a1a2c17b14d22bcc5588ac30722157c1b186bb053e1b4c14287990f3a0d147fe87a1041a083c39282d1151219240e5839504c91bd62a3818501f2456404983b50dea)))) (q (q (q (ReplayFast.packedGroup 6 0x2b5e27e850515ad4db60f18e12a6bf25341388936948314ec29c8a40a6af4d7c9ab524986e6410c924835a9c5f09441268e2ea6d714142878992a6af4d5c4a4527f836206dc93f53698a2214144e552a986c24aa49315367922a09d448d527f8b3e163493f4233841e1adc30f8232a06b11d41b09034a6cb20bc85a5363922609c448a53618aaa0e0c92cc56b0ee60642500c51114011c3638681a3034e246a500c50514011c3647b81a512010af615e86a50e1a49629afc27504f624b29aec30911fd4d6e1af836112854d66187896ca6af09bc4994e1f8ab204340c947bb870a1eec691478da34a1e3453246f58342387a14dc6f5053519fe33f88428f17202c3c5912908f94d560dd893ea6a7299482791c2a6a3413c385534f8d8e2ad47b3534da25236c40c04b1786b60b641314ab78b8a1b1255acab5162e2ada55ac6b915694d2e05980f703014afe03492bf01994b0600792c0a69305ac0cd5347801e00340665345838e00642c48290a62701040445231a05248c429952c383763a7a356c6ad0521441e1c586d72586441c83e471f8d0a03c438f8acc859f4c4c16753338a9603dc999534386c20bf47fd901b10494d068bd8ffaa5ff043497f533f824a01a40bb506985fe0e3c83442d186ee0b4299ec1f31e094cee0f38ce6a5e70e649794ab58d6e2ad2680cd012252385299cc2551e094cde1ae829aa03b186c80e533580960902999c0b503054cc61ae835f14ad1c7e74a80c884a73ff438f82529ab71d0c74a9217221e356a989c3650a373ff4989851b1c09434e2f490d2a49f14a49274741841e0d8c3a0532f8a82235a996c637244d4996142830124c9453e2c8914ea55f0e449578d22a657003c00f80fea6531a1474a80fea64f415c75b457d86da15f276ec02100363b72992c37906b54c8e2e186c8a643170431e40cb8042006c065531f803e00640674b178d762c5a357c6af097a0a4255dcff322d12a7e55d8a9f15492aee18a83031575387e1c88e1e85330a1414c531d8732418281fc385207d4c6e219808aa2130e2c96186d7021644223bbd0051ffa1dda073c6bd0a7e039c84c531186ba4c42961c55725854c4e1429312a6330d948e15317872e4c561b583b8a6271b4c12952f7a5ee1eca988c38526014c3e1669214a26f1b4c89b530d86964b5a89bc38b06060a140bd855f242a08443de8841017608343d2913704c54c2e26a818ea613177c2d04a9f86122a7a951c39b25454c1e3528afb0dbd4c163d287f6a607072c05d8262a6030c541d452ff87161b5c8848e22a5fb090c97dc04725f316ec0e352f7a00a471297ac1ff1e594bce8028ffd1b5e0d543bb52f18b6e17f42c886c4a5df178491e52ed86fe0ea23bbc3910eed4bae142883f10821e6c3d2829b028a0b4a974cedb22d1088e0278222a5cf16dc36252e580d2033a971c01100320222970c24704864b7e023873ea5bb0dd486783b6a0eb0e5483a52db870a4152118c35f04614b663358f30a5af09a4132807321714b5600b800d01714b4e2af8391031d4b462f98744a38b0e448e2477188021dc2967c5910bf9387e1d490071c3d43ce1b490f2a39b086405891cca59b029c966500984ca099c10c9008a59b03940c452cb8c9202ec13352c98b7a18fa963c07704cd4b160da81b304c919fe40e867e9a1f3cbc74f822d1a1d3c8680883910abe3c8276ec0cd1db94b0e36b8724a2c71c048b152a18b1e18fa097d2a104cd04a60978129004d0a2e37f828a98e709a413185e70dc931c663e8c7303ce31c2960c00d019d4afe0078088a19f433c55052bda31e1272588c50d16211ad635a87389553152c1b98aa8a5771a9482e86c2a5730d7c1d5524586e6152c30687f90c8e491490f52b7905a1c2a6d7c55f072236ba95ac82d1dad36be8028ffd1b5d1c3615c85c5057908ce1b38233224a1c32959c3671dad4ac642287248a931524319871aa55f21147ff9206a54b4a9438552ad870a0eaa3d0c071026d094e1c38ffd0f42094c06a52ab80d20222954d01b07554a9e22b877084b30e3c3278258a54b145c39152a38aca04cc0cf52a18bd61b7a94fc397208d4a760fe8efca537326c64281fd1941433e1598684a007400c75390cf1969400e94d81f303fe3a223efc55b0fbd048e0919002847f08fc0c44805870e2012150ccbf1e0a0794758423b86e20a8411d529b990e079c64c529987ca207c0248240a52f164c2cc865aa52b1ca431a8a9ca4e3177493886dea52714a405780a4a523080410281eb1e154a3e292921ea3370e448cd4cf5995632fc0f68cf4847708ec1ad528d833601c40ce528b86e203f40598180a5130224941803f03014a1e4168ffd1c454a167148d2904aa3902941c03d01112c969408b2504062cb2940cb2317a2081c5ec527f8d860aea93ec06b026d49ee5e88bbb03de2c8a93cc6c3058149de2ee86dea22301a48885135a26a01ac0445275898214ca939c38f1a4549c62c485fca2d701a48b5526f839a0c2c64d526d80d604f2935c7a505a949a60df85fca337084c1319061017619248cd91c4829301b40a4526780da1b928cdd001202140861ce90208c6318c48cd5265820e0b4a70fc55f218d075e70f907b03ae01dc277526386c21c2238fc51b0e41094e129871e8dcf178c37352618c2a08ca92fc63704891c663198718a49b) (ReplayFast.packedGroup 6 0x4f8c378914d0f9a41340cf8c0117e206f443984cb16e906f601781bd07a24f7422a8b7aa7bf0b2c9ef83e70dfe14ac2978bd31806209c0f58bbea7bf14bc2dd93e305960f9c38086ff0a5606c49ef85dd104e16849f38bcb03d62f7a9f3c4c910e14f7e2dd82cb17c24f7c2fe869918854f7e2f081eb17991ad635a87bea7bb30bc375800aa7af2f3c0f58be296fb194c3278aea85972df42dd83e70e020d6437f852b06a614bc020843d25f228ac915808d00d6180c9b8826d21e21a642ee84f328360b2c5f14b7d8b764f9c5be8b330bfa177467bc6eb16692df62dd93e296f71c0437e86950c792de65bc840f08122fe25bccb2b08062c9a0cfc401152e067c9f493dc94f71a643984a2b8bb633da3adc5310a4a11ec53c8478815b2e5c0a980ad000a1dac3ad41bfa7be2ca42038b26833f4fa4020819f25f2088c0df93d5181106fe0cf822300824be4a0a806d080a2fec5df81ed17a5067e0cf84010121067e1a9941500d201ac036801d27d21c041ac86ff06ae06c40cf8b5917822e040df8c090b7616841318bd50bba093417c8c11059a251a0cfc411033d06fe9f4840127ad067ea0a835300d214ac035819f00da4fa41ac83570a5e098c0df94170bba176c17c84f328360b2c5ee8b53177628ac5bd42cb86a60d5c17c852b033e0b2c5bc81e916f90b2e1658b5103d22d52165d41d177a2f345e484d90596094453d541d945607a45f7541b8a4a21cc90f541786a60d64131852b033e2d745ec8b83282e0cac5cb9419831a4d9aa0bcbc503d22faa0dfc35306b25054034806d04c6007438086ff036216842dd81bf17b2411c9ab54158082100404645ff8d2a17faa02d405082e1014603540597ee102c5fc53e9880250149b993e8a8270d641a681c1038e17041235405a80a4c242148bfb28234c240d885c7273a503e5e2940d83d62f62377c6ef0dd22f9455b8c00a81730e43748c368cd3181c3348620a7d350149f48b26a8131ba45995407964207b45915405883a4c2420f8b2d08024dca984c1b10b764c22a01c6911825500637c93ff8de62fc2619c4910bda01ec619539d8e021bfc1e2939ca7fb1be45f842618bce1c04243866504c22c729fdc6f718494fe633d866f17b94f4e37f86fd27a50fee37f83faa7ef0f1438085310a5614940d886ed179a434c2e293f58de62f2a8f9c7010dfa199c33d8677165647cc59753f38de630029f8c6f3181d4fbe60786e918214fb63798bde956f1bfc37e8ab6a7d71bfc37e86f317be2ade1588ab6a7d3100454b430d8abe0c329f3c699166d4c2638086ff078a4c229f2c7010a6214ac2928c0317ee0f1486953e38dfe1bf43614a898c9a2a229f0c45d219943b638090eca7bf10542108bf6a7bb4f74593841317ed4f76202841f165149de37f9276a7b710742118bf8a7b330743778be8a7af2a5c9eac411083a2fda403c807048d4f4e2e286c28b571c0437f81b10786171c2d043cf8b56132422b83ce97e71be43768bf2a7a31be45f353cf8b52169c60053cd952e12a440f51b988ae16b48dc84a6a57b4a9c22b92bca7730dbc9dc537180da4dc29e5d3cb138a187c4d253cb8c3a186c4d342a7854e34fa000c40308ae16b41f6800121994f2663881ff03e63842958c55f071e43143298fff256143061c1855521814f1e0cd8236a5db0c2497653c58ac60e5c0cd45b1866e0bca0dec02f0b5a0f5201bc0370b6206f29e1c2b125bd4f067b381e91e494efe9df93c119c9316e0b2815d18b54f0620f8f9ea77f10142098cdca77b078c78250eb8bb243aa7d6c45d006a3eb43e04c5f8296317a9ddc20103f63aa29dcc72b0e2d4ede2a38188a5ef4bdc19c53b584fe0e9a9d9c36f0e521c629d8c2fd074d4ebe0dd80bca75b177c1fb53ab862a1eea9d4c35d26014e9e05f8746847f01cc7d241938722064a11dc23b0a4a08fa9cfc1a1273d387e1c48e1e9dc70e3c771528f8b6e42ba6fcd2c51bf108be1b1822e9d2f0e2c74b47bd87161ef20efc40303bd20ae1df882a85570abc94782aaa48f0dcc92b924705813c5e0fc81e11e2d4e96101820103ea32429d1d20f21690a260798288a74332cc0f28efaa71316e49c4539f8706481a1cfc39f06b51dce3b9856aa73b17b42d0539ba5aa061a919c47724654e6617684e8a72f07fc0f28f16998333042038cc2a72b3db42048f74847f0dc4157823ea727154c569539181f205e29c7c1e103ee327a9c3c1b1270d4e362a6871aa717400c1558bd916464a060f98bbaa1770e1485d4b25964a4a02287c50f0a22240a592cb25040208145f55291a4ae061277ed2911df94e260248edea70f06d412152ad86c24ab29c2c5c10c890a2625e8288a70714e429b899ea70315343a18099242d4dfe65981ef1df54df62db85bb05754dee1ba86c10e354a46948937b03da080c64d537ba52232840f48cc689f7152c23c4289851213ea9bcc91304f6246a9bbc53b0a72269a9bac5bf07b948ce2df9232a24705b40b59122a6e701bc9b8c04101191dce3b9818ea4ab0e0c92a522b80820d0a155c2ab24554a6e9b8937526e6079c0ff929aa6eb4dc410381f125354dce64481f31d154dc69b8937303c607ec94d53739e16079466353719d723a4c0f78c90a6df170c3615363a6c6246a77ed36f1dea3bf41038c98a6df4dbc65a81f119594dbe0f981ef1e59)) (q (ReplayFast.packedGroup 6 0x2b820efc0ed0eb600d4330800707ce067c1ac834d037a073c053824703be010482b81c483bf1dac221867515c106f6380835906a6196c06985e704c500d6003819f0cce00d40ef8a79168e06f40e78b3883bf199c003805301da0f9c0cf826118422f640008b5d04be2f140f58b2d087e48aa000c5ad00c2121c25081df0fca1f8c001876d209a43243af8001018615fc137862084c3001c01a8667033e073c0de861716a608141018b1d16aa45cc1dd8b630dd22d820e7c0ed07ce097c0e7804705462eec102826116410a8e02380ed07ce07cc0f68b2304c301a49e741cf967e07b459e41bd890e479c6004035800e014c0de80350cce128c0cf86ff17b62f645a985ad162a097c3df8bbb219207cc0f890eb16462f4426883bb22da437201ac1bd00a6199c2518035014e001c076819f0d42073c10290cb040607b43e187590fce128425385671e9e0a8c12f85e704c22d549338041064a504a151c2a3178d073e37f8c2116ba16b458a825f0f7e2f1486490eb09a21b448b68c26837b001c34480ed0eb6170400381bd179e073c0f9940c839f2f3c5f181ed165a067c0f681e917d60eec4328c2511e22dbc0e78c268947018424384a28c2f2d745a981ed16a106f637f825f203e236c2438b64800f014c076875b0e021bf40d881bd0c2e199c3e98c2d14f217043228b49043e2f7422c8007090e2d7c4098b31102e308c10181ed17de2f241dd91732815205e3498c3a90270f9c37f852b0a5e081410081eb18462fbc5e4915b0bc248fc2798b850c4e30e426c88dc8fa706f4029819f0b5a115c3e98b3100b600bc86687bf0f9243243a9881317ba08040f5808317de2f24439915b16e6050c5c248139662308c2e6820703e641145f78bc90da24f8c61c47d380a6115c30a8617037a03b43ad869b0082199c0cf87010dfe06c42dd92f916ae121c5af865580d2149432a4617837a0f9c07680530eb61c0437f852b0a5e06c43308c2d08ae185c61185bb17ba19e446f85a10bba30e436884e9160d185e02981bd01da1d6c3308c2d08ae0f9c0cf85ef0cea2bf4570848708862d7c02086170b0a07140348359069a14ac1a98bdd048e080c85c8bef26924c4a30bc5ef01da0f9c0cf875b15c2110c295852f17ba080c0f68bef1792323c8b984f3170a30e426c8b06837b03b43ad805307ce185c24281bd033e204c3308c210cde10fc57546618e021bf499041bd81da1d6c02983e70c2e12140cf87010dfe1bf40d886670cc229e42e08645043e239c3e98627119a236c2218459167e080c5a08865077606f45a584cf11c11f4e029848514f203b43ad87010dfa1704322821f11ce164c3e98459167e080c10281ed16822c6c59e83bb0bd62d2c3748b4c8fa7014c2428a7901da1d6c38086fd0b82191410f88e70b52067c56e8817219a41343e948e7800e2d1a40bc5c114f200e401a8b3b16e22cfc432820316811f4e242819f0fca1282330c0ed0eb6014c34d8617890a1c0437f81b10b7619842d088db08ae11643e9861708ae1bfc37e88170d8630ba40bc6fd11ce1adc47047d38e021bf431e88e50ce62f6a330c5bb090a1c0437e85e10cc218f4409835906a609943e9481388ae19ac57e47d3978e2f6c339824f152519862f085bb033e1c041ac86ff06a606c433385f716ae115c22c8617178e2f6c132824f1501185e53c866080a703b43ad87010dfa2dd45fd85bb00a62ff431e86931809014e5ba8bfb01da2fe438080530cce19ac87b8bfe80a703b45fc8be517fe12145f28bff0ba603b44098b7517f616ec5fc875b033e1c0437f81b116ae185c22d881716861f4c04c90ef07da2efc029805b00ca178491e8b2716fe4c4c08f80cc97cb204c5ba8bfb0b7606c437f87010bb6168400a81c704be2efc878852517a607ac5938655a0324c4a30bcb7517f616ec076875b033e1c0437f81b116ae2f4c30b85cb0bb617845ff8bbf0c0e45c230bc7010dfe1bf42d090f111ce239430b8c050d1a2ffc2e986550496093c7d28bbe96af2bf456e88db0bee1682409cb7517f603b45fc819f16ae121c5f287cf10262f4a5f2c0610dfe0fb41f585cb0baa134436e8c0290271c0440991ff17fe176c32d868d18092dd65e98203040a07b45f28b27177e01b43d38b74a79f10fc0464c0180c2121c8dd4b758dde300a5b8c7010dfe1bf40d88a790b822d1c2d085f70c792ab638086fd155a18f258ac03527c12ab63498c1e8cc31a4c5a741bd88ae11645b88a79167503b60de8b1517f60f9c0768445033e1bf49e98c2515f21bdc26486eb155a2fac61382af0cc12c5607683e70dfe14ac29786f30dda4f4c5998c3f03e6209c5e5476b965e08145ed40eda7a606f45ba8bfb184a03b437b8bea81db13242d783e7033e14ac37e852f27be2dbc08787c50ed630042758b8309aa03b435c8b14980301043ff4b758082067c2e693cf0de630045ba80c5170e1ffca004b75833e1f34826810f16ea4f7c9fe53e989a62f329f3d3c71741073e0e78bfaa7c71bfc80bc5eb202d19865fd8b6f039f46bc3df866121924f8c2e585eb0bc62f14611806721d643bc26881cf0dc14f8e37f86dd0dbe134417290eb1789073e1628653039d4f7e02082af02da4f7697180fe96f71bf4397486580962192478cc290dd23102165c8f10c9a238a0ded3df0dd60b2c9ef86cd0b76) (ReplayFast.packedGroup 6 0x6b4984800700fe30cc02941ad800e0004984940f03e64fda076c1eb1789000600080ed1812128400340ed800e00045fb802f00a612443ad819f036216ec0ef8c0b0b5a115c86687c3101a03b410f81ad181a098433390d0835b19ac8ba40ed80022fdc02981df1816115c003802f033e16b486687bf0b760efc38086ff0362367c24080150b4217840d68bc1181e07bc1588be6800f014c248875b0002067c38086ff0362001c2dd930917ee2ca402092f901da077c605845704c230345ab865504a9098638086ff0bb6168446f868d1825077e000930900a612443ad86610d26304a076c001000e4c245ea805309221d6c33386790cc2302a003c001000e2ca40008c0917aa077c076425589122d620efc00118122f540ef820317cd077e00085e681db07b45e0400781da077c1e2805309221d6c37f81b127a61bcc3768c2f187e198400385e90c4d077e07683c500a612443ad870106b21bfc1a981b118422fec53c85c1168e4e742d08bd908b22f142f28c2304ca093c4a640ed878a014c248875b0e021bfc0d880ed03be2fec61184570bca16842e28c25099212442958525172e15cc2b48afe83bf077c5ff81b10dfe1c041e285e50d9e16820efc1b103be4e742e2805308ae1bcc5ef8c3704be06c49ce85c516c2014c248875b0a560d4c2928573173a06742b48a3f040606345f88ec5170d077e1e287010dfe06c40ef85e50b4217149fa81ed27d9077e5e481ed17b903b60768b2300a603b45938457165a19ac324861509221d6c1ac835309461a6c54682a304ca2c9403a87a7156e502459a40ed80a619ac3248615078a12443ad819f069a14940d8804100de077c2d282550d36098422b8fad054609b407685c50de62d2a151c64906b20d4c134884d151a094430b426180de19ac32483c506b20d341a9852504c209b4134884d03da2efa136c0990112009c078818484c318541ac834d048e2d0c22d822b14d9095602984910eb609842e2866b0c9218542488bd30d362f7c22b825484c30104029866b0c921854248875b06a606c49ce81c517a61a6c8308457151a194c57e40ed800206c40768041038a087c29583c503621494380853121a6169402984570cd2203c3e390cb0dda2d320efc0530cd618545fd845717b22fec324805309221d6c34d81df0b8a309412ac4c91601077e0cf805309221d6c570864906a606c49ce9223178a41841278a8c80a7000402981df04c209541518c0884ab16ec9848b29087a28ac12a8c0c84c3077c02982610002067c1368bf718120efc2d685bb078221cc55b8b6b181e46bc3df81ad18261a642fe41ad8b96176c2ee85e1181a30445e086070d4606b439c43c180022f9c000820117a909b60ef930917b201fc59281eb0d6a2f120efc053000209b40ef8bf717fe43b43488c0483bf09b402983c103bd1bbe03591c683bf000437793d10e02077a377c7010dde077e0ef8b310bca196c3488b368ddf2adc00093f0878309b42f780530002067c03f83c1181a1bbc3af8ab7181e1114264940315e51d7e000820717cd1bbe13080010cee2f521e0c3c10d6a19161029280878317bc03f8b2484db014c2f783c104da4fac592426d8002077c5ea4255808219240cf835906a64dc41a18bc116b209b412a894a8783014c1e081df0c8a081459346cf8b8a4fca35ac52b0a5e17b43b4807b1d8a0b94276907e8c8b014c1e082610b4a067c7d68621040a2c6c9e18b330dd22cd40f68ec9164118862f78b248947092c127884d16410f06000820303da08145f38bc10bce2ca2130c00104c2302c5ea83c11812128c594820303da2f9c5e085e7a2e60eec9f7457f8dd2303a251c3c1181212861028bd487832f542e087010dfe06c434a913f165207ac5e085e10b424a5c436887d0c9a3032130c1b12612098461085c1273a2f645e281eb0547077c5964261836209849ce85c1229210cc3b5426184c22eec0f981df164509860f682051642077e219937281db1bbc9f240538002301c9848c1503be00046039309182a0f1438085310a5614940d885c521a62adc9ec40078e021bf49c24001800203b40038c1500a6077e60d8bd7040a080c0f68b2b17d22f0c8b990da80a72f5c102820316560eec5f4400781da00043ad85bb155a16ec000805301da067c38083590dfe0d4c0d88c17000e30642e9860703be16842ee85e1183a2f0c1308b4525f62f5c132824f03d607a45958be90caa0eec4398b5b18362db42458a8e84c306b42d683c1162a1efc86487390d9e43aa0efc015090200040768c17000e306430385d300a616b41e0819f06b20d3437e824703be2fa443993c316da306c26791af11d6212435a41df97ae16ec00a81c7003a0d641a9820103d22cac5e1865504d23e92003c00101da001c3468c1e806b147404440078e0243da000c05301da1d6c0cf87010dfe06c400380350b76176c87885a1002a12040e381cf0cb60d641a685250cce1a34123826108ae2f8c0008b6504be4f5c0ef8b3684c31a3461a41dfa0324a0a0e7c7010dfa1a1c31e403580a600d422b8459039e308453c8b46839f001c029803508ae11640e781df14f21a245a741df80a600d422b8bdb0ed6080c0f68bed178e45cc1dd800b0dd230ba0e7c0ed0eb6198461081cf037900d6076875b07ce067c01a866103be30845ec8679087e))) (q (q (ReplayFast.packedGroup 6 0xb2c26988e28597121c24280351a650a8e2cc8593078a39742b9865b0ac239b43108e6f09a60b2a01ac01d24a500063348579000219a41e083c5078e0f0c1e4872d006a185c2a385330ac2234c31086d11cb239bc27d8e64806b19a400082a30b160f1400a83c30882071c00e801500690a8e39686670782159c1e283c30546185c21f86930d1a39b472b8e771c4200ec8dc461787820f141e383c9117e151c88c83850a66225c2a785612022234c31088450da23ffc9858e6485470f041e283c30c2e39747288e190546122436792391cbe1bb488c8211112d1b3e2d986670d2638ec730822708ae4a9c3038ff08547199c2b388cd257a0a8a30bc3c707860f243678617090a151c29985610c42238c3688e588d9f0f041e383c909f602f436788cd0a8e44642458533112e158410884d311a51b3e2d983c5003a0f0c21f86931c7a39ac7d68d0310da122c6979119217113ee1e383c3090a2334151861508ae13ec46d42a3878a0f1c1e183c90a8e14cc2b0843f0c42238c34986d10015000633487030b160f142ce83c300022e845c98b8b172a0a8c5cd848511c21b0c35ac6b717390a8e34682a28cd30f0443185990b2612a4257866911be236c2a386b50cb619345cd46698e0612a42cc858b095e18f433483c30c3e186445088e506ee151c35a83590002090a35ac4af0b32164c32d83c5003a0f1c1e480230eb614cc7338e810ac6122c0668d368cd339f45cc875a87831ad41e083c51726101c2018669172d0f0636786b50eb60f1420b866907811d6e1e383c90ada15bc29946cf8d6a0f142028e668d6b185c1e283c308163942334c4010b26162c1e286b51cba19a473346b5880a10042c9858b0786396c72986698d3217ea267c4cf078a0f0c3308cd308163352330c417080a337a267c41f099d19561ce819a8c2f195430b83c30ada15bc5c890288cab0f0c72946218b26167436e46178786396a267c3c5078610942098f9687af133c1eb400582aa001216ec2dd22dd179e2c2858f0c81178e03684e28b9736041cc8fa48b4b05ac93644f186da3a32266c5630ae9128e1b3861b0a761c2a250c5ad1629116e22d8db709ae399222dc4d509a636ea1e0c3c11cd2104472e43c18846102c72f42a3972e07e45c7426d8c12440c31e423b80760f520d6c545277102b67708007800e02b400085ab044608ec5f482b118361bcc37581ac84771bc437c81ad983a177460a40ad8002171c4058359069a06b400084370872088c05682b11649077e2258574815b0004111880b043e077c2e38865279a2a5c21c8437103e115423884ab015a1bf4379872f188102b61498b6f184a2cb45a384cd005a02b20efc00103be10dc11d93ff17d508ee00081df086e50049fd41df80020d342e3880b06b206b68f7880680a708ec5dd81f117a100ae21791d2800f14ac00085c7005613c429785ab000e17ac274880b152e014c2f7881f0e020f0c37f90e724b64fe402781ad03be2c4c1368bdd04062fbc1dd8865186e13345b9426d8002171c01584f10b56001c2f58053035a12143768c1083bf03b410181df090a2f9c60884d70ffe2e020efcc0d09a630e20d6c0530002171c01584f1103e16ac00385eb0e020f0c37f90e70a5614bc27493f910162a5c2f7925b161e13dc58440ed97aa134c5f040078002207c2e3802b152e13c402985ef1016001c9fc925b01da2f545dd8bdd03e212145e88b09077621945ef84cd16d103b6000880b152e014c2f7881f000e496c9fc85c7005613c40f6823b17822f241dd8865090a2f2c1368b66800f00042e38053000e06b40ef82b710ca5002003c52b0002171c01584f10a5e16ac2f184e9103e014c003880b0dfe1bf436180ec835b00042e380530dfe1bf426686c3035908ee0f682031779077e5b481ed16cd06b65ef81ed179503b63798c2f17be18dc33d8b1303da4fa45e040538056001c000822310160d4c029843b184208ec015800100a610ec5ec85ab17d607a45e285eb0de2309a015c001005603b40d69411000216ac60485e117aa07ac5e041ad81da00ac2508001044603b40d885c7273a17bc0d640ed8002088c07682b100562ca459993090de62cb2076c02b0002171c0d880ed16524c249ce819fa80e2cb2076c02b00021884a088bd504022f9a015c0010b5603b42f08b250002171c43282230562067c38083c30dfe03b487385ab0bd6178401581df21b900ae0038c2118462dbc5cb8a7902a600ac5a341df840a067e380800107861bfc2e380ed21ce16ac2f0800710162cbc5968b3127f212144d78637103d03b600085ab0b8e0a8c0768b2323e619cc59685db166103b6151819f0cf619cc0ef800101da16aa0cfc2a30cce001c00085ab0446067c5ed866108aa0f040d68bd887832eec33386fd0bb62f742428be32402159c39742a3800e00042d5819f05460f0422d8bdb17b229e42ed8b3f17ba00ac93d887302b62da222dc19f000216ac15183c108b603b62ed80ec88b7001c0f58bc5178e2f2453c8201167a2ef4015887302b62d9a1e0c35906a62c8c5908b2d0bb609945988485049e2a042fb8a928547501c2f78001035a088a136c4cd1611098621d8a9684ab179434d41df97ba07ac5e441ad80fe0d641a98b25040a4e2a029ca970001001e000881f101614c42928615092202dc23f40018002) (ReplayFast.packedGroup 6 0x2f541668bdb17a6121422b8adc8cbf000407685e1021e180c1ac868d06a609a47d2806d0d32452437f8701036616842dc913927c6197c0fb8cf71665197ea02852f0a4a001c298852b239602f4450910115c903b6087870106b20d4c076865f11c2294634c86028cbf177c68d868d0cbd23862ef85310a4a460c3ab913908f223845eb8bdb17a62f7c22b841709922b7a470d1831b320d641a9826511c20f8c528841f082e2caa528c8d1000e2e8c450824f150523865df81eb164d23460f081f7164113660038bbb174e079459143e3800e23845d940ed821e0f8c07684d88efb1df4329864d15311df6548864f161d1d9e5be8a89150103b6297852b09d2001c1ac834d06a6180c34686930d32099412180ed0ece2f0c5e68bc9081612142698ae681db14bc29584e901da2f5c5ee840b090a2b9a3b3c767000e078413780bd176e134c2058a848ecf001c0f08bb3176e134c1278a5089b3001c5d58bc103c22f521f1c52b0a5e2afa166cbd308062f5a087c00717721df46098a93185229b45bb82cd180a16cc202810f0f7e43241f18bcf00ce43ac8aa84d1156e310a1f1ca8d0efa304c5498c2914da2ddc0038bb9059a30142d98405021e1efc86483e3166e132c8ad8aad22e62e2426c8aee87c7001c5dc81e5229a2f3c9f18c42859b00043be8c13152630a454685b90ece310c2ea8a6d16ee001c5dc87010dfe14ac29784e909a62a3c55988d10fa2168489985e1179e07940338b370086023c5c482cd07c52a3e3be8c13000e2ee45478bcf03c22f8a55fd27721fa2ade37f85dd0db92ab6295852f15592ace87583ef179e01948ad8b88955b456c9f184f295272adc54693e3179e07b45f1477d9526310c295835306ae14bc5568c050efa2e2427684d707fa2f3c17c82cd157e107420f8c291a922cda3beca9318861bb43be8c28955b2a4c55685df15652ade3768c4295672acc6214aad9526310c5568ab38dda30a2556c7010dfe16e48789092952714ac1a98dc727ce2a4c61485e921ca1c0437f806f21e22cdc2dc841f18092a4e2f48a931a862cda549c00703fe2ee2546cbf5000e2a345dc4a8f800206cc38086ff082210146148c050bc216e42d04a6d800e2ee45368bf5151b07d45f14a6d97c6001c5dc81f703c22cdc2f18bce947f2be48178ab291e3037c81688eb868e0612473d23326461c6a472c0010b82407a471cee32002431206bc39b023e0c9c06b448b9cda122c72e431386ba0c4a26cc4d918850c4e18983a891c32f740fb8b3091bf158c2a3857691a702ec46948cf8726233a46ec3252151236e2a98a6491b335a499c8f6491ab0e5483048d39c5e4a12467c32501ad21d643a8ea91d760804649487590ea33240fb8f2e90eb4eec0fa8cb6906320c443a81f503f20784785487590ea078c94e48cd82d613ba465c54b08f5122e2458d2e917f07d405e45ad8b5a3eb2450c007175213245da481f86b2207a44bc32922b10026004863c90f302f49c793a0901b413c85a4001901a000443c488183ee07840fc8ca090fb3a2c74f81eb191121d677a81e71e5921c6194904a90db0d3c82348699d623ba40f68e9c90c702ec790485f86ce21269a89010903f001c12144198832299a40bc82f0e09204e0038359069a090a406c50510e1201e1b091c28fcb4e7c8038f348ad712542b547e38c662a723cacef11ece078479243b7864a0eda38cc54d06f62a7438c87948f4f06ec13d8e9e8f2b18d490b458b8b164e546634773841e02fc3ca476b892e46623adc2772005167631a90f48b33406c79a459386f606222c5ccc1082a10847b543c983d639121e3cead1d3207ac64b43c5839a1b4c7818e9b03ee32a21e1c36122950b2e1b290331ff5008e08086cd09dd00764178ffa8003151c000876b095e15cc2b087a68003164c000858b0bf9005600a848b090a355200acf19090e3562004c74d0c7d00063b5801500020f141e1843f001221f4254885f10d222044368361238620b47fe92da8013005443e886d0c9a00542cc83c3078a10fc2c9865b0a8a1bf4248844500020b2c00e83c70792008c2ce85330eb6153c2b085631fbe3f1c06685cd1b06217c1e28fc70d0a2a746bf86151c12480c004459d8eb63a0200ac76b078a0f0c257843e800300548ac801501260b2c1e283c30e5616742a1844b21f610fc46c82370001167639580150b3a1dcc1da83530eb51dce1a6875a8b3b16642c5863d05960f142ce83c3087e235446c88cb0c32233c36186b71f023d7433d8fd8802b0f1400e801507861dac222877301111f4e14292fe8ee705ac3b987a790e213dc43a4773878a0f243b6c56109d51dae16588628ebf3d14751822d1a211b3e1ca90d885971004165801d002a0232334c56323a9185e2a29194899f0e7455e42cb87860f1416583c10802164c2c585fb07860f1416584cf07821a649df43c1882610a420f8f988597133c16583c10d320f141e186170c4310142088cd68597162c2c98401078a188420282ca8c43162c2c9840107860f1466984110bf6335a30bccd309f7107467043c1878a0f0c9df42cb883a17ec67042a38aaa0e243b940358d6e39e2000c5470cd2000415185990b2615cc87d865b0ac2188401a82cb1cfe121447286731c8900d62cc85930cb60f1473183c1091200d469643c1878a23943398e3a8597)) (q (ReplayFast.packedGroup 6 0x181e39d8583836606c4166860717b10b360d981b1059a160c5d74b458026006c0444795836606c43ca4b398b2a16342fe43c7878e2ce478081e519752d0e0d981b116863ab2434c1b3036221a25a1cee503da3a625a0cebb1e5e08946894b3f90fa2cf665681e51de923d60da81b706d60d6a459c8b30d7223d259dc87f0d72216259cc1f703c2329a59bc15702c2058c62c4b3582ae05840a58c52904b3b8c7f9882496670d340c24b31a79231c471681e51c392cbe2cd858d0e9a0ddc31e938685e306cc0db82f0965b0e14189cffb20360c4a319c545242612b431990e0965722641ce88ae964f12a42bc4b238dfa2c9a451c4a92231175e00980210bae02e244dc89b0d72228a590cb2116452ca692a8338964f0dec8214b2587261cee1b6904280c706cc71481b11c2606cc71f80130036079463a87ff011a02243c1873b1b6610040b68e3b1c72018c26a8d8f0b6620aa591c1b30362385471581e11c6d2c860d981b126da38a2472c399042609a41bb835b051a0a3c47280af0166009a58ec6d312f12c6e37886eb1f192c569e58937128218644a1466187821984589c62119a5207e0038359103e09043448808961f0e5c8ee4779821a0c0c36a83890ef1063e8db818e961318ec9134b07873a44720eac1d504cd2c0606d818495ff14e40d2838315c3187c5704afd873a2aca57cc35d27552bce1908f3495df09c44124aeb8b6e41c2573c1ff1de12b961b685471b362b940c2471d81664cd40c04483890612143d4883f0e392b969e28a9124392b861b0915307552afe31d922491cb084c131904111ca090255bc3951011197e0038b8f103e2e2c32f81f9172d2ace2b1911d0002066a556c56123a91f960d087e495334e9c8624087810e02140134a93881a127487191ba815708ac0554a91813201140004a8f833a0d1c0c34a8d8a8a158c1bd81851b363a5488e819b01320002544c2132412418211dc5b3099608ea542c07507f12a0e30485e501d92a061ed80b508f517fe2da85fe8b87012491983e50b861c6a305c60b013a114a000c0011a8d29b6000929094c700049234a0580024dea4cac0012491238600092568253000409448a1800245f238fc0010e3d209e000924481930004064411580020452404c0011bf11ce6000901e8deb00048a146278002189a32bc0010cad1b060008dbc8c5f000431746a380021b022d0c00121f1138e00090e6877b00041de40ed80021682013c001004d014e02183de8077014c076803b09c61bfc295852f104e2fca271d14900a703b401d8052821f20dc27540ed81da043c01d84e28cbf1c0437e85b50c7918fe0218ede8aff0c1c37a44e386a60d341da852b0a4a1bf43988f4f0d3215ca1fec5b5037d0efe2f09266837f1a4c31f40ed8076001c5d78beb03ea2f6201dc03b01da06fc1fe8c09077e2cb4295835309c601a40489349172e08dc202882117f5138e5ae8c09077e2cb429583530a5e138c0b59349170613ac8c98b9689c70efc0488b2c87fb06fc01d8007175e2f648a48582877f2f6400381f7175d06fe27182cd09c603b41fe83bf01da45241fe93e3037e0d4c2bf82370cbe1a8c55e89948d474f8c2bf865f0a5614bc27481611409197e2bf834d0a4a0d4c29593c705c601dc26890a5030915fe9f1865e837f10540df8c110d4615fa1fed3e30a560d4c39c880907fa4f549e3865f8dda2e7a271c65f09c62eea404c16b01211ce603688208cbf079c2f1c007174d03b639c80ed0bc6197a39cc03b01da2f62351c6ff0dfa4dba32fc0070c0f2e9c0f38bba8bc703b401d8bd909c71bb49f18be083574d943da40ed81da06ac0218ae9007603b40d584e30b0707e42c145d1808602322d1c88f04de22321fec52b0a5e45cc27683fc89c7010c00380bd175e108c003852b06a6023c9e38b8a835700ec0d585a303f206ae0038baf040a2c7a076c03b000e138c5d780ed0356168e0fb8b2c83570d641a6800704822ebc0d5858383c22f12045c06f011503b601d84e317f6305420b803b09c603b40878007175e07dc59681e1178a178c5b7806d03662fec1ac83530996298c13e822504de168c5a38a830d12160c13445a38e021bf49648c2509922bca271c4e301d9160e000803d06ae14bc04c91230115138e0fc800709c61bcc5da44e38dfe1bf42de86c2877f001c0fc8b1e859b001c0f681f9174506ae01e8ae881db00ec00380ed175207e45fd40ed807603b4292853108f206ac0038359069a090c01d8baf182a089c22b841714bd06ae292853108f24f6c00381f9017a115c4c740ed800e2ec40fc8c208077000408780070e020d6429886ff069a14ac1a9852501da06cc2f0915b27c6168430187572272168c2dc868d0d32090c23c82cd007606ac9e38b911732001c5c5822714be07dc22b845d165644f45a241ab80e6149429884790356138c5bc914917ed06ae00085250a6211e437f8701036616842d193e30b06305c60d8c1d0d46306400380bd03560efc30385d10e7220243e08b4503ee44f459545838806106c03984e322922ca2271c34d0a4a138c89e81888077001c5eb8ba717ba2f6c5e98bdf17c206ac01d860708ae0efc2e886a30b061f1c95383d708362da42f18b22859b000408780ed0bc21d5c30186990a4a14c437f8701036616842dc84790d1a452432f8bd717ba) (q (ReplayFast.packedGroup 6 0x155c74b424f86e629b2125c27f203908a62d5822884230e24932411586b204520e7c28f0d61062e109932c8197214c065824b0421032e065824f10a60b241bb8013004a062c2be88568317215c0c581cf0a8e0614072868710ba16342cf86c5270e185443f885916760e8c385839910b51a1e0e793870366004c0da8025036e217442581a1109e0e742b1902104ca207c3458576839f2d2442e418b836a4e1c31b858d0366004c012818b16aa0e748218265103e2f3c0e781ed1851062e9c386150c6e062c2c6859f0a8e14740c286c516760394343870b07320e744498891112a0e8e1d1870710661e74594470b80260094821881f18811a1e44c88e916562af427b88f28317062c5a98edd0a8e14741cc81851676039443f868707461c1c8bd885a8d0f230445888b50a8227ea2bece8d072a207c47a42c9965e214a065c0cb10a5092e1bc82c88197032c13a885c81970dac9c3859b0c6a185412581b30e1621fc42d88630afa032c126868710d1218e39688771ebe21ba385cb2507260ee434982cc8b370844597424f90a6218c43d836b270e093c31a8210849b226c6c1824d1e45093e1b59387036a06c412080b7110a215c38583930b361634127863c8e17166c2c6863d0c2a06cc44e88af114a22ac45383650a821c2c41690051ffa22b471a857d111e4c3c96948ad8e5a22f4456489d8366093c1cb80cb113a1a2446988da910b166c2c6836b270e06d40d88241016e18f40d98dc1110a093c1cb927f01960ec444ece35049a34da442c8a70b2a167c5a688850dbe46d4369888f072e2e7c39d487b90c6219e433885c90d71bf4992486784ea215a127d04303662e345d0824f0d122d2a431c8530b3616540d981b5003606c443188d511ea0dac36788130482196c85c86890af9218e42e8853036606d40d8828110f6167443f8361070a218c427839d04ca21ac324855b0e46211c3a588670751218e14081b30362218c446834707320bec18281e903ea4e1c41888bb0d263a72446c8b91e69218e0d981b510c5220e0df889f111a06cc0da8883034222741cc886384ca098c324886284a71b4c12948db9a66093c6934869836621a446d8f0503ce3d6246dc1e103f23c7a433c1f503d2384224dc1b303620aee43e81e103ee326a108c87b0dfa166c2ca859f16460844592839510b6215c32e864f057621dc39586df1da50aee282886e842321ec0d9885d14ee213c5ac887716aa236c42b821105761d34433849b0a724d8496590ba84232c8c46d885710f621745ac8a7716aa0dec108885306be3fdc43542118732216c42788770aaa21ec1be81b30e9a219c9c38e290936185410848db90f6217446d8b5990ba21ec53b884f0d0a0394591837d0abe2d6c425851d16b2216443786bb16ba215c1cc885b0da62ca4831872096bb217443d859b0b2a092c13c864f0cba3d825adc1a1064246d442d839910ae123e13c848f202529de42e8b2310f6166c2ca859f073a0e6c42b885b0cba09e432786df0da63d8a46dc743014e21dc46d86150e6a2a7246dc8db107e2bb42a98a772406214c24d874d10cd2ca617e8285266d0b2631a938684233f54324826701762ca416482108b3b0de42ce48f5872a23d25acc58d0b3e14743644b5787320be25aac84f16a721dc0d2885c96a302fc32884971af519fe33f9010969f4e1c3ab8582969b0cac93f4b4b836a06dc5cd835a91731ecc8028ffd1171166629d81a506c20c542cc88d69693212c0d3887681cf0a140734b478a76498a45cd1c52596404244ec883113a46d444647a384423bca3a0c56109d9168e4178ec28b2715342c942bb90ba214c13f887a837f167c0df83930b2a1b7c3d18741072a0e5c00d802505760cac09b88b90b4606cc0d886d3168e22140838dd103c237625a3c1b304de073444181071bb122e636981b31e06377c0e6888f020e221215dc59f037e0e4c2ca86df0e820d1c0db81b105762d1c2ca858d1eae024c2fe872911712d1e0d881bf068e1d040db82bb0b1a167c36181bf072a46c443d885704e6214a3d1c741037e0e4c3d1889c917316342cf86c2916f06cc0d88eb1277a3cda3d1c393072a229c13783470b2a167c0db81b10dbe22e445b82bb0f460ec4590c6eb1ed122e61c9859f0b2a1b7c0d88eaf1d620ec43788e9e916f0e4c2cf85950dbe0e54453826f072e06cc00d802503622d1c0f381e311720a8479b8f691eb20cac3689139026e22dc21a84ee91730e4c2ca858d036606c41d88831164217f434c872d1e5615a445c4b478b3e0e4c2ca86df03663c1478183b10de23bd23d1c347036e06c415d83b11ecd1d060df839507260e5c3a0888d1122224c44781b3036209bc0e681bb1d111d060df839310b606fc0bd8b4706fa216442986d306060a143a087a320f92d1e0df839510ad2d1632980bf2379226e32488d904a2093c6ae460786c605ec2af820f0f7906fe2c6859f0e761bf41a681bf0d8a181c1dc8b3b0dfa166c0d88bb517be089c61783fd03f23092303c1b1037e16342cf873b0dfa1b1444d8bb517be06cc0f08bca837f1cec1a683b50c0e0cac192873b0b3e165436f858d0bfa06cc0d88b45037e2f3c0f08bb8837f1bf42cd858d036606d40d8868d037e09945a38bb317462edc12786d3114d2d1e0d981e1179a2f1c369822711392d160d98b4509b1) (ReplayFast.packedGroup 6 0x16342cf81b703620dcc07c826b24f10b361eb83bb018a0984065827d118e09bc4548457059a22c40dd858d0b3e0cbc1cc904322be22c45a186bb1185115e1eb80c50d1a0cbc1cc92c487af03142ca81bf06d62d3c22c43bb818a16342cf83d70d8a115c2ca81b503622324458845b0eae0eec75681bb2216227a22dc45707ae23242c6859f0d8a0eec0d981b11d5a3c040f38f5488b303141d8873a87af1a1422b80c50b2a06cc0d8816d2006116459c87570d3221e42b4849b018a16340d9859f03621b141e388b30e5a0f5a22bc0c50b2a16340d9859f0362115c801875708b6126e2c6859f0d92215a22ec1bb045d116e3628b3b078d11660d981b11c2638a40f28c7488af115c1d080c5065e1cc40b5816d074203142ca81b30036167c0db87330a8e060c0c2834705f21b7489884af232d115e0b686848543194c3b9426184f6032a128d1fb03d607dc69c40c584c206fc10f81b30026006c0d880cb116e0a8412880c485bf07a40fa8c8484c30984065827b10b90ab600981b50036008419a833707322652130c5950b1a06cc0da81b1018a116445b8457066e0cd41568be310d20a8416d91790c0210d416f84ee8477098411d88b488b303142ca859f116e115c19b82b30f2a1b745904457818a06cc0d8816d054110662578578861706cc0d88ea31df2078c794423b8616222a062cda5036606c415088b710d23c1475885950b1a006c01286012316100421a8f3f1e9208ec03385d90f7e432406283ef22aa37842688f6902d646121ebc3bb11910e3e1c790148793222c28188c48787217442581a1109d0eee35c88b0867f151c898422184421ef2182ca8b060a3c6c0f28cec860b07fc0f38ca2858f431c8038fec8563299c20c8fd1084233aa130c305063a222212dc6d3000508b63688002838711d44168ffd1b99056629f811882870f346ba41199d9e294a088c37301f2175c3cb40ab862a0f0a04ac1b3036221f424d8b3c80c31da49cc405d8d3e182435040558bbe01e483f404f99fa066a001c0031ce6391410281f9040632047128e4d07763a0c00186f31ce500de158833e8067165c3204003806638cc030803719021dec7328041009e00cc71980031cb2015443983bb1b263a0c8d787bf219243ac3ff845a80ab39340198e3303d23912027c0371902000c72c8401080a36647324037879200ce02780371902000c72c80951b2600e4722805d1a6a015401987c90ea6107c0414033806600dc0558c8080bb00cc02780371902000c72c80951b2600e4039825f0ec239fc732840900b6020c3a8904d235e3a0c02e800b03ee16b47128d05008e0b1a02ec5b7006617848c040339cde00dc08880371902456c6dd80570006396420d804f012a364c01c80830ea241348d78e83251e00cc68293c304763892019c0031cb200cc2508e2500160ac40e186350d8d013e01b8c81012a364c0ac81431c9a456c6dd40378006396404a8d93007217842728e25009e341402e8d35006e391469a8d051cde000c72c8459044a3ec43ac87c3082e00ca01bc43d0bfe002c11680031cb2117401c8fb10eba1dfc89c80371d0501760278d05000639642728e250b6601b42f080951b26097c7228e7f00ba39bc21e85ff001611743e0880f0f8e44e41eb8e8280bb08940018e590ce6430c22b404f800639642728e250b6601b47d285e124ce0e6416280951b2600f402e804f04be096c404878315d202247328401023236ec032826080bb10f48cb404f9a6a01b4737804f00ba115e5018e6480bb36ec02e80031cb2139471285b30bc2499c16280951b260f9c201826188b620aa027c4e51c4a456c02740ab81561a6474340ab8006396494791611d05025604a80ab190201b401f825182da0222055c09510e602ac71241dd88ae4a9c3358da0812b0254088c111190102562728e25009f39340fa8e4480070254640804f1ce6000c8c68e3280073914001804f1ce60784712887303d23932027c04f1c4a07e472240958006025473980ab1c4a21cc088ce4d04023912055c1f71c89025602781ff1c4901864378e248063171c43240039c8a000c73980311c4a013e02786f30df23a0c3838e4c8063000c0fc8e72800739140018e65085a215471981e1152e3892001ce4504c234d46c980031cde273c21b8d05006201848ed909d190207dc7124061939e341404a84370b721154237800b01561d544088a2b23fe39fa001c2611a6a018472285b91b26121c00185db0c020f9c200843b190200b40f5815b1c66020c3a790c907d6116c03b915b0d6239340fa8e24800739141308d351b2639fc128840108760774640800302b60442128c2611a6a121c12885b910a1094669a8e451cfe0944133894e84c30984034807319020f261e48e3284c339142e88e2504c2320435881eb1c651746722887703ee174464048779c8a10ec0fb8c8090df07847224863808601bc217808c90b70274233860e90af0dec9c6470b86521b82383c2b10e7d04f6008800d02791bbe2a58a808c671c9c31943d780720f5a310c4130c410f3e20b83ce8d63001c47742c7800e0b1a345c03f0ddd18ae5918a8c852b0e4c46e4037852a00da0c9c55f032504561a8811489cb001c272460b88da182a089c62b02251a1e0038ba28b57001c58f457d86064baa1d1d28d24950e261cc8b168593)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x84c1ca8777105a470c4d080b710a2367429d89ba8c9726fc04b84bf12ca0d9432589870dd225dc9078ffb13651ba6109839107321ddc3d993008c97192c42989ba897f0ddc2af8105130e08bc4bb820d053f0a044de422f86c238147f992ec841b084c1cc8e9123360a2c40981d3026d08261408986812f157c1c8820d12ca12fc4c3835d07561ecc3da87b7200a3ff4576879b0f124b4c8e287210e46040405d86cd0c9220ac4df854d06f608bc4dd83150da625dc82481d10396082449e8097012a242a117c20d097e261c41589bf0abe0e444b2835d07561ecc7fe87230c9240148e280bb25a6040439087b70f121ed43cd8aed06f6153437e86cd062a22f44bb90490396074410482ad127908260dd82090dd20a7c966822e90570e444b2898706ba0eac3da882f0f6620ac425893c905725944c3839106ba0eac3da882f0f362bb485a89a10d7220aa425c84b265e268225fc20d097e13c439489bd109e1cac3fe89ba909f259449e836d03764d3470947fd872a157c1098b090eee26843fe91b2897f0db41068965137e0d9442789bb10a626f442a84bf127921561ca82132336412c5c7913705ba25da429c72d09e1213e106884f137d21461ca8213244e1ddc30a92b6909f14ec4b2877588b2235c4bb882f239e1dd4485464b8a760e542af821303161ddc4d087fd0ad626aa118c72b210108362af839106e60ce44dd85470a3a242c32589bf0dfa46d44bb8399050e3a448b1835b127a083410c8765130e482c190835f0f661ed497b903f031e3ff457680bb0c92040439086cd2092074c0e881dd018a06dc30a82c1037208c23b2c72b25b9192e28e890b072204144c392ad06c215fc3d9897707320a1c6d782fb206a26ca19cc5051365030e39480c2858f0e5482391f0835f0da439680c3818647d2082d0f301870cac19280c31215025e8c389bd0dfa0a0404b40c3a36a25da04bc48f12a6084c2af838302f6087c97b82c7067225dc3d98e91073240147fe896506b64b4c39192db06ba0a0c082864b01aa025c0618765035d212e7fe900506ee02dc4d590c525b6254c4de8637208120ae3a6893d062a0a7c072879f014e09ec22e477592ca20fc3ba87b5238a4c4428880bb130e26ec1b68393202219241dc872d137a404c25f8953210624f2413c775107e485496986cd0202233a40dc5df085a0fda40cc5f90d41204619290f2901f1bac38447c1872e15943e091a0900340ac59447c38bba1f1c2fe479588e21e523bfc37b0efe2aac3e185928fff04943a187cb816202d401047c78b6e16d442b40ef813205c4077803d00411dfe02688ed2076215a108c2110f4a1dfa3e1d23310ad1f06009819a8f5b12f409580f52109065e1ce80c9032d1e561bd854d0b86164c02691fd07ca16fc42b478394ea15e23bfc84124291dce2b0872d24211d9e808848923891d762a184ad0ae51d662a2872b0ae91d562b0871683bf150c0ef85728ea300ec299474f80f2424a39dd0bf18624eda38fc5e905851c6e1bb9087015e061405982cc8e2f151438b45cf87be0f7400685ce8e2f1c9c2ba408b8086022a37ad131223615e2362c19b0d83151c1bb908700260612341c7a90d051ac624b87de8d4712bc8984683907e348a32bc4a9067d18be190862786c23cd22ebc3212069174635b92a88b5b1eb495a459f8a8642222cdc36921d1165695186dc847308e41554029850e00a4160458d85020ce2146c21306920a341219041008e00822c1c37b0a9a356a2b4c68320a24042272c309061e0c0c4f644a18a8a1c6a094c5630252066a24dc46f26e9116e1af93b488b314ec76d88bc88af0e141b0853b07521bc437b8ecf27250f5e478853287930dec9c0413d997e07bc782408f827a023a1e1c4d709a6378a1dec7671d010eee40c881b1ffa20bc952430b9bc6134c6f5401380262a42043c013010d0bc60098a82859b004c57e42b980262aca156c01311c909860098ae48003004c000424f8026093a11dc01314c507760098a04837f004c91841b780262382094c013025106d600988a08367004c38f41b18026209a064c013019104de00986268223004c32b40ed80261b02065c0130c5d031600986a2812b004c37a406380262002013c0130779009600980ec8043004c013401b8f961c5a009c021003606d400981b3022200941eb80cb058a025404484d9066e018c1e1839b13290256065802507ae04440628867012a0e64962868d0b060ab2065c02507ae044419a4095819600941eb826104fa231a012c1bf036606c44188111018a16542c6801b004a17f430081b70d261a3417892c515120e541ce823b026e220c04a81dd04f610d427783c8837f06cc0d88831018a16542c6859f0bfa1a340db92c507321b7a0dbc1b3036220c406285950b1a17f43498111036a06fc0ee831f06320c8c44381b7111506fe0658867043e06fa0eec095036606c441885950b1a180421a843b080203142fe868d0d321a4c74f8f2f1e563cc4793830b090a07720dbcff9037d04460db82b906e2044215cc2b9077609840d981b1059a20c42cf885925ce0c4459d8f3285730dec0dbc1b1036a06cc1668831018a16542c685fd0d26090c0db83bb04c22164429831f258506de0d882cd036e03e415c43bb90ba06cc0d882cd106203140df836b0b361a4c9c342cd859a) (ReplayFast.packedGroup 6 0xe543c482130d0a1d0c43580f11011219e1c3887b20b621c494a88669107245c22c891890f721ec43fc1a510fb14144c2487b801e182a43bc11b004121be057824090d34da40d187238a0a24221c3c00f070e21a4007872290d324540d188fa8e471d34434936903461c8a434c9050346247a391c339120d0e1e1c383770e321c8c434886d8a0a2542434c38710d21a140788743015e1c64007860b0aaa14144b1936b0e3a0ca4834885c90d30e1c8e788678a0a26e44b1845912e90ce61c680bf06711eb608d80f102e51c8e80c826b01f20cac14487970a42147c0578021024a05bc03784f310da0af238ec021010e2a1a1c3c00f070e1af60d2860b8a0a248a1c3c00f0e9a246c4a4838d130602fc3d64131892a260a007c56506ee003c1ce8213033a066c063871d01d9003e0988565072e066c09591a12436003c1c38722801f0e5c94680cf246a003c07f90d4870f15941cb819b02564a3494585a1246a2b1486a852522f104c6305874d070e069c47d89050a72219c69e88ff06ee15940ce819906a204ac09889090602008474a80b3251624440c088fd0d7a039414282fd2131219e1c0874d120a02ec19c8906870f240443380bb129234f44b683870e9a1eb2433cd3d12da15940ce819906a2261418080ed1d2a4a2c4c680e712b50c0605780a50a460eba073c30101cd1eb64a489810672260a305cac3024234f443b8ac302421eb44378ac31a7a47242b38abd06a2159430588670e65182e30586c710d121be5618d3d2392159c090873510de21de3d6832e90df2af41a88ac30242159443787ad8f5a03e4077879690df1d341bb860b0f4621a64b593c11f29219e3a683770c6a15343a18857075a090c05785c508a63baa305c54d0e862a74550860b0c723baa42ec50512e900ce1548d3f10ae162401948099012216682c8d3e90ab0b74374811104c9214600c800d01fd213e01f93dc909728743268a0c905747c45888a1a8d3b044434e48178e4e1f8a40ac1d316ad18ae1ce862a8b072a8442b86890b051ff6059802081c31aac07084c08fef1b4c56547f5873a084c1bb8789009e065c06481b525260672027c11701e2013a3ded26b108115b62a1856d09521d423d1cdc325c11e361e6845e8f130ddc9a54775a24a20523a3d04f1ff51c8e1cb906c8e3703e40b9471981ee02cc86a46e98dfe42b2325c5470e35188e05d810123c113361bb870a897f0cd49374461986242fc896437586e61c2a1a0c0c92399094e05b925e81570c1c91b40978d7202aa01bc4bf006e261c04b896506ba1ba412989bd068224942b18f8f12ee0e1417e86d30c96210442387a50e961fdc90281010caa254a1a0c037130e025c4b2838304a626f41ae8341108e1d2c8a04341806e261c1c182530c9626f2129c4bf04a6151439384cd097e094c4d59187127a1c9c01b8987012e25941ae85450dfa24940bd855d0d0a1d0c74a837b15422a7438c80e5014e1acc2de84610c2a188c04d8afb0d920c54013801b068209c44a9839912ee1ef436987a2858f158c38b4097897e147412984bf06ea00dc4c380971216068449285630c561c2c1ce89770dc2254c3698717137a09e432780d31ec5094e4df86e9097e14744b28037130e0d841c28315058e24942b18f8f12ee0a14391895304a61ecc13a83a68e471b4c1ce89ab0336385c080930510810b1e16389bf0dd212fc28e89650d7200dc4c38315070a151c3a68377012a421c4d0818513660064006854101ca0b2c7fd9099105a0a147fe89772022192413a895304260e6440442c7937e1ba425f851d12ca00dc4c38315070a0b1c16589b2858f24f401b82c68e17151c6cd8185008a04a21e2c61b0f1904a61cd81290132447201bc4bf1b3a39ec39189bf0e560d140d691dd012600dc1c98395219e25dc4a9874702da1c2c57d81d907891d1e25f8723137e1cac8ee839312ee0984492890b0276041c3708dd48e4712fc73d80e50dd214748e789b312ca25dc35e853f13f51ba6485850d1365192e82a89aa851b04dc14643398ca6125477643139dae413c45e429f889a431405f86530e8d025e04b855b1355025e04b8925067226ec14f8b0f130e18ac1cd839d12ee254c18989bd0c9609e4532835d108e25943a5826b1fda242a189c097124a0ce44dd829f0c560e744a98b0f130e461c189893c8c970e1413c8ff514c90c4e0d789aa853f26fc04b8925067226ec130898706c2151c14f890b062624f41bb9087030a02cc05782cd0572254c1cd8977060e40fc32989aa86270a7c4858097124a0ce44dd8261130e158c4d581af12a62c1c3fa80c706250a7e04b8925067226ec1308987053e26fa189c097124a0ce44dd8547049e25941308987070a26fc18989b2853f3e3c11789768413194c81f41af870a0d7c77182711fe9041630c881681871ecc41683a90dee2d1a04bc09712a6238c4d54097812e06bc061893d0dd2030c49e9075058d030e0618105137a08241ca87fd23ba26ea082c37b0c6a167442b92df2081030e082893d0c96041449e837b01860b1a082c105130e0a7c8c384bf867226ea0d7c097137e12fc49e81af0dd309f44de41af927a06bc163896510a626ec29d8774835f06bc325c9bd04fe04144c341af835e0b1e13d8986835f06bc16389ba897f26fc04b84bf12ca0d9432589bd0412)) (q (ReplayFast.packedGroup 6 0x27bc1ca906d04260dac32f91788e73084c96b905720b21ce4432c865048525964718a10929f09c41c08ae0876f24441db8900921718e484343b7921e24141b091c3105a3ff496d8906836f0da41db4189836e0622407c653221112562828a2688af042c0848918876b12541da428b84320a2a014c029066d08b6370822c81870d841c2845701861ed47fe882f101e4e4a462c35f15e522e61b383128c230d7c1ae892e85170e6487441dd8cb21842062d09501fd012e003828a80531bf41bd8399050e0d6c10c91630a9a074c0e881dd018a012c0db862d0051215618b86ca8d5f084c85086af000e2152328c5051275141e47d850712a11236139820f071a1134328848c916b1a1437e836d0726166c84a93289127144428289d88ad715ac229488993ba42d451248838c3218744ef46118bee1a7a2b5c61106b515462a8856a811f05ac047456b8a7215aa128c25123f121ae4b281d6904b19e4462413f966e04fa38dc32b0e351ffe08d87fe8b370e4c2cd458d863e16321bcc3791111207e0078036811710bc045480980d24a0a241c55b0905063e1c1818e8d7f06948604631902648b22c9c00f126d154e140920a8a1f1d2c31743b5871a22d21d7c27524150b661b0882485230d7c577428d81da06620e4c9af0c9e253a098c1311301012e0db8592808f072402580470b2503be01e8892801f03bc35f800f21010a2e109828c801f03bc00791cf01de202435f800f2436416c1ca821306d60a2c86f9347103e0d6c148828f8b121644109886b24810a2e07786bf1012003c82d839504260dac84186590d120a3c4bb8a7c801f202435f818b01de1afc007856705160b6469e8811072a4d1c9b4919b03a242e40ae42d985b2412a145c0ef10121afc1ca821306d6261c1d790f30c620a2c15581112142090c46a86930d2e01cc3b492831216143a1d7c00f01de1afc40489870e5202ec1da93771172220c1c883af0aa50ed61b583b4930f0e54109836b21061964344828f14fa090c4c382ab21e5261e10989778486011c9a28c72901303bc35f88a70ace202245cc92b122246d44be46bf801e03bc453921b0d7d04f609e8f371e1a07ac668413d827a080445c4965909a459c17184ee92a7427475282428bf71f1c2fd48d9840a07ac78f424d849a236246ec8dd09dd23c647885fc924b3c5c492493d9a7635940f38d50924b3bec0f38f4a842f085c928490ba532110a028c16b02d2014443b428d83a20a341ad486b838e1a2412142d9a1061b3c16c886a855b1b3c0e882ac90d70e54109886b051e1964397428f872a084c1b5916306b6196c3448812851b0a3c0e9828c91eb1aec52548f38c9a279215ec2bd119d23c61f885dd09dd23be28f915091db0d5407185a091d3111c22085b921a10ed61cb921b1a7a0ccc1da48e58b124172470c203040e32ca46ec4bb0dbd073e25d81ce91b70fcc03e48d3a29220dc17a41cf8db2073a45ec4ef0976414a123d2fd048d22a6454937f040222f2356c35b06021ab427648c980864412461cc5b118633420aec21306d642ac53e413f827e31540ae8c76918f3d344628fcb0ce23f4a462c66d0cee3f32461c15b1b55017634f805d0cc9230662381ed188922f60f48c9e917732cc64f81ed19cd22e60f48caa8d5f091c2e08240860314bc357835a842b085418048b78852107466a48b5817e154a459c697156204da458c43f0086111a35fc6bf0c150ebe28883ae915f177c27748ad86ee18e42d080f7031122a66628f0903d63caa44fc9b1092a269a42ec96b1c951ff69ae89008e7b0c849ac45538aaa4962090c12502360482272c629160a215a09ac1350637139418d413589ca154a096c135025a008231ac3f30889154e190831513d50c6e4fa831b153505d656d8aa70d6e2a8a090c6390e8503be077874d2706003c2b3886926d6229c0ba81210c160a742a986350d7f14144d488e312a1154e42e85530a0a22f44d4873d10890a76282899e82432c142a686fd0aca1d240908ac3111e4c1c14e41758a9a1afc07c87fd001a049407583f3010a05d445583270dbd1cf63ed856a8b33256447189b0875f1cf4482429d89de1cdc03a8639075d03be9b580ef114e2b0c305829d0a0a26144dc859912c50a7607788a71586182c007829d07e61ff4290851f24321ecc44f429d81de229c561800f11521b34075829d0ff922a63059215108e1d2c44fc8a10a0a115c4c247fd86ee03e414487fc8e6f148439b40ef8ace1ccc00780ef113d228628289b8913f1b1c44f40ef8ace1ccc00788a9015e02cc45088a7051221dc07748ab8b0a17741f2844491531e5c453c505114b144448448a1836e01a40398c831c6a07bc72782af03ca389a44fc96b1d09227614382f88a6f14ec29b89b884474be41118444913302bc44c489b9bda053c6684899816603b244ad1491a364182449c03f0b252246428908d01fd223e00f84bd1b89222e05788769007200c3a593a890ef049443b47fd831218e605787fc8c6b0ddc10983990dd218d439a8aa1153a18e436446358c6a167442b85c50d91222631a9040910f14442828a0a910b0ddc29084bd075e061405980fe90f701bc98d48699542215c31a8734870f15941ce819d033604ac064400f801e0e1c43448679ffa41544834387870e159c433887b21022026397887120b6) (ReplayFast.packedGroup 6 0x144429d80c312b6486c18445118a761442362c8310f0e3bf2357c4ab103114ee45380c3253e14ec0078ad68a7718343cb86cb15862b5a283c4f71309069e2a58cff0f82061a074c6d10fed030e074894501d2030c1358506818703a44ac83610a76030c0d388fb2032147c4a887490626251a288c51111f903a6074850512c503a607485d184d6229a184c4fd006d03a6074800f006e17443578327114209d41b083088ba31b142e886b081d34d6c074860d0f2e406428f874911421b2c561803703860c24367c27112751b2e960910e81d31b1407485d1834e1c8a074c3810ba2144407445d18a76174445246c58a222442184c1c30f760c244ba46b18a76030a357c0f90f2e487c05980af0a3e06d40cc92e502dd197646081eb040a34320f9c1f31a710d261a480e28c9f193c45b89648c9f105c211842519ad19066c3814f18a918c6673841119bd0f8602683e08c5b01e409c4629945206ec5174623956a3e52163c141058d0a661ae86d30532418c56946098722193a2d6c7292355064e05f8fff032508f61b1820f0479166e34682668acb197c849453d8a122b4228dc3630a360a42146c56505190a7e2af829e897317743ab433b8bce2b1a14ac325050e4df42fe90af0bba0a52164c07702ed0b1e281882a81570dfc0d080aa8437086c83240838802020a159cd0b05f1011e1bd854d235a011a11ec653059104163cd87b5052103ee31686c880c7467c0318f6c81e703cc07d80208053153480c8a9d161a2a82004c029121a0acc13089050012041439685610a8e367442986a30aee029c11b849111ee24244838d4f11f6157422687dd0d5d04164828009155a243c47b8909120e0e4429e872b20aa244441f86b7020900264828009006e214c1308557121223dc48388fb02f60e4411cc44d0ca612e2004c0091209085e35c8365023100266ce8e7b008a09841b6823d006e166c19d8395058e412c109873925ae1b3c82b90df01fe08e431882170011166e27b8a168677261c47b423d9b3a1cac0d683450b364204314823d012622d48678afb0cba0cea2cdcd9d035a0d142de872b0a8a0dbc37e8d250c823af404d86090b363a3419dc33b121d0a8632982a0897314f436884b90f561c9222fc5450e5615da1d3c5610eb10cee37088f31fd61b4419d42c78c860b1c1d38a1d08be27421d3c2c70a82220c1d389db1096217c4e643a78a82155c368845f0016271c4e489cb23120d9c226864d18560e9a163ca13143e274c50c844d0ab605ec1c882c688bf0e441c784f713b10ace1598900874f12e42d6438f901a348a159c2b3121a00a41c79119095e0e6e481850912110e3e484838f12220e6c2578509046d0e6e0e1833f006d0e3e27b8755006d0cf613d831f074d0cee36989f685a7083c138855f071d0ace4828901121a1ddc487845f067a0cec1ce839b0566034c4f286b113c2421c32680bb23c222641698036867b117c13c838104b20cec1cd88fe8677158c362911c85a7134436a86e11ec509661848805108e1d2c421879310821e943699205067a0cec12c862305a51ac64f283850987113432686b088bf240448288f7121e157c0bd89070d96113496d883f210e029c48487d70a7a1ea4261845e8f1b17c433e4777920a243c480899511f2187452c89068d5f14f422684930f190b1e29e82c68c9f193c226849705410e3e32980bf071d123680587ae854302fc3ef4035892e157424640298052243401a885304c223dc10688fb120e23fc36992b0841b1cb46e54029921a00d401488cf041a2402117d2d70d5d0836150888d0abe083411788fe841b084c1cc87770f66189c3fd83710419233e480890d006a00a4150888d11f6238c483488d91ee0ddc38588ff045e156c48342a1a30e2442014c90d006a0a8401489048d070d2c10c8d248053240447c802904f60e1495c87b5105e42d4488402991f218ac47b872706be0c7c13d8f37111a00a419a43f7919e0fda163c4b90d050a864868035129e23ec48082a10b2e23e2150c2a1058e2442150c8f904e223dc1508906929f27f44eb89e3035e281a28dc51b0f65222684192d7268e0572433c35f2745165e2a0894e84632aec9884035921a00d44338597046222244f4872b262e47744e88a11072625dc95848898b2e08c44444597835a0d142de872b0c82165c8bb8e7a91131cac44449a184f64ae24cac27f11f1219e4878901070a163443387b292ef1b4c4fc412f89d613bc25d9053025d25967d0841f19cd233e542865e9113034c4798e808d97125c48346b587822c4a32fc5e52292099a278c4490bbe11021dbc3190d950ace47d8279120100d615980350e5d0ace01a8a091446288430c83b709e2279c3278994806b24141db82b30c86244432f89dd1112187c41690051ffa09844e892d322d2485408089f90d9a233c50b86c70069197e48882b30c32151c6ce836d04c23494053809b0cbe23e41b390b5106a1e448d288fa8cbf23e447b90b5105a0e543bb42b3920a24444bb854104c22744159896513d10ace13089d11cf60e541098777209620b446b89f30cbe0acc35a917892ef25dc13088f6932b39f41368e8092ef25dc4c3c9110c32150447d9013107e20bc38286b7121123ce32788f292ef25dc32588f692ef084c1ca89110c3215043bb882d26321c1473d86b70cbf))) (q (q (ReplayFast.packedGroup 6 0x8e629f821682b30a4c06a8365001e1c0c55a8927001e05644da41a581aa069448a89291246155c3a38a64834b0e7c1c780d50a0e36740538559034a1d341b284f7136e0f1449d41a586ca13dc4db9353133d03561cf8459071e069406a918715f213dc36741a5873e069406a421d89ee248a0d2c341023f13dc4db40d58a0e0cf408f89590a0e0cf408f836d032e1cb46c681a5146e291c32980d4834b0db43968d8d12fa2d144d84197801e270a08fc39f0d0a0db43948d8d0e862a7494a861501ca029c149811f034a244a08fc17b06da1ca46c684d10dc21a1455082a90dfa1d0c54e821d06b60df494a93b30aae0bfc1d5811f0da208e4001819712e50eae49c8b4512610cf61c78507067a0eac22cc4f713710eae3958782867b141c1c7833d075613dc54a43ab8a0e0e3c19e83ab09ee292a1d5c507071e0cf427b8b1916061824585433da3d2045c19e839f89ee254219ec4f706790e3e00784f713690e36068891b01a625244c181171fcd0da669f839e86932624007c00f114d0d0613c8af8867b03544ba413784260e6437481110097084c1cc86e920c2074c02581370485003e27e881f001d09fe4db827f12750c964ca890e8623084c4444309819612ac23f42ff933a2d144b8413980d604e20c1d1291b62060a15fc42d11dd0a8e43b91ed0041065e1b18196836b06d40cc429d86ba09d4567429586c2459206ac28501a900d636b803485132cd4320426f8732218212bc369052908b618a851a841f14fc81341a78aba2a620c8c36d034d030e2f488aa80371bfc00d400f8ca20644282800f12c6030c08f89b908b2473c4ba411f86da1a143a1872920ea03940538a9d1b1a254430a8cfb12e9030e28289b70186248c4d4827d0be6047a0e4c64d1351069648b891519f624620d1c4e7062506460c8887c832f083c13781a28323064411681a50392065c12b8383034a200a12bc5511271065e0e48196845b07240618494839307240d28191001e08b412b87b90fb6154429d4257870606949d4422d834a08b43dc87db0aa22582116c383008106460c8829c836720041bf93b08323064443e4197801e065a0c8c65103661ac40e481b30a7608b40c887b2845b003c282822c8323003c7fe85051372258c0238191201e26dc9b584ab275d08b698889628393030c30541b7868e4c320d9c87d01861af20d1c28505fe095a0cbc50514a906468028ffd0ecd063e18887a682df17a470d41059bf613547dc40d585fe441a061c10501aa030c28289a912a226e477185a3107d041606a80c30a0a24ec4a883090e86029c34280e5243634f44c2810512e900ce027839d0dfa1a142a681b306f603c4692821906b6345c2c18032822f0724329864d12ad013e999804f022e0d040da404f873a065c0cd80f1009e149c1a44105841e09c41ae82fd020a0a4459487b50d662bb49308856801f003c453413186be1eea079c1150c25003e149800f018603561ce8abd0611003e007860a80830d7c19e40358f7a388a007c04110fe035402081a30526159c007803501e6244447c8909117223fa079c395064a03cc0db400f8526159c098800f10da0e3430691cf02de13d45a289a882df24c44be838f12e104c619580f30125035606a8041034a09ac50040d5808203541358293006a41d40d1890f04fa17cc483811f893219342b440d58082068c13588f880830a4c06a88a704d6010443e905b114d01060208131070615549ad811f114e19449b5853704f61afc1d587b3200a064405d83090512021c8e6829d15fe227a098c6b11255047e453826b114e047c193832b05f6010407c90190c1a05c429a81010c16063c0b781310545063e2aa818f06c20d7c386416f8a0a2ae2091c7690dca1784223411fa722229a079d0f30e65038e3b484fb0dc9035e03892c6818f4df43004041873a229c1168287023e035c1938123222e074c55e8749159a149c06380f302de038c0cb804122ba0afa116c39d114e2af4116462191c23d2c1008ce68ba30d5484745938732074444e453983a62272288c76924ce13ee2f584ee89473fbc32d43c1850209f449943b59e5232c41038f42849f152c323824e845b08b401b43398c321daa189c6b50782188427d42bda11e386a141c201040a3922139ccf511b24cf47ac41dd8956077406586af0d3908b6268822c83ab19640ea423580da0222119c8dd09d5035627e800e806b003c26891f0801f00dc119886d018609cc01a82350506229c07c8797014e0da4453832b001e0ce41c6817b1362035449c42358186182a01ac2bd071a05ec453832b06d2003c13580f90f2e029c01a89c51282035610780d4806b003c01a82350ca100d60078943006a26c215ec8a70f2e029c135800f1256125411a892881ab42d41b3861f01a90a0e2d688a684e708cc453860d06560da413580f9133e269c2c98367062625c41438127057908d610782730eea128a06ac82d106a03543c8828324ba08d2119c037046621f44368511034a14e41da853b8a0a26a2288c511053908ce288886d018614ec2e88a41114e247c007837301f206040539363124608cc489453b8ba224aa288c5110ace1834415451181861444365853b10da183436a470d8a0a29c236ac00f11260b4c44346cb8a7621b428288e315a914ee061860d26d11446306870c8187) (ReplayFast.packedGroup 6 0x24fa11ccaa106f6153403e801d006e2bec58285fb045f009c3f184ef25aa424a111c2b1132d08760078a5714e60b2c5374215801e14f456c41bf801e24fc13d81be841f17ec82f88ae8417003c363862284132bec36486a51a8613ba0ebc5f7086a13bc06c86d90d9107560078a5d03762a920e3c00f0c5106fe007879b15da259c22e893e835b3a7c97a8cac834b003c998415d812e003c7b88f8319a2106c4cb4143801e262449f827112a9025e0078967062a262204ac00f15a20c54557407d80961c6400e803724360ddc03e8213072a473c840815d015e21dc1888095051e1a24829881304860694153835a812b0e541809059012a414c3a0409596f61cbc1ad88590d0901f602587190e9a007401b921b012e15842a39131012a15d4396807d096504867df84051f5501f600e8037024a006400b80eb07e6021438e80d100f9025e0a1800f012e012c38c874d003a00dc90d8377239e4c1c0eb88e507ca071c0df8ab503aa048498a834f06a2090405788770546021406888da8243082438c8377076206b4090820f01e2046c10588ed1166090a107c3770b4218e412042098e320ddc3d6906d0e3a0d4443741d5801e268c4aa8927135a18244e041bfa52a1a143a187c301e202bc31c80870c6906b60d68085078d050e00789b50a12265a04bc00f0096025c55a86c70e32007401b921b239e034410a8877028506e634982468287003c0688b1d124e050c6c2818d1c15025e02592950e9a007401b87430d0a03c431c80eb096e486c06880d3012d06b61f98085044506963c48377030a0604445873682eb003c4b389551312270c4bc9343136901f68b3807c8287003c4aa8927256226b2090c3770a4212f44568300823f003c4b381a51385025e0078955134627044938b511359012e1bb801d006e025c2b08547226202543a687890aea049409082130fea012c03a807300d24cfc27784eb0a5e0b6c11993070b0a17740619299062612cc11b8727147e050c738404b8242025c00e80370ac2151c2ba8095024a44c408f87310d220754025826700f608ca0acc5750d461cc2031c5f5063e018c2028f74828738c40f68e428243007401b8097012a0ddc3a68547030a15842ba811f02421a8c89886990e760564072814300ea01a499f831305f625744c9899b041e25ba0a1c11f06ee025c00e80370ac2151c2ba812112d602543a681850d4644c434c873b02b21b1c0928ac3026e0cbc0a141599f1e03443638125026e25ac0a1816d10d6056462785f513a905667388d7d1eaa50646ff41438c0a0c7c7998de9283235ba09bc0d10d8e25244c28981123625fc4c18175017e050a090c097023e151c00e8a4f006d047e00e8037012e02541bb85470f121d3484391310ac2461c2e184e50dfa005c00e80370966114c07583f3010a030c22287c7037d025e00781210e66047c3fa821306ee259c4c489c3124e26b404b83150d72062c4d1854111ae20b47fe8e1720221b1c4bc86491f2a0e641174097801e047c09089c312ce26241c289c10496268c2a08281012d04860078349023e2afc00e803702421fd41bb8967124e0d7418a89ad0aba21a435981590b3a0de40dc85c5015e0a6409b897882b3003c4d6855d0706268c39a89c1096a125c261864d1bfa063481f411f801e259c4aa8989135a3b8c423874b053903ee007934e809f156c104401d803a14741c7401d847a013c00e838f01f639ec072885304c2473c08f83650d7213dc4ba83032276056428b92d114910566142830305361de208fc11f149a292c51b85570d7617cc18c8744823f294c42087a50ef213dc56440fb90a61cac1a281ad21021e0c586404f809e0e3c07d811f09ee373441f84ff105e235c2a08993133e228c10e411f89ee007410e8279137103ee027831501f608e2027c0fb023e0d9435c82a9003a25b448d8159009e15044c042a994a6085c420853f0f4a1de455c411f871e0bfc07dc2a9023e0e3c7c7821d01f6007457c84f7042e15044cf818b04f624ea07dc01d071e0e6407d845880970ddc84380af00950aa61c78f8f12360aa400e838f023e0e644c680fb8a8e0dec8c388170e4e1a0c00d8aa101f62a7211cc7d304710bfe00e896d131a0c0c31587d31235047e08f850705022be2125c00f1382013c493838304961d3449f42798fea00ca12cc27904b100761c7851d003a08f627b896282b34a1c384411d801e26d206ac00f12cd007627b895109ee007408e81590d9e0bfa00ec4d101aa056400e8f8f04c2047438182930dc21b4427b86c702ea2ae452d8ad5187a08f2148d1e1033606d61a3923a823b03540ac801d04c23e3c2b1870305261d3404a8789002e04740da8075052213dc16742ff86ca4eaa167c99f12ea150417e82ce8523134437086c702ea1b4470584d51f910076007895502b2003c00e9272834b3fec4da401d907e00744da415981aa0e3c2b181590e2e11620acc159071e03547c7856309a21b8436881a5012a421c3c480af023a034c0da8075022e3f1426a8e06847313dc4ba41a581aa09840d2415981aa0e3c13085068233238c4c840d5843a056408c80d4834b419c57c4119862a1ae41b284f70232294c2a08847133e1d2c3a68951052224ea0acc21d02b20bfc1b681a50e5a363406a823912a226a45a2897485ff246c06a82a9930a)) (q (ReplayFast.packedGroup 6 0x1d7491d4029812a006c019801d006e1584023875d08c200843638547226215d434b8699005201f44b58063065e18140138237106e01ca04ac01b0066007401b8561008e1d7423080210a8e15d489886970d3200a403e8127012e1b1c4b5809500c5025e0b6912d25aa465a04ac8d30c0a08dc039c12100e60e9404a4073883a3cf2031c97f131a24cc4c08985079a187c7d740298042007401b801b00661b1c2b085470aea00ec014913100fa011c3ae86990d2248ec23080d1068e0d2c1328073229202841898533046e28fc25d809d202e1812023c01d006e006c01085610a8e1e62020c041145a1adc51840418d7223d2014c01d006e006c01480210ac2151c2ba875d0e6100a6014801b0a8e007401b91310042158453d85748053008400d801d006e15842a38575226200cc363846100821a440148127008e05a48968185036e018a023c605004e068c11b40298036151c00e8037226215842ba80410d2201f40bb80471b360d1c1a582690051018e09b80a90a1226e44b182cf12a100a60c1886b0051011e00d801d006e05c407b81770a8e44c42b0857500821a44019807d02fa02e404d832f0036151c01d807d05ba36240c180288083006c019801d006e151c86b40338042006c00e80370ac2151c0ac4027812e03aa010c07d003a00dc3a18021004e00cc8888ac2804f006c342802102da059c01387430a8e007401b8561226201f407887170082077c23987cb075a215c99f806d00de2bec277865b04ce419c031838c8083006c342802102ce0dec3a18547003a00dc2b086fd226201f474a90bd0a6612ec38b83c91a4a026c0208369008e12ca075cf931f0e1bc47f040978d661bac7c986f71f11011e219812e808301f400e80370036158438b86850042059c0b687430dfa0dec01385471a4a026c86b801d006e151c898807d086613bc17486c48043007401b801b0ac2151c37e913100fa1d0c74a90bd0a6612ec38b837b00421f1c36484a108e60cea010c01b0e86151c1bd807d003a00dc8988097094211cc692809b0ac21c5c2f383c900421bf40239091008102760d98e70812f025c00d8b0515f6007401b85610a8e1a141bd87430dfa44c403e8e95217a14cc25d88e701e2011c38b809c815308dc48e895d046225ba04ec547003a00dc89885610cb612cc0ef87cb062601d403d82670051025e00d801d006e15842a386fd226201f43a18e95217a14cc25d86c900420dec02387170b3e415c1e48d25013601061978d8905ba00a69ab90028043006c2a3801d006e1584898871702ee02743ff84b2803701f4010801b004e01040078d4d0d8e2ad401440418042006c3998027803a00dc34287430f8e059c0138aa10472075c47840278f8e009c349885703ae0822013c7c711e2083a00dc027003a00dc00d807d0082133c07d4041801e006c55a86c7004e008403e8cf9012e367c77881f7038e07541c1821d03760352013c7330037008403e801d006e15341bd86850e861f1c74a801b1dbe01045508a9d15f62c142fd80270fc61a5496a909702ba05a427740418042010442b86930e69010601087c71d2a006c76f801d006e1c3c57d86c90bf612ec352869900821ffc47784ec8083003c00e803700421f1c36484bb0d4a44bc00d86b30d0a039403e874325aa425c2778127153e069410a401b8d0a03c474a80210f8e01f43a1837b0a9a007401b804115422a7457d8b050d9248cc01384bb0d5203ac89787cb054642e42c0809b0036172c0078267049a2552020c00f003a00dc3a180a71d2a00843e3807d06f61bf439a86930bee0eb442b8097004a1acc35286a901d60a8c04d835b06fa01044c44021801e02a4010807d0d8e2ad408f8787005300a4778411f801e008455a86c70152007401b818f00fa3f8c08f8d3d099e050c0ba411f801e2ad436382fb023e33e409381711b622b9a08fc00f12ce2624308893f124e270c08f89b512f228d40bd883310720b2c142879d091903ee0a180fa831f02a40108097041502a60108732812b10747b74029a6aa0352010c07d003a00dc2a6837b0d0a1d0c010809502d205b40548aa115f62c141178028815302543a180a700fa0dec05487350a921acc17d8349070a0102054c7350d0a02540b680210efe1d0c03e804706f6153437e801d006e0f246928ac301360cbc16e80a90c9e1a446c48220815308dc598409580421a1400e803701522a8454e85bd012a059c104409580fa02a45508afb00421dfc3a180290fc64b542589093031e0ac404a418f801e162c4cb4029801e1dfc0148a75044502a6007868501e201f40238743003a00dc05480331a7a2b0c0a18a9f07921f2c03481ac815300843a180a70d0a3a5403e804706f6063c0b38735012e02341a180a925aa0e140df8548831f00843bf807d008e007401b81770ffe063c258864e831f08dc8954021803a00dc34280f11d2a01f4023874306f61bf40c7816d047a0fcc3e580210792026c197838905ba08860a1900283671bb400141a5801e06944b3893f124e25e40bd855f0366088414c418f8e861a140788e9500fa011c00e80370e3a0264561809d02ce025c0c780a8837f025c3598041801e24fc0df87b5008102a60078a3903aa29a204ec7431d2a1a14078871d013a153437e8177015208f622387950889063e0078967031e) (ReplayFast.packedGroup 6 0x11345a28653034e468c01b4121a0e602ac1b6811f129502ae0558998823334a414c8db2815741cc0908243015604640d5931912b9046641a87d9105a090c09b8d9d014e0644090824f0a821dac51e8ffd200a02ac09b8191046e0464090803b0cce47148099169017625bc0d78643055a252a127cffd026e064451d900f15b902ae12181370156151c80c8009032208dc090891d13263fa48da882712dd090e08c899a835f1b1c51f8e78835702ac38286b715bd046602781190e5625fa090c11902421cac09b4121933618644c74119809e25fc2a381ab068e06141a8812103220e5411b8093035e39f408c824310e6391c33b8e74835f199c13683bc835741e409bc04f12fd04860278121026708dc0c8897e8243013c4bf8aa106f60ee40498393219e25bc983825a82330a6c30c861b14bd013e0278935070a048408c89910ab61c84423874b1341046609986cd009e24d44c8891d05a6252c8398121060e247402789350356263c08c895d0a3a240c09b804f20620c1c2bf896f155241cc28e824f0c8e0c54096859282330c1c09083a10526006c08c4133932204840278935035e252c1ce90730ac6066c36986d112de04cc01b4307826e266a10fc70b065a31da055c53f0a822b7a027c1370242266c02780ab0233240c59689928157013c149807c809f41cc4ae851d12ba04dc4cd8361043e0484481804f123a157c055896f062204644a5404f86e204dc4cd8361024241cc385864b12de252c183804f132104de09b83a120e6025c19d8008826f41cc40b8999070a048409b858c83871b4401b41378f663ff482a8990824341cc09082370ac644640ef87170965048611b831912de34f409085631f1e077c7e1800882432bd409081c3026d0c6683982370ac60c6428e8333067714344c9433383be002218cc3a100362574481835d0da60dfc4cd86b90afa385c4c84317a55e00da188c2c5126a0c5c4ae41ab870a0c440d5431792de00ec748431586420d843f2803686230bec85a859710ce20b44b792f312950c360ad800885b70c5c4ad41238a5215d2025c51d0095023e16d808f22b60b8c03b833f02463b1413c9072860714344c242ff820613a216dc16b012205ac762915b116208d20e5c50d1351050e286899e811f455c04741018dc24094001408fa2b60b6c223808f05c6072c08082fb05fe050c09042ff85c61b84047915b05b6111c8129119046e000a0a1c03502850b6e171816b25c61692047d15b05c610040478278859f0224048806f087d0b2e38c807d003a1e5c01b80af10ee1c6a164c7270c2d0b1e39684188583065c10e818f058202e42d680d48583087413580b881d7156c07540a381460d6a07cc32701f10ace8479092856304240858a328437098c10d826685531a1c2f181eb0b550a9e7a8866b1ea50a8e186900e806700cc687429d87320aca14dcae30c3a29aa14cc5470d82349214bc2971bc6053c661429782a2059463141ab86be06ac1d4426b84d6006a0e3c4cb038d0a3e2fe84f10c0507fe6f2814f198907ce0f98c511aae07946a241f383e631340f38c4a83e707fc0f94289817a4e5c99d8c9e84f309e421284230816338213cc6310852104c7da427794fe2b7405f8a3a84e331fc0a78db882071484081426185820a1c19a425987863dea125c4d309aa38020adcb350512056c0a28c5c848f148c81b423d8e6e44c211cc50d001108c61d08096831f26dc27b818f047227141188929047a2c3c4c5423d806e26dc11e850d121d08f61188929099e08c44948d3d12f60dfc0c78239138a15148988ac3092202ec0c782311252158c4db89af022e1f7c22689a50a12077a11cc2391316063c1188929136e11d44168ffd0a1a243c7c7897b1c2e26ba11cc231032224a2118c18f047208c4487823d003a00dc4db83a7138a14fc97491cf12f508f6118890f04720a4c00d40ff897a03fa11cc969031e151c80c890f046314344db422f80921fa2111c38104b1088693382c90dc908562c292a0836b4244251417b962a0d140bd80fb0c3a063a0d2c4ad0d41047e3968e8c81cb00742ba8561006d035610a819701aa1a143a180e5014e047c0d29075031e06d407d821180fa0ccc82541b586c606b4181828504fa17cc0dd878f052e18543cd885710461acc0da86fa823f035410880fb0322047c30381ac842303540d68191023e01f410880b8842b047429f80d5035a0644974811e842306d4108419184c2085490d819100120876286811c842b00dc00e8261058e02e2107c7b1263103e600e80f923c600da105c5b90b7e1a82104c825118e19cc33d8fd683af3a4c0f58c9083ab10ec31f41b3883606ca0e3c41d0fe620ec0ba41bf87321b6c29c400f8a3a00260078008836f003c54941b5801e2c720d9c00f237106b60078978834b003c4aa41a3801e127a0c7c00f138105ee00789a282eb003c28a415d801e129a0acc00f0949050e0078ac0826f003c578412f801e2852090c00f15ed047e007892681f7003c49f40f1801e1272075c00f135902e6007890c8153007401b409d801e140c00440978a8e406400d4095822a09a2039c6ff0e020092031c27704ea262a023c5bb0bf900ce5a082270456341a014c547243d008600e8037158606d455e401b80fa007401b801b0ac2151c2ba802100522b0c55e8731068e)))) (q (q (q (ReplayFast.packedGroup 6 0x220b5cd9502af055c709414b9b7e052c709408381063a8c1a280bd06be3a9c1898eb0825f058c70940839a86177c2f48ea70dda3aba02ac4d106ce140c02a8ea7081e1bb437986f91d5e3ab474f808302da426c74491e50012115425480bd00be05bc75180670351020e02a8ea70dda3abc28184f7081604ba02ac50309ee015400e812e80ab0d9c26880550822020c6df84d51d4610d417f8c86810717742028c8702d610f474f85790dee3ab4575872721610156268805506ce140c004845509ee0eac6df84d51d4610d4216808287570d9c28180090952150c26883ab1d5a1bdc74f82e721f604ea1d5c4d11079020e7508c87005e0eac3e4875300ae020a208c4d100ab3abc8ef84d31b7e0154751440f89a23a9c37686f30df23abc7568e9f2136400a206cec92005102e75384d10de61be47568e9f213605b4801440982c2384a17fc02d1d460bfc40d8ea085ff10146df80570282013c017883d1d5a0bfc8b04405805a0ffc751402d805a0d8217fc7c905db1d4c041402d85fe00b426884d51b7e0bb474481ef1db23a7a016c2ff00b6050420482ed1d1207bc2ec8e9f075210143ea8d950ea600b4041440980fe05dc0b8840585fe1014750804d02d22eb46df8ead09aa02e43798ea70b7210dc14c8036880f1be474f439d87520e742e985d9090e3aac7448d3b0d1a45fa17fc0b9080a3a8475786ed1d4e10dc26983e7006e158417f440587ce05042028eaf09a645343e886f10fde3a7c01b817509de132c0b48d94880b0f9c03f83cb088202e4257814108070f9c03f83cb088a17748cf85fd1d5a13248b087c50fde05d437b84d109aa3a7c37182e71b7d10062548008835306a47558485036d0fce87181a286171a6475842598616135412c414f98ee053c6da4003800605840a58c6c859312bc16442cf859e08721f7c80b23d629e483740e58a8e03921f6c0b90ac200dc00e8901130a02e42b084f9006d0fae2ba86910ae503c63f380f087d313bc219823c82db0f0c0b683e19cf602e21eac7371d810f461e88e5f067a39521e8c35f071a39421e6c5610af215d4219924c852b150414a43c98ac22084217810309d50f167d5833d1f7d043e2b08103021e08f2091c52302450f0e04b80b880c7018c4a4432786520c9c00d43bd9e223cec0f08ec687773dbc19e8f78834710040d14175880205d20aec40102b905662008158875b10041ea43ab88020f421d4c40107dd0e8e20083ec873f10041f4439d88020faa078c40101e1013e20f804e871f1084027438d883a013a1c4c493009d0e06284804e86f3106c0274371884a013a1b4c501009d0d9e27f804e86c7105402743618826013a1afc411009d0d76207804e8693103402743458816013a1a1c409009d0d06203804e867b1014027433b8806013a19cc429009d0a6e213804e84e3108c027424b8bea013a121c24b0535077e0ef82428357423c0d5417b8c2a05ea12dc25b04e10cce10986828243488409043198a820ce20d9c02f03650c560a08854862710f452840478bc2011a188c7650171038627080e083ab16e40ea430d8a8e44b401f8780860f474c9d6821c85a716e41f042cb882e013a0ffc74d001106be0d781fe858b142c02742c19ee63ca43398f76855b13542698dde854f12a405c42a59bba135c7a3429b9be6135c7e0420d8ad614ca0ddc141006e140c086c20d120e19346ce8009021a11cc1a284a9009e12440dd838b0e9a23e448883670c360eec3c6410d83760b14004874d0322151c10685730af2153c2b0872b006e04ec71186e10dae210442288f70fd63ffc0868e1f1bf623e4488890706ce186c32684871092146426d420d837600240c8854711ee063c429877311f6241c5a28036837700243a688f9041a06ec13e85f3041a241c326819111ee23fc33f83930c361d9448841bb91fa0834483864d00121d34333836d04fa06ec9a6906b054a3aaa106c18f041a23fa0e7c1cf0db21a9c2968451025909e634d818f041308244638279054d0a662bd9130851f150c05c4279918e19bc33a8f5a80f717b403d856120fd09de05e8cc503ee3caa09fc179027e0022136c1710619096e0b0814b18d5093e2f8804e84873e147be86731e5908de147821c844b19e43398f8a835f05940d7421d8c9e112402741df843a077c795421d8cf619c47bf41df8cde3cc20d7c15118c906b62a280b88357455c70d8262834f36a47258153199906760ce819b0746004c599419783220cd20c4c75f031234241138d14831308941158ecc826f02e409985630a8615dc33381370266150c87d413785821c0c0c88732826712b405c411d8e7a1ff2040c081009d03ee2238279009d03e62218661009d03ae189804e81ab0f3402740b98172035407c81328173062408e8137032e03ac0d68e05107e20bc28692b301720b2c07d418981d604dc0cb81ad0692381441f882f08ea047209bc54d01aa4064099c21d0171035606a811d003604ca06ac11d01aa04ce28680b881ab473c06a4121958a006a08fc37303110406289804f809e152c09b836d20e6040408f801d1b1a00dc2259130823f0cec4814101809e04dc8398191046e04042b081de81571cac53a845e809f013c099813703222474090836d20e602ac39683b9072625bc08f81910a8e034439681a704ee34da0d3c72d1322) (ReplayFast.packedGroup 6 0xd40e6806282a701c41ba8196818f26744d382d9129901c606380710012064419b81531c6d031e0ce8071018e06cc05c41cda6ae443c58341b3814e06440fb8201036602cc16441b3840207dc094832d05064be470a40c780e200240c880b90216031c1bb84cd043e0c7418d40c78172042c0c880c726ad06763a18071001206443638337062a21720ccc54706a60d3415c818482bf0da401b415585ce0bb2038c19100e200d405c93570216031e31580c6828f0e9416d40c78a8e060c00483370d8e0c544b58ebf03ee3332038c0350172051c0aa80710192151c91d817d021600240c88337018d055601a80b90a8e447c0c2932b1a49054e0c88314828f151c2b18290827b151c2b180b50f96119c09480db025623ac0ce40c9817244b406d813d019219a405c40c9817244b46cd83470696158c2a38a8f0e8622448538191019229ec05c810b028e0acc07541478172042c0c8844509524b0400482bd00c634f4196406382c6018a09ed1190171042e085806b0d164a0c896410b8ac647840cd8069068e4a22063c0c702be055462b40c7995a054c6d1403581720ddc38581910e9a012c004873d006a421c2a381850ac6066419a806382c232b201ac3770e160644325803512da09d44a3403586ee1c2c0c8874d0096002439e864b00c600dc0858035039a0e7a031c3770e1606443a6804b00121cf484385630a8e06140cc80af0166192c07691e12392018c14080c7031e051c19a8efd0da6177466740638e7a018c4a48147097d031e1bb870b03221d3402580090e7a192c0d981d9210e02bc0598547030a0ae41a8834f0ac6066413a8947028e0e7419a8efd027a031c0dc439f89f225421cec54703221a8c19a86e10386333a0a3c547028e02040f586a3006a00da0d9c3770e1607640c8804b023a06cc1cdc063071f0a040c741b38322012c843856306ee151c0c2819901661c2c0cb8efd167e49a497c419990121a2c0cc41a3834606cc1af8f9a870f04041cd43798202353a1b5c8f3031d0d0e1a18361009e3e7a1a1cce5067a337219dd21d223e128439843258702248a189c31319aa0d847cb4313809e0cf466f42ed85da3e8a185c56f0ea10bb67db834319d10b9e173833b06ba3362173cf9b06f2338a164c3371a010aae24484851a59098613083368553372463381e51bad092630180ea848309041af833919c5090667683611f7508f611e8cd9071a33b211ec04f06723e9a051c0a30a6506de0db8ce3067a33620dbc04f06c23e6a0d9c1a31f4d06a628f852121fa13a20d1c38d067a3eea0b7c50d124505ae08680b882b30aa446884d8818b084c1cc8e910189055e1ca821306d6420c96b93472082090415590a280b3024402c414b890a121c6b64145895e02e2097c67903650416192890081e3041426b84d31be1030606084d709a63472060cd7909aa3482041c7610d1e099a02cc60300b101960328d71071a35da032c33d06be35ca02cc05918f231f41a08c7a80b3016472a83431cbd01661b1838f1ca1015e02b8371059632ba02bccb3009e3ce202ac05519660d847a04055868a0dc4658402f80ca321c016833906e20d840278ea7017a3a8c75085df06163642016c02f00ca321c204802c805f0194643805700b2016c6df8e891d4600bc74f915b1d4e1bb4041402f80ca321c02c8e8900b63a8c2f680571b7e1bdc3788ead21663aba016c0b901823a9c0788055005a3a8c21684311d420514004802f047a00da017c065190e00bc0788eaf0de23a7c02a81691b2a132c097414581823a9c21684310bbe150c7588757048e11e2016c0f11d5e1bac7568eb101823a9c02a8065190e00b400484a9017a27c475584850cae2832078ceb100ca321c0a28ea3005a002422a80c11d4e01540a585b9086e467405e86670d1a0e7475587cf090a03c20a5cea300ca321c75084410d32100a0a2c0c11d4e01540328c87085a3a840a28ead22c213243e287ef02e905160608ea7233e02e457582c9107904be0ba82ed0fe1030603285ef0df21bb474f8eaf081a17bc0328c871d4603ec01684010171023e8ad813e81070ffc757406580ca05ac0478083028a10ec75386f30dda3ab45d68eae811f01940978e9e80cb020c0a2843b1d4e101c0328dbf010605142178ea308763a9c0a580bd02da023c0048e8908aa019c0d486f31d5a1bb475782e7222901960418145085e3a8c21d8ea70b9a010c02a814b017a2e9403280c10de63ac43e88ead0fde05d437c86ed1d3e3abc76a9105175a3aa422a8d950cea06dc26284c7090505160418157086a3a9c3798ead0dda3abc37c8e9f00aa3a841248dbf028a36540b6806f0e2105160a281c682af3a8402a814b017a020c751843f02de055c7558485073e1f3482681591d5a1bac1e78eaf1d6212e475441599d46020c0a5843f02de015405e81571d5612141cf87cf0fce16dc0ac86670cd642c47588ea90b1e1c3c31e8455034505660a580bd02b2020a17fc6570171055e7518083029610fc0b78ea100aa02f48df8ea902ae3ab437b86eb079e3a7c75787bf22e6432474480670751055e0a5808302ae10fa0b7c5d50ba617647578eab1d1245cc74f86f71d5a055e4f88eb08133026485c8387019d052e041843d1d4e101c041816d017212a400481571b2a1a2c0a54157810605b405c84a902ae)) (q (ReplayFast.packedGroup 6 0x2e403888510172004448540b384260d6c00390a0802302e4000810d00e20ddc008801925c612f406e80db01de1b941cc80c5000e16c417280b3214103be05c85610bd617b427940b3817201c405b80b3001103ae0948036800302e403881ff017201c4000810d066203bc32580eb1186050c428908a81d702e40388001021a0cc40778377042603ac0dc8efc81d7043407587308287226c0b2815118dd04f60508532825743fc05c40ef81720ddc0778001021a01c4325832d251201bc09540f181e219ec0c7412b826a04aa077c0b9000203bc03885470ac204dc01f80ff09d621ec898413781720ddc87f40ef817201c41bb864b0a8e2c0493e40eb800203ac05c864b026e02e40778071226a022403788850ed904de05c8071021a0cc409a8abf0012192c01b813b0dc204a2075c0eb017104ae01b813b0dc20962094c6d108ae37aa075c071000204341988135157e002437e864b0a8e03ac2b084e5111e4ca2075c0b900e204ec094400181720ddc2a380010309030e22280ea8167041409481630185000605c80010166421a000c0b900e2043419b80008253053c0828c5e800302e41bb8547030e02bc109839900e2098c00082ef06ae0312086c0b906ee084c73d839510a6412c3a691dd0422043498e90571d6e2192086c0b910a60ddc1ca91dd0e9a084c10887a31b3a02cc8258071021a39ec325823505ba4704090c96b1fca2e7208cc121005e046459f41218576080416f411983c607ec64c410f843a202c801410b8fc241ec91780fa820f0ce47a140c398ba05440a740a180ea028202cc6c7217a349432184b301360c042998357000e0164274843107e210ac2e4807280b3239406180730dbe1aac02c410582c201fc0b2814e81fb0fcc1d140f5897a1db2076c0ed01ea03f4398801b024e05dc1f48149232103f6194873081eb1cbc076c0b90af2006c05c812701da10c43b685211d8103b605c801b024e0f341ea817705ca09ca05dc33904e232ca04bccb506e23d2a025c0b504fa063a020c3710596322c0f08c9c803702e407280bb0096049c7c7856f012e05b4469876d0a3a12f403b801b0242225c3b184b30c061f2c99f824b07a2010437b83c480830eec6f38d6b031a0102072c0e5017102ee05d80c78af202e205dc1270176031c0bb81a901cf44c405c40cf86e20d141658cd281933dd40ea8f6a818f031c1c9816d20d9031e063826b0e65031e093810e8177049c04b816d11a5025e093832702ed012e05c83c323d202e428e86c6801f012c007895e8097267c02580b9012e08e2025c04b02860022025c99f0526012c48f80b9017625c48f48329134e1b1c8ac83651dae20b47fe807102f6190c58d92148177012c48f80bb2682269a05dc0b90e560392025c04b03222602025c04b006e0274054804b801e257c1d080b91a7a25c417e80c9134e02ec004804b018d032669e8971001e257c05c80c90c562532007c0b90286003a063c4cf26be031a064c0b9044608b40c79187126d02ee073899e816b007405c80970191007600e80370176250c05a836f23ae02e205dc01d006e24ec0678913017624c48e780c9819224ea05dd169209e02ea067d21b0193143447c40b581720df41cb8393122624c42af86d3016a1cac3908943107e20bc49d80bb817214347fd88f90a3a24ba05acaad01710076281801d11f102c605c84ad01620024396814506d22ab401b40b181721cb4072407d872201f2051c213112a098a03ec44d054101de395809680e3147403e40598146083201ac0b90a3a00240c8816f017200d44298395062220440c780711b3a029c807883f0fae01644b8831912f9016605c803510a6063c038900f10821e942a38333072a1474004830f0da6041c151930305a900d6038855b00b202e428e8009032201dc1c586d3006a1c944918951108a041c0c94077806a37044ba407181721474031c1cb0011016605c851d0012018c0e580b90a3a0024329805880c7192405c8e7b01ea03f46ce854706662ada02cc50d12a100ce05c851d001200cc0d08985006b02e428e8238806702e428e8009004205ba014c2ad0549008605c8021032200a4306801a805300842a590fb00421d3401981b10a9600a40c287f91b3602c415c8199021642f425484ad08e611c401a91e100ea092201ac5630aea06540768829067500ce010854b005206143fc8d9b01620b3488991e110a2033a014c02102161d342b1854b03220d1c1a5834d223e0dec1b9928d0336060c01480b50f9604f40be8129263e04ac1eb846b065a06ac07c92ef026e04749788b3f020a25ac0d340298042191c1b98191066e00842a585630e9a042c1bd834703360dcc3cf80db214e446425484ad251a0d2c88f80cf056601640c88183005200d4019818e80b308542ff80ea806b00841a3834b223e0dcc3cf85630336036c8539119095212b494680cf019200a2019c105028e00cc14089328053158c94682b300b100860c880290172012c2a38020805302e4038802901ea0dd41b98d9b001206440858153006a018c3258639015e01dc8f080bb2392067471b8c75029a046203bc10b032201dc0cb819d8e7a38ac0f58c76832f064408e8e3680c700d40a9810b00e200a407e83731b3600240c881cd1c6e059463a403582a6042c038802901fa0dcc6cd80090322) (ReplayFast.packedGroup 6 0x68c5228491034e03bc0738316834703bc0c681a7001e054c24889b1124215040db82910346039c01b41b7900e143c41c418d892206440c641a7834e0644248818d034f003c0a9849102ea00244d889210a8203bc0738037034606844c141a3806a085c4b0419d82aa00220c6c731034d05d62488155844602a20a9c497031d046e630838d18cd020e37583c68093054c0ba808302aa4744024811a831309140c480b482eb054c041817519c633a41a48cec82eb05d414d835d1f7505d67e583631f6d054e04181b70482273c3b78152810705ec1e5823d02f6020c165804f19d1020e528817b02ea177c16191490c0604cc347800f01060354126895082eb05d49d6417b831a068c8a4817b1e3607ac7a8417b833a06347d381c702f607640d141c7831a068c2e78fa7038e07661b88fa2838f12cc34c8fb28347063466c8ced033b16e43c29096831b17bc19c8cd922922a5c182417b8266180a0bac0ef042105ce6588ce3044e32320aec3990435052619b889d0669050611e866d1f52013c677410782820d84083414199620d7c65a411b809a054a081c283024103ce48a894912b225441c185d681d703ac79d804f1969014e85b83dd00a60f7c2c291f701f5038e1c4800e819f024405c40c9851e11f423d86930a5203f205cc0cf062502360a38199007102161258087028e0664125819d02da034c08b80710c8605ec7eb86f91f1501960428065239e038a032d1cf000a0f9c1ca921b00ca4022043c00507ce051c21e810309d613a40939270807305b404383c30036051c0ce800507ce13bc95d823300ca180c01c808d031e02e48258117049e1bdc7ee40b9831e085405a81a30c360e044dc408d811a0cf47b6408d87ce0d040ae4087823601ac0b3822302a61f2c2594065917a092201cc0431dbe198c0ea801b000a0f9c47288cd004d001601c800504450186012811101e500e6030816d00d64cfc037808500da2b0c00d803905420f440328df3031a0c9201cc039071a07c47874039871a3daa002c005007e00f40a9400580c205b42688141011a10cc21e808702ce02e40a48f991cbe36b4265803902ea1fb4826909f075a16cc0648ecb0e7e0a4c0024149828213440b6806102ce1be405ccf6b1eea071c6d34087811a10f4219816d02e6021c15b80b9054a3dd2064c0c91f3216bc7df40c98b52169c7ce40b98df20a8a043c08d087a10cc0b691d900c202340648087086605b40ec86f904d1021e21980b9010e0924297826b09de05b40b98145028e066421e85110292086417481e30b921c5432188710e61078e15a871283b30234219816d087a3dd40fa8f42819310cc05c8087049212ec29784ef087a05b406481d91eea078c789851102920bac10c8d4105471bdc7df41d984d610cc277816d0df21bcc7bc807720e10326219843d02da4762030c04300c2171c0c281d880c30754431804302da01847658eb50192023403681f11d1d03260a3886303aa0184765819911921bcc7684061828e218c1e5816d00c20324151819911920a963798f7885470f2c431816d0192010c046806d04d3079c783406183aa218c02186f900c2023403682a280c31be40ea814710c6021421c82690206049c03082a383c63c4a150c4ef0bba051c119415d86be3daa02bc15d231e1dc2020c057008221e214cc28f20790a46007818f092e260a087d357021d03d67de836119dd02e607a80b8846308c405c407780ee02e2038c07101710a0e18580b884eb0fac05c426b879a02e2134c3c9017109661f780b884970b1c05c42498eda02e2123c4cd017102ae05580b880f701ec05c41bb837602e2116c30d0171048e09180b884470cfc05c421f961e02e2108d195017108361d380b883b30a6405c4103820602e20e6c247017106960d280b883973b0405c41b98d4602e20dac461017106ce32580b883631d7405c41aba3aa02e20d4c8530171069e46f80b8833b1d6405c419b8dea02e20ccc59f0171065e31980b8832b2c9c05c4193914602e20c3d3c5017106169e680b88307487405c417da42602e20b2c51d0171058e8c380b882c3366c05c41579b3a02e20a9d12d0171054689380b8829f43ec05c414da0ee02e20a3c5610171050e39380b8826f158c05c41358e5a02e2094c72b017104862ba80b8821b15cc05c40fd8ae202e2077c547017103ae19c838d195d037670d915704cd036e24285d301f9031605c85430bb606d2059c0b90a5e149429585310aea15b41858145016648ec06280d30dfa190c06d40c581720d4c298852f0a5614942ba830b028a1c041ac86ff04c609a482b84e2816702e40628525030a061c022852b0a6214bc2ba830b028a15b437e80af033203740598813264e055a06ec0b90a4a14c4297852b0aea0c2c0a286fd0e6202e4292852b0a6214bc2ba830b030a05142b680b900e2034c01a8117109e0f8a06dc117162a30b2062c35320da02ce05c86fd0a5614942ba85310a5e0c2c0a28730802323e413d8900800302e42a38377030a02e405980c506ee084c0008399212a242a000c0b900e2043419b864b0022031488680010dca04d405c85eb00e21d340758008816702e4038810d066e192c00880c5221a0ddc944800106ae1bf41a983fb01660bcc05b86e500122bec09040c5817201c44288136802302e41bb8547030a))) (q (q (ReplayFast.packedGroup 6 0x113c7f78a791195007600e806f0083013c989401d800e0a9c10e80ad1df9001e8a4804100a24dcc0038efc801b009408981c4800f01640289373000e01040428079001a408c04d801d010d026e00b81b6803b003481183f922924d1c96088d5003a03aa043d023004e45240c18565189e353c0c78081049e045c67740798e9a014402c81c1055e0f8202cc04100a201648a493731df9016602893730082021402c83f7013501661e1814700a2001c19a833700b2137c14c8aa9025901660288337066a4dcc0038041010a4524147821d0136005c05c8399037e1c7c2ca807880a30214020805922920f9c06c821d00a2005c0ac80eb010e0e54051801d01420b0c03a80cd0432423a050d1490cbe099c1319057022900761f380d9043a005c0a39149051e061c0c1821f09be0b0c10a85330092119c32e822b0039021e013914907ce03640a3828f010e061c1cb924f09be040a043c0d1010d01e68a480790142137414e82f90ba20b0a050c52d0142086a03cc14700f2137c09e856481b300140484051810a010402c814722920a3c94d821d0076026c06c80e100f2137c14c853308ce014408f833681b3087400b803b22920a3c2f4871f09ba113c23280250b920364170821a81c302e41978165066902e600d83990291026e10e8017073603aa02cd14923a63bbc6cb80370236016426b838d0672336a020c5df0c0216ec0208097802e180a020c0850ef645240204085a3060212043c37903e5021604d846f012e2a5c8a4886320060214440818f033a06dc17b8011010e0204648409b813609e40c280b9141e118c00b8863079605ec8a48159051e400c122865d045603841fb8267028e14cc76f84df0caa4d1a070c18f0eb624b205cd14910c616142e390930586400c128807904ce09e400b839b004e061c1bc409ba292218c77e81590bca026c2c385c7200602e4042818f033a082c09a8335066e199474880bb802202d413d83028173179400b865a81371e1481140978b7e0bc2046c085031d021e0438271040a22ea043c0bb012d02161449003110219ec0eb407d84760cda039c073274a00bc0fd81fd196901ce0398c89005e081475c407380e6331c0fc8cac80e707dc97a4071888202e200cc28f00e641fc0128019089e49d2032c43d0965016615484d719e63c740f28ee6809f009c1e1404d851e043201cc589259d009e0548027033a180c013819d010e013401c832906560bfc106814701de055c1b6815501ca01c41d88058809b03dc1f04039804e0674043817901ee009c01c85e1033a021c0388481023100e6013819d0bfa16ec0438177024e088408c4027804e067401c802706da01c4077819d011a34940ab809b07c2059c0b687ad02ca01f40a3804d0d5a0e54042404d841a0674076812700c9009e070804f004e0ca411183e1036a01340b4842b09dd038607980e102e2009c10680c306520cac7ed876900e236c41e340f3804e0cac106896a81c3009c0b483e0809f01f40a3819d051e0bfc073804f02e2049407080c301d6137c8118533031e093c232814081c30834013832b009e05c4363828f01ce051c17f819d0ec6126c54b84630206137c0c78189049e25ac1b08cf0809f009c14781cb0766039c17f832b041a06747ed80e1031e093c4b58cf1009e3eaa070c76302c1009e0b2817702f201f410681470d8e055c0aa807101ee42f40bf80e1004d013602688e507c901f6292807d01cd037e368877c81af0ac452140d5802e031a058c0b109ee26a2059c28f01cd02c601b8099802e088a034c0690131027e2818223006d024e1698180811f12cc00bc021002d01f61a680b2802f01f40a2808f0126452400b80a104cd005e09981452046005c3074093811e02c404980c30d32048a047c0b10126023c0618699028a02c40498343011f023c03e814501de027c299814707ed027e0a2803a811f023c06f85270a4202c4049807d028a067409082750d32030c8a483f704ce4d1c03a81a30f01023e03e809301620354079819d0266035c04780cd21be1e8404f839904ca0b8c09f408f81aa01f404980b101e6035c099814504ce159404780c281e7051434786590e9e030a06ac093026609b2058c133028a06d2049c19d028a024203ec19d02660024248800f0126035405881a1129201f44c140d5826606740b78008812704cc00780ef033a00240a280f3122a24840b1891b026a00d40ab836d07c2024c1dc8917008a0bec1c9865312320a144078037028e03fc08181b51246216c06a8e5682c703cc4908915026606740048ee3108e1d2c1d740f38266003c05881d901e6058c0ce814506f1058e099800f016207640ce8009238a401405a87b3118903ce0798163238a40143d98133033a0024317859881e7058c0588133033a00240c680bf817e03ca0ecc49112920a7c4c141c780a608720ddcf071e5207ac66141b98a06353a030c0cb00c1046e08d8339055106de09a869e834b04d40d241ad91de04320d3c0b9045e03ea0d1c0450131067607281350785066e07781b8831b0e444c189b103420c8481a89a882eb054c0cd892102ea00240c68491033a0c5c0d680e6833b054c0cd892102ea00240c681ad0922068407381bb0521066e0a9817500120634248821f033600dc27c89a882a7054c007418d892206740078153031a) (ReplayFast.packedGroup 6 0x376a012c01918de013c01f801f1c0608d46ed81ed1bc1006603f826d003e380c00e8dfd00fe006406191fd0de63832011c01d011e37f200fc01d1bfa005c0328de118de00746fe801703ee07ac6e980471bb5007624880c6803331bc19c80ef0396006470785e90de64574706401988621bb4701401588ae00da009caa906e61bfc14785930516047c11d846d0d4d00360068015000e03ec6e78012802b400c006819d04a602ea006c0070b1200e407d823707b600340468013851e01ec8ab81cf0ed100360038589046e202c01c80fb015a0f6c77e870720720142003c0130052001c153807107b603ec2dc800d0086013c0c780150c9a23a48578031066a006477f8cb91eca0794398802d10161c1c81c401987364c740254015809e241c006818f0086260c0038013032624840d0855f0aa61ecc8028ffd273e4b4c5698023006d004e0068603000e00a4021800d01f6030c2378471002600640834013818603ec0c28244801b00340038029002e03ec02780430026015406a86930bb601c4058874d152e0102009c01701f60f4c038400d802e0a3c0a78029000e005c07d85f700e216e400f846b00c2009406583db0162010c027828f01ce031c36e868d0286184c006936f06aa0d441a5804904c2015c0a48879002600548d3803700da079400e405781f6456c11f8059006d012608c81db0215010e1478049054e053c02181350329010e0278057009200a400382a700e20f6c021819502d601c409488e926de016c03885b90bfa163c857919d02b6000c02e887301050176001825b02520bd414b81af020a03a406f866b090a235406b83fd18d1016e09d825722260f8202bc2ff0093010c02481470c0604d40be4049809e057c0b540438052001c06180fb08de11c41538017008629f40c78079020d010e014800701f60a9c00b804f0086063c1b5824f01a603d2021c029000e03ec1538100808301240088081016a089c0b980bd090a3252018c05700620a9c01480070086010402d81d303a201ac8578047158e0f6443a806f00ba063a037c1f7040202f40978eb280d703e4114807280bb011c5638875005e07ec96c8f2a80b70e6477e811904de09942dd85dd0229010e01482a700ba22a40698057009e001c22a839b008601ac0f7806c808706ec02d804280bb00a400382a700ba42bc2dc807080873ca40218f2a80bb034c02b8029000e0a9c22a839b076a016c0c781df040e188406d8f5280af00a400382a7009e0174035806f01a60a9c0278029000e00c402e83b700d601bc02b825f037a0a1c1cc825d06e60d6a037c18f00de01f445486211966011c45f407d890a19cc658406f997207d410181e9192a33bc0238ca480d70c8c18f89fe80bb00a400382a7198a23a46658cad0ce6063a02bcefd1a320462018c04f023a0a9c01480070062015c025818f0502260c02082c103be0174454804704ed01763398225029618ec7c892ef201a418202bc2a70052001c22a8cad1e523cac02d80410087036c7984041854e001c01488e88063013c08e82a70052001c1cd8cad1e523cac0188f311f9e44848688efc8063016c22a80da805300840278057005201040488031008645ac01b92e30272001c02e805922da1a6c23b822c80bb00c402780570122010c003843e809b1d349ab404380ae07540214031809e00a40038031031e4b8c0488057087e034c1168477041100c602781d500ae00c40268029009e01040038809233a4b8c01b813900b306e4060404d809e075402b828f0b6a06b2021c5f70bf2016200ad1a703c200546a984891e2901060a3804f00ae0132014c05d0086001c027804100ae024411a808925560f64133806b022202cc01b806f00fa00a2037c267006e01bc03ec15d0dcd01be078824280db3be42428efe80bb001c0278057008210fc02780908083015c0ea804080af0a9c048404180ae010402e8267077e17841cc809480bb0a3c404847d119614a40cc80fd0d26180a02bc28f0b6a23bc23e8809250601b41338057235203f202bc5f90189010608880c4807b0fb40864031839a232a00eccb109a632f200cc3c1031d001e003804110c600f400c8031003a021a018c5df085a2b1c0a84019807a001c1538019085a032200cc03d000e01041ec801f07e217b400c401f851e009422783088033001c02083d9007a0a9c00f922904aa006200fc00700ba06740208863003a4a6c19a8337050e00c41ec803d032e1b0c1ed8469019617a41fa8057003e130416b81370c5a052440a835101a2029202bc19d00fa4a6a020c007007a053415381cc807b007400382a708aa010401e8667033a01bc217880903320bfc02f807b124a015c1de81e703f23bda037c03d00de010405b8007054e08741ec84770d360444426810e807b001c1538041003a0214153842f007a013c167406f804e026c037928280bb0a9c0db81350bca077402e409b8082007400382a7043a11dc0d28087854e02160cc807b011901e613e80b480b30a3c02c4041800e10b42ef82a7051e010402cc0251fde18942fe4041885a0a9c2da88ef033100c60cf8645281d0076020800700b200c400e40518e6209ca018c80b00620b42020c00700b20a9c02883f500820872028c007054e014414780250b8206b2028c28f00a10166153828f0bbe10b42dd802500a3)) (q (ReplayFast.packedGroup 5 0x140c00c400b828e00da002c147015200340088147006e002c957800b000a00440c792151202211c3a5858c801700440a38037001606841f64011828e00dc09b850311ed002e27b8908800b051c0e140038006005400c40038dc2009c09d80031bbe37ec006818f0cf619cc33c8e011c0e451c0054003804e04ec3708ddf0032005c00882a7000638040c786770ce200140058e0702524c9a001c43d000500460808018801b00740d4801d033a03bc00680110122008c009821312a6005c0e3801f212e01c2011c3730162003400880e3033a02440048017066e0edc0408cc480270034077939b0025007e00b81c700a601c4183914900ea051c2cd80fc802706740088091001a005c0e39097019e069c0494011833600dc0ce809d001b026400e818b002e067401b80d5000e16242c88023001a1a3406e801125c6075490687cb019100460588017002200bc00f81fb033a02d42818131120100460ce85030021003600b801d0316001c2c48023002600341fb80fa80471e2c55481c4802700840ce92e302724afc01b801d031602c400b80070b1216446a5805f00464de400881f503f2078408480b51bce375c6fb8d1f04f6089c19a833705ca455c24383ed00263eea011c021033a4afc04880b1002e4514921842f046a00bc492893d090e3be40f38f42803f32cc65884851971007601080d10162005c0ce80c7026a050c00e868d0d26007c0119367004a06c400480bf1a5e34cc69880e3055610d42168c49025e34aa012c025002e031c09a80b101a20074346801f00464d9c1c88143033a051c01b80290012481c80287b30b32189c1f64029802e031c09a80b101a20074346801f009a008a012c017018e02c4068801d0d1a007c0118693005206c447781d52306122c155820118fd007e00b80c7003a1a4c346813501a202c40ce80ef021a051c01b801f004a00ac6b18d67076e12141b980331ac20584477842d2711007e00b80c7026a06749b39357003e07fa015c14701a202c400b819d004a358c6b38d5f090a0cdc6b08033057e4eb2014c19d0646002200ec01d033a002400b809e803f005c0638135034203bc01e401d802e031c09a81cd01a202c40ce81b1028e00dc00e801f0c6e4d5c12c80251ac635946b38271090a1bbc6b082cf01160032012c19d0371008e71e8d290912390200fc0170d3600768a780068033009c0b54005800a380c00e8dfd00320a9c04b4005803a37f400c82a7071a0d7c19c8def1bea31bc0158005011500660128d8b003231bc00f8e03003a37f401184391bde1be46f6804f00121fcc3df90c9086637d42e685030dda0ea4707806722e6) (q (ReplayFast.packedGroup 4 0x210c40e80068013003401080010006063c002800f02ae00d405389171242083c18c40058006000401380090a1a001409489b8800b00140d540018006000402783030011001e006818f0c9a17cc33e40018026000400c8385002100060068003031e003c0058001016a29844d44001801a002c00389750dfa000c11880090642063c12389230342123c0008950802700341c740019d220002003c00d0016005c1bf800304620024190818f000e02d413f845b0f6e20740ba81c90d01001e0058015006e000c11880090026001a00cc00b1371005e006800304620024009800f031e187405a800b002a00dc003c00712450056001823101390046006800304620024190818f052a003a005c231000608e2003c00d06ee0584057812b008a06cc44c828d022e034c034825a80070014006800307420a3c0cc81210e6200541c34003800a06640018367006d000e14780070006002c4c2801b058a2402005c00b002200da005c01905fe0402003c2a701cd000e0018191009e001c48082c51309001e002819880071d340278005000602ac0054003800a00341478007054e039c07e80030e61001e002828f0076002c1f08157000601140038533217a0732003c4bb000d000e0e18002802b01dc0724013834246d2005c3031201001600580050023) (ReplayFast.packedGroup 0 0x280030002009c0314005801a0024001800f000a063c30c8153201e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30323 : (runProg 6 (evenMask 217) (s30323,get4 s30323 0) p30323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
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
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h44 h60 h63 h64 h72 h78 h80 h88 h103 h106 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s30323 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z1006 20),(R Z5005 u106 106),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1818,Z6560,Z1818,Z1818⟩,⟨(R (R Z2678 u84 84) u124 124),Z7386,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u20 Z161 20),(R (R Z4044 u8 8) u72 72),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1219 20),(R Z5543 u103 103),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1976,(R Z6791 u80 80),Z1976,Z1976⟩,⟨(R Z2864 u64 64),(R (R Z7485 u64 64) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z512,(R (R Z4740 u8 8) u72 72),Z512,Z512⟩,⟨Z1416,(R Z5798 u106 106),Z1416,Z1416⟩,⟨(R u44 Z2251 44),(R Z6935 u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7575 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z4850 u8 8) u72 72),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1555 29),Z6260,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2498 49),Z7167,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3498,Z7709,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1096,Z5047,Z1096,Z1096⟩,⟨Z1834,Z6656,Z1834,Z1834⟩,⟨Z2757,(R Z7407 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z233 65),Z4356,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1335,Z5598,Z1335,Z1335⟩,⟨(R Z2053 u8 8),Z6812,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z2892 u88 88),(R Z7502 u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z545,(R (R (R Z4776 u8 8) u72 72) u103 103),Z545,Z545⟩,⟨(R u60 Z1432 60),Z5980,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2314 109),Z7066,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7625,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z783,(R (R Z4870 u8 8) u72 72),Z783,Z783⟩,⟨Z1606,(R (R Z6348 u64 64) u80 80),Z1606,Z1606⟩,⟨(R u113 Z2521 113),Z7213,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3572,Z7742,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1142 u88 88),Z5283,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1866 u108 108),(R Z6708 u64 64),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2783,(R (R Z7430 u80 80) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R Z321 u8 8),Z4518,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1358,Z5667,Z1358,Z1358⟩,⟨(R Z2133 u106 106),Z6829,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2990,Z7520,Z2990,Z2990⟩⟩,⟨⟨Z565,(R (R Z4809 u8 8) u72 72),Z565,Z565⟩,⟨(R u29 Z1474 29),Z6060,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),Z7086,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3323,(R Z7652 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4894 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6416,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z7309,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3633,Z7785,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4010 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1193,(R Z5465 u103 103),Z1193,Z1193⟩,⟨Z1948,Z6769,Z1948,Z1948⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7456 u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4624 u103 103) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,Z5757,Z1393,Z1393⟩,⟨Z2231,Z6850,Z2231,Z2231⟩,⟨(R (R Z3048 u124 124) u127 127),Z7552,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u44 Z583 44),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u29 Z1504 29),Z6160,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),(R Z7109 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3385,(R Z7682 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u20 Z990 20),Z4967,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1761,(R Z6488 u88 88),Z1761,Z1761⟩,⟨(R u113 Z2605 113),(R (R Z7342 u64 64) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3688,Z7840,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3810,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1011 20),Z5024,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1822,Z6580,Z1822,Z1822⟩,⟨(R u113 Z2708 113),(R Z7394 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4074,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u93 Z1286 93),Z5547,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1987,Z6795,Z1987,Z1987⟩,⟨Z2868,(R Z7489 u88 88),Z2868,Z2868⟩⟩,⟨⟨Z519,(R (R (R Z4744 u8 8) u72 72) u106 106),Z519,Z519⟩,⟨(R u60 Z1420 60),(R (R Z5819 u103 103) u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6950,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7580,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4854 u8 8) u72 72),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1565 29),(R Z6292 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),Z7174,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3512,Z7721,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨Z1109,Z5217,Z1109,Z1109⟩,⟨(R u44 Z1838 44),(R Z6672 u64 64),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2769,(R (R Z7411 u80 80) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4378,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1343,Z5608,Z1343,Z1343⟩,⟨Z2067,Z6816,Z2067,Z2067⟩,⟨(R u113 Z2928 113),(R Z7507 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z550,(R (R Z4780 u8 8) u72 72),Z550,Z550⟩,⟨Z1445,Z5996,Z1445,Z1445⟩,⟨(R u109 Z2319 109),(R (R Z7070 u80 80) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3305,(R Z7634 u88 88),Z3305,Z3305⟩⟩,⟨⟨(R Z802 u8 8),(R (R (R (R Z4876 u8 8) u72 72) u103 103) u106 106),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1629 u64 64),Z6364,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2525 49),Z7245,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3591,Z7755,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3946 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1147 u88 88),(R Z5294 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1870 u108 108),(R Z6733 u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2787,(R Z7438 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z343,Z4546,Z343,Z343⟩,⟨Z1369,(R Z5691 u106 106),Z1369,Z1369⟩,⟨(R u44 Z2150 44),Z6834,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7531,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z571,(R (R Z4815 u8 8) u72 72),Z571,Z571⟩,⟨(R u93 Z1485 93),Z6088,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),Z7091,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3337,(R (R Z7659 u64 64) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z934,(R Z4929 u103 103),Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6436,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,Z7314,Z2574,Z2574⟩,⟨Z3641,Z7794,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4016 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1198 u88 88),Z5469,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1956,Z6774,Z1956,Z1956⟩,⟨Z2841,(R Z7462 u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z481 u14 14),(R Z4666 u106 106),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1401,(R Z5763 u103 103),Z1401,Z1401⟩,⟨(R Z2236 u108 108),Z6858,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 Z3054 60),(R Z7556 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z594,(R (R Z4834 u8 8) u72 72),Z594,Z594⟩,⟨(R u93 Z1527 93),(R Z6188 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u44 Z2453 44),(R (R Z7117 u64 64) u88 88),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3413,(R (R Z7687 u64 64) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u20 Z994 20),Z4975,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1786,Z6504,Z1786,Z1786⟩,⟨(R u113 Z2615 113),Z7350,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3696,(R Z7848 u64 64),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1065,(R Z5032 u103 103),Z1065,Z1065⟩,⟨(R u44 Z1826 44),Z6596,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2726 113),(R Z7398 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4202,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1304,(R Z5560 u103 103),Z1304,Z1304⟩,⟨Z2030,Z6800,Z2030,Z2030⟩,⟨Z2874,Z7493,Z2874,Z2874⟩⟩,⟨⟨Z534,(R (R Z4749 u8 8) u72 72),Z534,Z534⟩,⟨(R u20 Z1424 20),(R Z5838 u106 106),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z6973 u88 88),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3196,Z7591,Z3196,Z3196⟩⟩,⟨⟨Z748,(R (R (R Z4860 u8 8) u72 72) u103 103),Z748,Z748⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6312 u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2512 113),(R Z7191 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3531,(R Z7729 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1117,Z5245,Z1117,Z1117⟩,⟨Z1850,Z6681,Z1850,Z1850⟩,⟨Z2773,(R Z7420 u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u78 Z282 78),Z4426,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1348,Z5613,Z1348,Z1348⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6820 u88 88),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2942,(R (R Z7511 u64 64) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z556,(R (R Z4801 u8 8) u72 72),Z556,Z556⟩,⟨(R Z1462 u124 124),Z6016,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2325 109),(R Z7077 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7639 u88 88),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1639,Z6384,Z1639,Z1639⟩,⟨(R u49 Z2531 49),(R Z7293 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3613,Z7761,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3983 u8 8) u72 72),Z87,Z87⟩,⟨Z1158,Z5425,Z1158,Z1158⟩,⟨(R u109 Z1906 109),Z6742,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2797,(R Z7444 u80 80),Z2797,Z2797⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4566,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1382,Z5712,Z1382,Z1382⟩,⟨Z2189,(R Z6838 u64 64),Z2189,Z2189⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7536,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u44 Z575 44),(R (R (R Z4819 u8 8) u72 72) u106 106),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1490 93),Z6120,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2384 45),(R Z7095 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3352,(R Z7673 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z979,Z4933,Z979,Z979⟩,⟨Z1734,(R Z6452 u88 88),Z1734,Z1734⟩,⟨(R u49 Z2586 49),Z7318,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3647,(R Z7807 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4024 u8 8) u72 72) u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1203,(R Z5492 u106 106),Z1203,Z1203⟩,⟨Z1963,(R Z6779 u80 80),Z1963,Z1963⟩,⟨Z2847,(R Z7476 u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z486 78),Z4680,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1408,(R Z5769 u106 106),Z1408,Z1408⟩,⟨(R Z2240 u108 108),Z6871,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z7565 u64 64),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4840 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),Z6216,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2482 u108 108),Z7128,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3427,(R Z7696 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u20 Z998 20),Z4985,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1799,Z6524,Z1799,Z1799⟩,⟨(R u60 Z2645 60),Z7362,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),(R Z5040 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,Z6616,Z1830,Z1830⟩,⟨Z2748,(R Z7402 u80 80),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z221 65),Z4246,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1329,Z5573,Z1329,Z1329⟩,⟨Z2038,(R Z6806 u88 88),Z2038,Z2038⟩,⟨Z2883,Z7498,Z2883,Z2883⟩⟩,⟨⟨Z541,(R (R Z4772 u8 8) u72 72),Z541,Z541⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5848 u106 106),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2298 45),Z7039,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3208,Z7608,Z3208,Z3208⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4864 u8 8) u72 72),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),(R Z6332 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),Z7207,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3563,Z7735,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1127,Z5263,Z1127,Z1127⟩,⟨Z1857,Z6696,Z1857,Z1857⟩,⟨Z2778,(R (R Z7424 u80 80) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R Z296 u72 72),Z4494,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1354,(R Z5656 u106 106),Z1354,Z1354⟩,⟨(R u45 Z2084 45),(R Z6825 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2959 60),Z7516,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z560,(R (R (R Z4805 u8 8) u72 72) u103 103),Z560,Z560⟩,⟨(R u29 Z1468 29),Z6032,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),Z7082,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3318,(R Z7644 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z883,(R (R (R Z4887 u8 8) u72 72) u106 106),Z883,Z883⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6400 u64 64),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),(R Z7303 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3618,Z7774,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3998 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1172,Z5441,Z1172,Z1172⟩,⟨Z1937,Z6753,Z1937,Z1937⟩,⟨Z2820,(R Z7451 u80 80),Z2820,Z2820⟩⟩,⟨⟨(R u1 Z420 1),Z4584,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1388,(R Z5733 u106 106),Z1388,Z1388⟩,⟨Z2209,Z6843,Z2209,Z2209⟩,⟨Z3041,Z7542,Z3041,Z3041⟩⟩,⟨⟨Z579,(R (R Z4824 u8 8) u72 72),Z579,Z579⟩,⟨(R u93 Z1497 93),Z6136,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),Z7103,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3375,(R (R Z7677 u64 64) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z984 u84 84),(R Z4959 u106 106),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1750,(R Z6472 u88 88),Z1750,Z1750⟩,⟨(R u49 Z2591 49),Z7330,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3675,Z7834,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4032 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1210,(R Z5524 u103 103),Z1210,Z1210⟩,⟨Z1971,(R Z6783 u80 80),Z1971,Z1971⟩,⟨Z2856,(R Z7480 u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u78 Z497 78),(R (R Z4736 u8 8) u72 72),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1412,Z5779,Z1412,Z1412⟩,⟨(R u44 Z2246 44),(R Z6882 u64 64),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z7569 u88 88),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4844 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1535 93),Z6244,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7143,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3465,Z7702,Z3465,Z3465⟩⟩,⟨⟨(R u20 Z1002 20),Z4998,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1813 u103 103),Z6540,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2666,Z7373,Z2666,Z2666⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1007 20),Z5006,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1819,Z6564,Z1819,Z1819⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7387 u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z163 u8 8),Z4062,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1254,(R Z5544 u106 106),Z1254,Z1254⟩,⟨Z1978,(R (R Z6792 u64 64) u80 80),Z1978,Z1978⟩,⟨(R Z2865 u64 64),(R Z7486 u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z513,(R (R Z4741 u8 8) u72 72),Z513,Z513⟩,⟨(R u60 Z1417 60),(R Z5800 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 (R u44 Z2252 44) 60),(R Z6938 u80 80),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3158,(R Z7576 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R (R Z4851 u8 8) u72 72) u103 103),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u29 Z1556 29),Z6272,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),(R Z7169 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3501,(R Z7711 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1098,Z5049,Z1098,Z1098⟩,⟨(R u44 Z1835 44),Z6660,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2762,(R Z7408 u80 80),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z239 65),Z4362,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1336,(R Z5601 u106 106),Z1336,Z1336⟩,⟨(R Z2054 u8 8),Z6813,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u49 Z2895 49),(R Z7503 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z546,(R (R (R Z4777 u8 8) u72 72) u106 106),Z546,Z546⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z5984 u88 88),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2315 109),(R Z7067 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7629 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z784,(R (R Z4871 u8 8) u72 72),Z784,Z784⟩,⟨Z1620,Z6352,Z1620,Z1620⟩,⟨Z2522,(R Z7227 u88 88),Z2522,Z2522⟩,⟨Z3574,Z7743,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1143 u88 88),(R Z5286 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1867,(R Z6712 u64 64),Z1867,Z1867⟩,⟨Z2784,(R (R Z7431 u80 80) u88 88),Z2784,Z2784⟩⟩,⟨⟨(R Z323 u8 8),(R Z4526 u106 106),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1359,Z5668,Z1359,Z1359⟩,⟨(R u44 Z2138 44),Z6830,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R Z2993 u106 106) u124 124),Z7522,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z567,(R (R Z4811 u8 8) u72 72),Z567,Z567⟩,⟨(R u29 Z1477 29),Z6064,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),Z7087,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3331,(R Z7654 u88 88),Z3331,Z3331⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4896 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6420,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),Z7310,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3635,Z7789,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4012 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1195 u88 88),(R Z5466 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1951,Z6770,Z1951,Z1951⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7457 u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4628 u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1394,Z5759,Z1394,Z1394⟩,⟨Z2232,Z6851,Z2232,Z2232⟩,⟨(R Z3049 u124 124),Z7553,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u44 Z584 44),(R (R (R Z4831 u8 8) u72 72) u106 106),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u29 Z1505 29),Z6164,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),(R Z7110 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3386,(R Z7683 u88 88),Z3386,Z3386⟩⟩,⟨⟨(R u20 Z991 20),Z4970,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1762 u106 106),(R (R Z6492 u64 64) u88 88),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2612 113),Z7344,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3689,(R Z7841 u64 64),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3811,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1013 20),(R (R Z5029 u103 103) u106 106),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R u44 Z1823 44),Z6584,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2713 113),Z7395,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4078,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u93 Z1287 93),Z5549,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1996,Z6796,Z1996,Z1996⟩,⟨Z2869,Z7490,Z2869,Z2869⟩⟩,⟨⟨Z522,(R (R Z4745 u8 8) u72 72),Z522,Z522⟩,⟨(R u20 Z1421 20),(R (R Z5821 u103 103) u106 106),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u44 Z2257 44),Z6951,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7582,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z724,(R (R Z4855 u8 8) u72 72),Z724,Z724⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6296 u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2509 113),(R Z7187 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3524,Z7723,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,(R Z5227 u103 103),Z1111,Z1111⟩,⟨Z1845,Z6673,Z1845,Z1845⟩,⟨Z2770,(R Z7412 u80 80),Z2770,Z2770⟩⟩,⟨⟨(R Z270 u8 8),Z4386,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1344,(R Z5609 u103 103),Z1344,Z1344⟩,⟨Z2068,(R Z6817 u64 64),Z2068,Z2068⟩,⟨(R u113 Z2933 113),(R Z7508 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z551,(R (R Z4782 u8 8) u72 72),Z551,Z551⟩,⟨Z1451,Z6000,Z1451,Z1451⟩,⟨(R u109 Z2320 109),(R Z7072 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3306,(R Z7635 u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1630 u64 64),Z6368,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2527 49),(R Z7247 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3593,Z7756,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3974 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,(R Z5296 u106 106),Z1148,Z1148⟩,⟨Z1871,Z6734,Z1871,Z1871⟩,⟨(R u63 Z2789 63),(R Z7441 u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z347 u72 72),Z4556,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1370,Z5694,Z1370,Z1370⟩,⟨(R u44 Z2151 44),Z6835,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7533,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u44 Z572 44),(R (R Z4816 u8 8) u72 72),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u93 Z1486 93),Z6092,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7092,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3339,(R Z7661 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z936,(R Z4930 u106 106),Z936,Z936⟩,⟨Z1712,Z6440,Z1712,Z1712⟩,⟨Z2575,Z7315,Z2575,Z2575⟩,⟨Z3642,Z7803,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1199 u88 88),Z5471,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1957,Z6775,Z1957,Z1957⟩,⟨Z2843,(R Z7463 u80 80),Z2843,Z2843⟩⟩,⟨⟨(R Z482 u14 14),(R Z4668 u106 106),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1404,(R Z5764 u103 103),Z1404,Z1404⟩,⟨(R Z2237 u108 108),(R Z6862 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z7559,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨Z599,(R (R Z4836 u8 8) u72 72),Z599,Z599⟩,⟨(R u93 Z1528 93),Z6200,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2459 u64 64),Z7122,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3417,Z7688,Z3417,Z3417⟩⟩,⟨⟨(R u20 Z995 20),Z4979,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1787,Z6512,Z1787,Z1787⟩,⟨(R u113 Z2616 113),Z7351,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3719,(R Z7851 u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),(R Z5034 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1827 44),(R Z6600 u64 64),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2731,(R (R Z7399 u80 80) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4206,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1307,(R Z5562 u103 103),Z1307,Z1307⟩,⟨Z2031,Z6801,Z2031,Z2031⟩,⟨Z2877,Z7495,Z2877,Z2877⟩⟩,⟨⟨Z536,(R (R Z4769 u8 8) u72 72),Z536,Z536⟩,⟨Z1425,(R Z5839 u106 106),Z1425,Z1425⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6987,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3197,Z7599,Z3197,Z3197⟩⟩,⟨⟨Z750,(R (R (R Z4861 u8 8) u72 72) u106 106),Z750,Z750⟩,⟨(R u93 Z1580 93),(R Z6316 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2513 113),(R Z7200 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3540,Z7730,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1119,(R Z5250 u103 103),Z1119,Z1119⟩,⟨Z1851,Z6684,Z1851,Z1851⟩,⟨Z2774,(R Z7421 u80 80),Z2774,Z2774⟩⟩,⟨⟨(R u78 Z290 78),Z4450,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1349,Z5615,Z1349,Z1349⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z6821 u88 88),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2946,Z7512,Z2946,Z2946⟩⟩,⟨⟨Z557,(R (R Z4802 u8 8) u72 72),Z557,Z557⟩,⟨(R (R Z1463 u84 84) u124 124),Z6020,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7078 u80 80),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7640 u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4883 u8 8) u72 72) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1645,Z6388,Z1645,Z1645⟩,⟨(R u49 Z2532 49),(R (R Z7295 u80 80) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3614,(R Z7762 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3990 u8 8) u72 72),Z88,Z88⟩,⟨Z1161,Z5433,Z1161,Z1161⟩,⟨(R Z1920 u103 103),Z6748,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2807 63),(R Z7445 u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4568,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1383,Z5715,Z1383,Z1383⟩,⟨(R u44 Z2197 44),Z6839,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7537,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z576,(R (R Z4820 u8 8) u72 72),Z576,Z576⟩,⟨(R u93 Z1492 93),(R Z6124 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7098,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3359,(R Z7674 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z980,Z4935,Z980,Z980⟩,⟨Z1735,(R Z6456 u88 88),Z1735,Z1735⟩,⟨(R u49 Z2587 49),(R Z7319 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3649,Z7808,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4025 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1205,Z5501,Z1205,Z1205⟩,⟨Z1966,(R Z6780 u80 80),Z1966,Z1966⟩,⟨Z2850,(R Z7477 u80 80),Z2850,Z2850⟩⟩,⟨⟨Z488,Z4686,Z488,Z488⟩,⟨Z1409,(R Z5770 u106 106),Z1409,Z1409⟩,⟨Z2241,Z6872,Z2241,Z2241⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z7566 u64 64),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R Z4841 u8 8) u72 72) u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6220,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7131,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3460,Z7697,Z3460,Z3460⟩⟩,⟨⟨(R u20 Z999 20),Z4987,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1800,Z6528,Z1800,Z1800⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7364,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),Z5042,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,Z6620,Z1831,Z1831⟩,⟨Z2749,(R Z7403 u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z226 65),Z4318,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1330,Z5587,Z1330,Z1330⟩,⟨Z2044,Z6807,Z2044,Z2044⟩,⟨(R Z2889 u88 88),Z7499,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z542,(R (R Z4773 u8 8) u72 72),Z542,Z542⟩,⟨(R u60 Z1429 60),Z5956,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2305 45),Z7054,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3209,Z7618,Z3209,Z3209⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z4866 u8 8) u72 72),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1591 93),(R Z6336 u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2517 113),Z7209,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3564,Z7736,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1128,Z5268,Z1128,Z1128⟩,⟨Z1860,(R Z6700 u64 64),Z1860,Z1860⟩,⟨Z2780,(R (R Z7425 u80 80) u88 88),Z2780,Z2780⟩⟩,⟨⟨Z300,Z4498,Z300,Z300⟩,⟨Z1355,Z5658,Z1355,Z1355⟩,⟨(R u109 Z2121 109),(R Z6826 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2962 60),Z7517,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z561,(R (R (R Z4806 u8 8) u72 72) u106 106),Z561,Z561⟩,⟨(R u29 Z1469 29),Z6036,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2332 45),(R Z7083 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3319,(R Z7646 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4889 u8 8) u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6404 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R Z7305 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3619,Z7782,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4002 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1186,(R Z5457 u106 106),Z1186,Z1186⟩,⟨Z1940,(R Z6763 u64 64),Z1940,Z1940⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7452 u64 64) u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4592 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R Z5736 u106 106),Z1390,Z1390⟩,⟨Z2215,Z6846,Z2215,Z2215⟩,⟨Z3045,Z7543,Z3045,Z3045⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4827 u8 8) u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6140,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z7105,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3376,(R Z7678 u88 88),Z3376,Z3376⟩⟩,⟨⟨(R Z985 u84 84),Z4960,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1751,(R Z6476 u88 88),Z1751,Z1751⟩,⟨(R u113 Z2602 113),(R Z7331 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3677,Z7835,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4034 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1212 20),Z5526,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1972,(R Z6784 u80 80),Z1972,Z1972⟩,⟨Z2859,(R Z7481 u80 80),Z2859,Z2859⟩⟩,⟨⟨Z499,(R (R Z4737 u8 8) u72 72),Z499,Z499⟩,⟨Z1413,Z5781,Z1413,Z1413⟩,⟨(R u44 Z2247 44),(R Z6883 u64 64),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7570 u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4845 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z6248 u88 88),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7148,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3471,Z7703,Z3471,Z3471⟩⟩,⟨⟨(R u20 Z1003 20),Z5002,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1814 u103 103),Z6548,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2675 u124 124),Z7375,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1008 20),Z5015,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u44 Z1820 44),(R Z6568 u64 64),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7390,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z176,Z4066,Z176,Z176⟩,⟨(R u29 Z1255 29),Z5545,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1983,Z6793,Z1983,Z1983⟩,⟨(R Z2866 u64 64),(R (R Z7487 u64 64) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z517,(R (R Z4742 u8 8) u72 72),Z517,Z517⟩,⟨(R u20 Z1418 20),Z5802,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z6944 u80 80),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7577 u64 64) u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R (R Z4852 u8 8) u72 72) u106 106),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6280,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2506 113),Z7170,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3503,Z7719,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z5052,Z1107,Z1107⟩,⟨(R u44 Z1836 44),Z6664,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2763,(R Z7409 u80 80),Z2763,Z2763⟩⟩,⟨⟨(R Z244 u77 77),Z4370,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1337,Z5603,Z1337,Z1337⟩,⟨(R Z2055 u8 8),Z6814,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u113 Z2921 113),(R Z7504 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z547,(R (R Z4778 u8 8) u72 72),Z547,Z547⟩,⟨Z1440,Z5988,Z1440,Z1440⟩,⟨(R u109 Z2316 109),(R Z7068 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7631 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z787,(R (R Z4872 u8 8) u72 72),Z787,Z787⟩,⟨Z1623,(R Z6353 u88 88),Z1623,Z1623⟩,⟨(R u49 Z2523 49),(R (R Z7237 u64 64) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3575,(R Z7747 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1144 u88 88),(R Z5288 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1868 u108 108),Z6718,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2785,(R (R Z7432 u80 80) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R Z325 u8 8),Z4530,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1360,Z5670,Z1360,Z1360⟩,⟨(R u44 Z2140 44),Z6831,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2994 u124 124),Z7523,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4813 u8 8) u72 72),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6072,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2358 109),Z7089,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3333,(R Z7655 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4899 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6428,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),Z7311,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3637,Z7792,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4013 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1196 u88 88),Z5467,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1953,Z6771,Z1953,Z1953⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7459 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z459,(R Z4636 u103 103),Z459,Z459⟩,⟨Z1395,(R (R Z5761 u103 103) u106 106),Z1395,Z1395⟩,⟨Z2233,(R Z6855 u64 64),Z2233,Z2233⟩,⟨(R (R Z3050 u124 124) u127 127),Z7554,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4832 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1507 29),(R Z6168 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2421 109),(R Z7112 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3388,(R (R Z7684 u64 64) u88 88),Z3388,Z3388⟩⟩,⟨⟨(R u20 Z992 20),(R Z4971 u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1763 u106 106),Z6496,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2613 113),Z7345,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3690,Z7844,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1042,(R Z5030 u103 103),Z1042,Z1042⟩,⟨Z1824,Z6588,Z1824,Z1824⟩,⟨(R u113 Z2714 113),(R Z7396 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4194,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1292 93),Z5555,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2001,Z6797,Z2001,Z2001⟩,⟨Z2871,Z7491,Z2871,Z2871⟩⟩,⟨⟨Z531,(R (R Z4746 u8 8) u72 72),Z531,Z531⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5823 u103 103),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6965,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨(R Z3183 u61 61),(R Z7587 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z729,(R (R Z4857 u8 8) u72 72),Z729,Z729⟩,⟨(R u29 Z1567 29),(R Z6300 u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),(R Z7188 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3528,Z7724,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,(R Z5240 u106 106),Z1114,Z1114⟩,⟨Z1847,Z6676,Z1847,Z1847⟩,⟨Z2771,(R Z7417 u80 80),Z2771,Z2771⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4402,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1345,(R Z5610 u106 106),Z1345,Z1345⟩,⟨Z2070,(R Z6818 u88 88),Z2070,Z2070⟩,⟨(R u113 Z2934 113),(R Z7509 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z554,(R (R Z4799 u8 8) u72 72),Z554,Z554⟩,⟨(R Z1460 u84 84),Z6008,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2322 109),(R Z7073 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3310,(R Z7637 u88 88),Z3310,Z3310⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1631 u64 64),Z6372,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2528 49),Z7259,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3594,(R Z7758 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3981 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1154,Z5308,Z1154,Z1154⟩,⟨(R u45 Z1873 45),Z6735,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2795 63),(R Z7442 u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4560 u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1380,(R Z5710 u106 106),Z1380,Z1380⟩,⟨(R u44 Z2152 44),Z6836,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2999,Z7534,Z2999,Z2999⟩⟩,⟨⟨Z573,(R (R Z4817 u8 8) u72 72),Z573,Z573⟩,⟨(R u93 Z1488 93),Z6096,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7093,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3341,(R Z7662 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u20 Z941 20),Z4931,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1723,Z6444,Z1723,Z1723⟩,⟨(R u49 Z2578 49),Z7316,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3644,Z7804,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1200,Z5477,Z1200,Z1200⟩,⟨Z1960,Z6777,Z1960,Z1960⟩,⟨Z2844,(R Z7464 u80 80),Z2844,Z2844⟩⟩,⟨⟨Z483,Z4674,Z483,Z483⟩,⟨Z1406,(R Z5766 u103 103),Z1406,Z1406⟩,⟨(R Z2238 u108 108),Z6869,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7562,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z605,(R (R Z4838 u8 8) u72 72),Z605,Z605⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6204,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨Z2469,Z7124,Z2469,Z2469⟩,⟨Z3422,Z7691,Z3422,Z3422⟩⟩,⟨⟨(R u20 Z996 20),Z4980,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1788,Z6516,Z1788,Z1788⟩,⟨(R u113 Z2617 113),(R Z7352 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),(R Z5037 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,Z6608,Z1828,Z1828⟩,⟨Z2734,(R Z7400 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z195 1),Z4210,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R Z5570 u106 106),Z1327,Z1327⟩,⟨Z2032,Z6802,Z2032,Z2032⟩,⟨Z2878,Z7496,Z2878,Z2878⟩⟩,⟨⟨Z537,(R (R Z4770 u8 8) u72 72),Z537,Z537⟩,⟨(R u60 Z1426 60),(R Z5841 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u44 Z2264 44),Z7004,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3199,Z7601,Z3199,Z3199⟩⟩,⟨⟨Z767,(R (R Z4862 u8 8) u72 72),Z767,Z767⟩,⟨(R u93 Z1581 93),(R Z6320 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),(R Z7203 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3542,(R Z7731 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1120,Z5253,Z1120,Z1120⟩,⟨Z1854,(R Z6688 u64 64),Z1854,Z1854⟩,⟨Z2775,(R (R Z7422 u64 64) u80 80),Z2775,Z2775⟩⟩,⟨⟨(R u78 Z291 78),Z4470,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1352,(R Z5633 u106 106),Z1352,Z1352⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6823 u88 88),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u60 Z2947 60),Z7513,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z558,(R (R Z4803 u8 8) u72 72),Z558,Z558⟩,⟨(R (R Z1464 u84 84) u124 124),Z6024,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2329,(R Z7080 u80 80),Z2329,Z2329⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7641 u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4884 u8 8) u72 72) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6392,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),(R Z7296 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3615,Z7770,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3991 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,(R Z5436 u106 106),Z1167,Z1167⟩,⟨Z1924,(R Z6749 u80 80),Z1924,Z1924⟩,⟨Z2810,(R Z7447 u80 80),Z2810,Z2810⟩⟩,⟨⟨Z406,Z4576,Z406,Z406⟩,⟨Z1384,(R (R Z5725 u103 103) u106 106),Z1384,Z1384⟩,⟨(R u44 Z2198 44),Z6840,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u60 Z3009 60),Z7540,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z577,(R (R Z4821 u8 8) u72 72),Z577,Z577⟩,⟨(R u93 Z1493 93),Z6128,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),Z7099,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3372,(R Z7675 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z981,Z4956,Z981,Z981⟩,⟨Z1736,(R Z6460 u88 88),Z1736,Z1736⟩,⟨(R u49 Z2589 49),(R Z7320 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3651,Z7810,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4028 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1206 20),Z5511,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1967,(R (R Z6781 u80 80) u88 88),Z1967,Z1967⟩,⟨Z2852,(R (R Z7478 u64 64) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z491 78),Z4702,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1410,(R Z5772 u106 106),Z1410,Z1410⟩,⟨(R u44 Z2243 44),(R Z6873 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u60 Z3067 60),(R Z7567 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z615 u108 108),(R (R (R Z4842 u8 8) u72 72) u106 106),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1533 93),Z6224,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7134,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3462,Z7699,Z3462,Z3462⟩⟩,⟨⟨(R u20 Z1000 20),Z4991,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1801,(R Z6532 u64 64),Z1801,Z1801⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z7369 u64 64),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1091,Z5043,Z1091,Z1091⟩,⟨(R u44 Z1832 44),Z6624,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2750,(R Z7405 u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),Z4322,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1331,Z5588,Z1331,Z1331⟩,⟨Z2051,Z6808,Z2051,Z2051⟩,⟨(R Z2890 u88 88),(R Z7500 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z543,(R (R Z4774 u8 8) u72 72),Z543,Z543⟩,⟨(R u20 Z1430 20),Z5960,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R (R u45 Z2312 45) u61 61),Z7059,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7621,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R (R Z4868 u8 8) u72 72) u103 103),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),(R Z6340 u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2518 113),Z7211,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3566,Z7738,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1131,(R Z5269 u103 103),Z1131,Z1131⟩,⟨Z1863,Z6701,Z1863,Z1863⟩,⟨Z2781,(R (R Z7426 u80 80) u88 88),Z2781,Z2781⟩⟩,⟨⟨Z315,Z4514,Z315,Z315⟩,⟨Z1356,(R Z5665 u106 106),Z1356,Z1356⟩,⟨(R u109 Z2122 109),(R Z6827 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,Z7518,Z2965,Z2965⟩⟩,⟨⟨Z562,(R (R Z4807 u8 8) u72 72),Z562,Z562⟩,⟨(R u29 Z1470 29),Z6052,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),Z7084,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3320,(R Z7649 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z908,(R (R Z4890 u8 8) u72 72),Z908,Z908⟩,⟨(R (R Z1658 u80 80) u88 88),Z6408,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z7307,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3620,Z7783,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4006 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1187,Z5459,Z1187,Z1187⟩,⟨Z1943,(R Z6764 u80 80),Z1943,Z1943⟩,⟨(R Z2835 u127 127),(R Z7453 u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4600,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1391,(R Z5753 u103 103),Z1391,Z1391⟩,⟨Z2229,(R Z6847 u64 64),Z2229,Z2229⟩,⟨(R (R Z3046 u124 124) u127 127),Z7544,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4828 u8 8) u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1501 29),Z6148,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2397 45),(R Z7106 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3378,(R Z7679 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R Z986 u84 84),Z4962,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1759 u106 106),(R Z6480 u88 88),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2603 113),(R Z7334 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3682,Z7837,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4036 u8 8) u72 72),Z139,Z139⟩,⟨(R u20 Z1214 20),Z5532,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1973,(R Z6787 u80 80),Z1973,Z1973⟩,⟨(R Z2861 u64 64),(R (R Z7482 u64 64) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4738 u8 8) u72 72),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1414,(R Z5792 u103 103),Z1414,Z1414⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6887,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7572 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4847 u8 8) u72 72),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1553,Z6252,Z1553,Z1553⟩,⟨(R u49 Z2490 49),Z7160,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3472,Z7706,Z3472,Z3472⟩⟩,⟨⟨(R u20 Z1004 20),Z5003,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1815,Z6552,Z1815,Z1815⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7376 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z1009 20),(R Z5021 u103 103),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1821,Z6572,Z1821,Z1821⟩,⟨(R u49 Z2682 49),Z7393,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z182,Z4070,Z182,Z182⟩,⟨(R u93 Z1281 93),Z5546,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1984,(R Z6794 u88 88),Z1984,Z1984⟩,⟨Z2867,(R (R Z7488 u64 64) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z518,(R (R (R Z4743 u8 8) u72 72) u103 103),Z518,Z518⟩,⟨Z1419,Z5803,Z1419,Z1419⟩,⟨(R u44 Z2255 44),Z6948,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7579,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R Z4853 u8 8) u72 72),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1564 29),Z6284,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),(R Z7173 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3506,Z7720,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R Z5215 u106 106),Z1108,Z1108⟩,⟨Z1837,Z6668,Z1837,Z1837⟩,⟨Z2764,(R (R Z7410 u64 64) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z247,Z4374,Z247,Z247⟩,⟨Z1341,Z5606,Z1341,Z1341⟩,⟨(R Z2056 u8 8),Z6815,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u113 Z2927 113),(R Z7506 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z548,(R (R Z4779 u8 8) u72 72),Z548,Z548⟩,⟨Z1442,Z5992,Z1442,Z1442⟩,⟨(R u109 Z2318 109),(R Z7069 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3304,(R Z7633 u88 88),Z3304,Z3304⟩⟩,⟨⟨Z796,(R (R Z4874 u8 8) u72 72),Z796,Z796⟩,⟨(R Z1628 u64 64),(R Z6356 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2524 49),Z7239,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3589,Z7754,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1145 u88 88),(R Z5290 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1869 u108 108),Z6725,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2786,(R (R (R Z7433 u64 64) u80 80) u88 88),Z2786,Z2786⟩⟩,⟨⟨Z340,Z4538,Z340,Z340⟩,⟨Z1363,(R Z5681 u103 103),Z1363,Z1363⟩,⟨(R u44 Z2149 44),Z6833,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R Z2995 u106 106) u124 124),Z7525,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z570,(R (R Z4814 u8 8) u72 72),Z570,Z570⟩,⟨(R u93 Z1484 93),Z6080,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7090,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3335,(R Z7658 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R Z933 u84 84),Z4922,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6432,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),Z7312,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3639,(R Z7793 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4014 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1197 u88 88),Z5468,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1954,Z6773,Z1954,Z1954⟩,⟨Z2840,(R (R Z7460 u64 64) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z475,(R Z4644 u103 103),Z475,Z475⟩,⟨Z1396,(R Z5762 u103 103),Z1396,Z1396⟩,⟨Z2235,Z6857,Z2235,Z2235⟩,⟨(R Z3051 u127 127),Z7555,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z593,(R (R Z4833 u8 8) u72 72),Z593,Z593⟩,⟨(R u29 Z1509 29),Z6184,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,(R Z7114 u88 88),Z2435,Z2435⟩,⟨Z3390,(R (R Z7686 u64 64) u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u20 Z993 20),Z4974,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1765,Z6500,Z1765,Z1765⟩,⟨(R u113 Z2614 113),Z7347,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3691,Z7846,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),(R Z5031 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,Z6592,Z1825,Z1825⟩,⟨(R u113 Z2719 113),(R Z7397 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4198,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1293 93),(R (R Z5559 u103 103) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2002,Z6798,Z2002,Z2002⟩,⟨Z2872,Z7492,Z2872,Z2872⟩⟩,⟨⟨Z533,(R (R Z4747 u8 8) u72 72),Z533,Z533⟩,⟨(R u60 Z1423 60),(R Z5824 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z6971 u88 88),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3195,Z7588,Z3195,Z3195⟩⟩,⟨⟨Z747,(R (R Z4859 u8 8) u72 72),Z747,Z747⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6304 u80 80) u88 88),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2511 113),(R (R Z7190 u80 80) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3530,Z7725,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1116,Z5242,Z1116,Z1116⟩,⟨Z1848,Z6680,Z1848,Z1848⟩,⟨Z2772,(R Z7419 u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u78 Z281 78),Z4414,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1347,Z5612,Z1347,Z1347⟩,⟨Z2073,(R Z6819 u88 88),Z2073,Z2073⟩,⟨(R u113 Z2939 113),(R Z7510 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z555,(R (R Z4800 u8 8) u72 72),Z555,Z555⟩,⟨(R (R Z1461 u84 84) u124 124),Z6012,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2323 109),(R Z7074 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7638 u88 88),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4879 u8 8) u72 72) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1632 u64 64),Z6380,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u49 Z2530 49),Z7285,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3596,Z7760,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3982 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1155,Z5421,Z1155,Z1155⟩,⟨(R u109 Z1905 109),(R Z6736 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z2796 63),(R (R Z7443 u64 64) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4564 u106 106),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1381,Z5711,Z1381,Z1381⟩,⟨Z2156,Z6837,Z2156,Z2156⟩,⟨(R u60 Z3002 60),Z7535,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1489 93),(R Z6100 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,(R Z7094 u64 64),Z2382,Z2382⟩,⟨Z3351,(R Z7663 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z962,Z4932,Z962,Z962⟩,⟨Z1733,(R Z6448 u64 64),Z1733,Z1733⟩,⟨(R u49 Z2579 49),Z7317,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3645,Z7805,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4022 u8 8) u72 72) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1202 20),(R Z5489 u106 106),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1962,(R Z6778 u64 64),Z1962,Z1962⟩,⟨Z2846,(R Z7466 u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z485 u14 14),Z4676,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1407,(R Z5768 u106 106),Z1407,Z1407⟩,⟨(R Z2239 u108 108),Z6870,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 Z3061 60),Z7564,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4839 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1530 93),Z6212,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2475,Z7125,Z2475,Z2475⟩,⟨Z3424,Z7694,Z3424,Z3424⟩⟩,⟨⟨(R u20 Z997 20),(R Z4984 u106 106),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1789,Z6520,Z1789,Z1789⟩,⟨Z2628,(R Z7361 u64 64),Z2628,Z2628⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3824,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R Z5038 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1829 44),Z6612,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2742,(R Z7401 u80 80),Z2742,Z2742⟩⟩,⟨⟨(R u1 Z206 1),Z4216,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1328,Z5572,Z1328,Z1328⟩,⟨Z2033,Z6803,Z2033,Z2033⟩,⟨Z2880,Z7497,Z2880,Z2880⟩⟩,⟨⟨Z539,(R (R Z4771 u8 8) u72 72),Z539,Z539⟩,⟨(R u20 Z1427 20),(R Z5845 u106 106),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2297 45),Z7029,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3207,Z7606,Z3207,Z3207⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z4863 u8 8) u72 72),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),(R Z6328 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2515 113),Z7206,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3543,Z7733,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1121,Z5256,Z1121,Z1121⟩,⟨Z1856,Z6692,Z1856,Z1856⟩,⟨Z2776,(R (R Z7423 u80 80) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u78 Z293 78),Z4490,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1353,Z5645,Z1353,Z1353⟩,⟨(R Z2082 u72 72),(R Z6824 u88 88),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u60 Z2958 60),Z7514,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z559,(R (R Z4804 u8 8) u72 72),Z559,Z559⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6028 u64 64),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2330 45),(R (R Z7081 u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,(R (R Z7642 u64 64) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4885 u8 8) u72 72) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1655 u80 80),Z6396,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),(R Z7298 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3617,Z7771,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3994 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1169,Z5438,Z1169,Z1169⟩,⟨Z1936,(R Z6752 u88 88),Z1936,Z1936⟩,⟨Z2817,(R Z7449 u80 80),Z2817,Z2817⟩⟩,⟨⟨(R u1 Z408 1),Z4582,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1385,(R Z5732 u106 106),Z1385,Z1385⟩,⟨(R u44 Z2199 44),Z6842,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u63 Z3018 63),Z7541,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4822 u8 8) u72 72),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1495 93),Z6132,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7101,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3373,(R Z7676 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R Z983 u84 84),Z4957,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1737,(R Z6464 u88 88),Z1737,Z1737⟩,⟨(R u49 Z2590 49),Z7326,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3672,Z7833,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4030 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1208 20),Z5522,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1969,(R Z6782 u80 80),Z1969,Z1969⟩,⟨Z2853,(R Z7479 u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4734 u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1411,Z5774,Z1411,Z1411⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6876,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R Z7568 u88 88),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4843 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z6232 u64 64),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R Z2485 u80 80),Z7139,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3464,Z7701,Z3464,Z3464⟩⟩,⟨⟨(R u20 Z1001 20),Z4996,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1812 u103 103),Z6536,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2660,Z7371,Z2660,Z2660⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z5045,Z1095,Z1095⟩,⟨(R u44 Z1833 44),(R Z6628 u64 64),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2754,(R Z7406 u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z232 65),Z4326,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1333,Z5593,Z1333,Z1333⟩,⟨(R Z2052 u8 8),Z6810,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R Z2891 u88 88),(R Z7501 u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z544,(R (R Z4775 u8 8) u72 72),Z544,Z544⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5976,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2313 109),Z7062,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7622 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z776 u77 77),(R (R (R Z4869 u8 8) u72 72) u106 106),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1604 u127 127),(R Z6344 u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2519 113),Z7212,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3568,(R Z7740 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1140,Z5280,Z1140,Z1140⟩,⟨(R Z1865 u108 108),Z6704,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2782,(R (R Z7428 u80 80) u88 88),Z2782,Z2782⟩⟩,⟨⟨Z320,Z4516,Z320,Z320⟩,⟨Z1357,Z5666,Z1357,Z1357⟩,⟨(R u109 Z2128 109),(R (R Z6828 u64 64) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2979,Z7519,Z2979,Z2979⟩⟩,⟨⟨Z563,(R (R Z4808 u8 8) u72 72),Z563,Z563⟩,⟨(R u29 Z1473 29),(R Z6056 u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),Z7085,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3321,(R (R Z7651 u64 64) u88 88),Z3321,Z3321⟩⟩,⟨⟨Z927,(R (R Z4892 u8 8) u72 72),Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6412,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),(R Z7308 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3632,Z7784,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4008 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1192,Z5464,Z1192,Z1192⟩,⟨Z1946,Z6768,Z1946,Z1946⟩,⟨(R Z2836 u103 103),(R Z7455 u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4608,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,(R Z5754 u106 106),Z1392,Z1392⟩,⟨Z2230,Z6848,Z2230,Z2230⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7545 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z582,(R (R Z4829 u8 8) u72 72),Z582,Z582⟩,⟨(R u29 Z1502 29),Z6156,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7107 u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3382,(R Z7680 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z988,Z4964,Z988,Z988⟩,⟨(R Z1760 u106 106),(R Z6484 u88 88),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2604 113),(R Z7341 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3684,(R Z7839 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4042 u8 8) u72 72),Z141,Z141⟩,⟨Z1216,Z5542,Z1216,Z1216⟩,⟨Z1974,(R Z6789 u80 80),Z1974,Z1974⟩,⟨(R Z2862 u64 64),(R Z7484 u80 80),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4739 u8 8) u72 72),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u20 Z1415 20),(R Z5797 u106 106),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6918,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7574 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4849 u8 8) u72 72),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u29 Z1554 29),Z6256,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2495 49),Z7165,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3495,Z7708,Z3495,Z3495⟩⟩,⟨⟨(R u20 Z1005 20),(R Z5004 u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1817 u103 103),Z6556,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2677 u84 84),Z7385,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30323 ok30323)
