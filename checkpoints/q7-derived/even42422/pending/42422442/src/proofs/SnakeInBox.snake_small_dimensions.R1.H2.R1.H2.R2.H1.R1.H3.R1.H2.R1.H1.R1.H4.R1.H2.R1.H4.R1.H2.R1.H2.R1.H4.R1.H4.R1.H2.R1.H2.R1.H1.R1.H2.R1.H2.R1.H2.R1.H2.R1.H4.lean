import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s36815 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7986913395) (lf 7674674293757002055728) (lf 155653)) (node (lf 1368227) (lf 963877532842246168) (lf 1368227) (lf 1368227)) (node (lf 1564851) (lf 9297978755151535980574) (lf 1564851) (lf 1564851)) (node (lf 134704470204565) (lf 6493920521460625080328) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 4899282953) (lf 17249001695) (lf 8560226106682844512324) (lf 4899282953)) (node (lf 26941055082509) (lf 918833285130903604) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681079912863791333380) (lf 123151745400872) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709622395033) (lf 6789140486433576091660) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 1543675923) (lf 3506477) (lf 1543675923) (lf 1543675923)) (node (lf 3288703017) (lf 1135024762163740739) (lf 3288703017) (lf 3288703017)) (node (lf 119310502109321) (lf 9298077843139431333934) (lf 119310502109321) (lf 119310502109321)) (node (lf 1153045214564942032) (lf 9003074035555431710734) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1253401) (lf 3277145) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 7896107267041817853976) (lf 101717107957927) (lf 101717107957927)) (node (lf 5436465229) (lf 8265042170506912530496) (lf 5436465229) (lf 5436465229)) (node (lf 860261) (lf 8707610890496253411364) (lf 860261) (lf 860261)))) (node (node (node (lf 1089541) (lf 1135041812513980628) (lf 8560262124484747264048) (lf 1089541)) (node (lf 1368103) (lf 900827138461597726) (lf 1368103) (lf 1368103)) (node (lf 1548469) (lf 7896125284738862252062) (lf 1548469) (lf 1548469)) (node (lf 103367511405016791359471638) (lf 6789149491433807593480) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 11476787339) (lf 3195139) (lf 8781623065464292442182) (lf 11476787339)) (node (lf 103915728511117) (lf 900825489529700416) (lf 103915728511117) (lf 103915728511117)) (node (lf 98530627489893313900199942) (lf 8264952087519248678956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1810635) (lf 9003056020057410568204) (lf 1810635) (lf 1810635))) (node (node (lf 10182981059645284720644) (lf 3359035) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12282405043) (lf 783709901133512728) (lf 12282405043) (lf 12282405043)) (node (lf 13758980235) (lf 864790089736650804) (lf 13758980235) (lf 13758980235)) (node (lf 1925315) (lf 8560226080294565445652) (lf 1925315) (lf 1925315))) (node (node (lf 5973155865) (lf 3195235) (lf 5973155865) (lf 5973155865)) (node (lf 9076653869361651925142) (lf 9298122867041077215256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794705) (lf 9298167925027583557696) (lf 794705) (lf 794705)) (node (lf 16040943819) (lf 8560118002699601379364) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 11074117765) (lf 7986913385) (lf 7674737348549831868472) (lf 11074117765)) (node (lf 26940786663433) (lf 98966985670696) (lf 26940786663433) (lf 26940786663433)) (node (lf 12819292335) (lf 963864884028997672) (lf 12819292335) (lf 12819292335)) (node (lf 8191327264458147414166) (lf 7969822176946659196936) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 3154370575) (lf 3326217) (lf 8781713142954398154832) (lf 3154370575)) (node (lf 91277957880799342247591950) (lf 109956397858883) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 48933703852103) (lf 9298059827641410191404) (lf 48933703852103) (lf 48933703852103)) (node (lf 14832804045) (lf 9076536752677232869390) (lf 14832804045) (lf 14832804045))) (node (node (lf 47830836387863) (lf 3260743) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593222676) (lf 7895981166252251250712) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912724082829) (lf 8265096207105371308084) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906709733) (lf 9076590800270807924758) (lf 15906709733) (lf 15906709733))) (node (node (lf 972878684850651272) (lf 3449251) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362543157) (lf 6715389548831227346974) (lf 4362543157) (lf 4362543157)) (node (lf 14430134419) (lf 1135023662652096590) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590605) (lf 8560262117887677497380) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 9597689991) (lf 14020088513050675347548) (lf 8781695115361749106744) (lf 9597689991)) (node (lf 89464347826477860678565896) (lf 94563235029036) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1153027620231151800) (lf 963870381587218472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510288981) (lf 8560226073697495678984) (lf 6510288981) (lf 6510288981))) (node (node (lf 5435940873) (lf 3178789) (lf 1153056760375722092) (lf 5435940873)) (node (lf 7010555477762724118670) (lf 1008918479804039244) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 99135754527527676485877828) (lf 8264952088618760306734) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 14967038111) (lf 7969876223440722624526) (lf 14967038111) (lf 14967038111))) (node (node (lf 100615582834823) (lf 3440975) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702322458773) (lf 7822230218754297856024) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535523139655) (lf 7896125297933001785398) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449927719) (lf 8560262110191096102934) (lf 7449927719) (lf 7449927719))) (node (node (lf 122056462221454) (lf 878288798956634136) (lf 122056462221454) (lf 122056462221454)) (node (lf 105565532897432) (lf 9297942726354516951070) (lf 105565532897432) (lf 105565532897432)) (node (lf 102762974708232082422267924) (lf 972891874627551259) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7449976937) (lf 7674674288259443916838) (lf 7449976937) (lf 7449976937))))) (node (node (node (node (lf 1204357) (lf 16443662515) (lf 1153022671488221232) (lf 1204357)) (node (lf 29140078370853) (lf 89620801191966) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548349) (lf 7822284265248361283614) (lf 1548349) (lf 1548349)) (node (lf 9002984002601856041108) (lf 6789077433839769534472) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 83572078723204) (lf 16577847519) (lf 8707836088069808390212) (lf 83572078723204)) (node (lf 90673421238059478307651620) (lf 963869282075697204) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 117111478853765) (lf 1135024762163740712) (lf 117111478853765) (lf 117111478853765)) (node (lf 1008925627905540248) (lf 8560081960708442816524) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 14161191059) (lf 3522863) (lf 14161191059) (lf 14161191059)) (node (lf 4362477609) (lf 6346391613663047041048) (lf 4362477609) (lf 4362477609)) (node (lf 128107132035209) (lf 8265096203806836424750) (lf 128107132035209) (lf 128107132035209)) (node (lf 843843) (lf 1153003977911222292) (lf 843843) (lf 843843))) (node (node (lf 48929945346069) (lf 3473755) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091735) (lf 7822338305145354944536) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510223439) (lf 7896125303430559924288) (lf 6510223439) (lf 6510223439)) (node (lf 7047028777) (lf 7231916400593078714404) (lf 7047028777) (lf 7047028777)))) (node (node (node (lf 4630585349) (lf 1135041811574325428) (lf 9003056039848619868208) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 86866653634590) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 2072765) (lf 963857187447881758) (lf 2072765) (lf 2072765)) (node (lf 122610110881991) (lf 9002758780282980319240) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 5167489035) (lf 3318163) (lf 9003056051943247773766) (lf 5167489035)) (node (lf 130303739076749) (lf 918839882200670272) (lf 130303739076749) (lf 130303739076749)) (node (lf 127008023060679) (lf 7527091331768779194412) (lf 127008023060679) (lf 127008023060679)) (node (lf 122060556353738) (lf 6051207674188580175886) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 12147925139) (lf 3408193) (lf 12147925139) (lf 12147925139)) (node (lf 16308953267) (lf 900803493189976088) (lf 16308953267) (lf 16308953267)) (node (lf 59928551710789) (lf 9298023803242437673012) (lf 59928551710789) (lf 59928551710789)) (node (lf 8929278100447367282850) (lf 9076770943156391444500) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 119307280507029) (lf 3285391) (lf 119307280507029) (lf 119307280507029)) (node (lf 1515577) (lf 810734797835272222) (lf 1515577) (lf 1515577)) (node (lf 14027423944) (lf 8265096218100487585864) (lf 14027423944) (lf 14027423944)) (node (lf 7315742797) (lf 7674737337554715590692) (lf 7315742797) (lf 7315742797)))) (node (node (node (lf 13221798021) (lf 7986815033) (lf 9002902921859335503928) (lf 13221798021)) (node (lf 57727112241161) (lf 123156241842216) (lf 57727112241161) (lf 57727112241161)) (node (lf 1564847) (lf 95662746484776) (lf 1564847) (lf 1564847)) (node (lf 9076798001593970114710) (lf 9076626821371245559816) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 96217938911371) (lf 3457297) (lf 1153055658985029712) (lf 96217938911371)) (node (lf 97318524510351) (lf 1008916274136809539) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933166964745) (lf 9298077842039919706156) (lf 48933166964745) (lf 48933166964745)) (node (lf 1810637) (lf 7674638246268285353998) (lf 1810637) (lf 1810637))) (node (node (lf 47832446984199) (lf 3408201) (lf 47832446984199) (lf 47832446984199)) (node (lf 99517816152213) (lf 7379481339386699038744) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912724033677) (lf 9298167918430513791028) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443613413) (lf 8560117995003019984918) (lf 16443613413) (lf 16443613413))) (node (node (lf 14832279693) (lf 3187075) (lf 14832279693) (lf 14832279693)) (node (lf 4362543145) (lf 7822194193255813709854) (lf 4362543145) (lf 4362543145)) (node (lf 46734814781461) (lf 8265105231896812109908) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135037413930598572) (lf 8781695104366632828964) (lf 1135037413930598572) (lf 1135037413930598572)))) (node (node (node (lf 10134610055) (lf 114852565098911132447113276) (lf 8781713129760258621496) (lf 10134610055)) (node (lf 7181017131) (lf 1135014320024813612) (lf 7181017131) (lf 7181017131)) (node (lf 565315) (lf 105558351282216) (lf 565315) (lf 565315)) (node (lf 6510288921) (lf 8560262102494514708488) (lf 6510288921) (lf 6510288921))) (node (node (lf 106505) (lf 3326245) (lf 106505) (lf 106505)) (node (lf 8781505959783715618958) (lf 117653516173347) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128106595147973) (lf 8264961095818015064110) (lf 128106595147973) (lf 128106595147973)) (node (lf 6510288977) (lf 7969885230639977381902) (lf 6510288977) (lf 6510288977))) (node (node (lf 118208171532435) (lf 3391829) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002839869819446395028) (lf 7084369463003828371480) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 61028197556295) (lf 963870381587415094) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040927463) (lf 9003056025554968707094) (lf 16040927463) (lf 16040927463))) (node (node (lf 4362330137) (lf 810731500307120152) (lf 4362330137) (lf 4362330137)) (node (lf 499755) (lf 810734799580200990) (lf 499755) (lf 499755)) (node (lf 134704738771155) (lf 1108015258960576620) (lf 134704738771155) (lf 134704738771155)) (node (lf 7449944113) (lf 9076626837863919976486) (lf 7449944113) (lf 7449944113))))) (node (node (node (node (lf 1204359) (lf 2007157) (lf 8707746005082144538672) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 810734798842003486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094074925) (lf 7527172388865490616350) (lf 4094074925) (lf 4094074925)) (node (lf 65426915254343) (lf 6493992579054663139336) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 109961364447366) (lf 140753462083774) (lf 1153049061109858372) (lf 109961364447366)) (node (lf 97318390292645) (lf 1135006070465912884) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412634141899923931268) (lf 783720898397323308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 761931) (lf 7305739392490930634764) (lf 761931) (lf 761931))) (node (node (lf 945853788350218387) (lf 3473717) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 106114751783085) (lf 7084261376612771282968) (lf 106114751783085) (lf 106114751783085)) (node (lf 8560226109437932765320) (lf 9298167915131978907694) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990885) (lf 8707655917696434176020) (lf 1990885) (lf 1990885))) (node (node (lf 31337759301641) (lf 3375457) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669463) (lf 954846689524039704) (lf 135802102669463) (lf 135802102669463)) (node (lf 5436448841) (lf 963875879145553984) (lf 5436448841) (lf 5436448841)) (node (lf 128108541542600) (lf 8560081973902582349860) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 2483200005) (lf 7986798679) (lf 1153051258790969392) (lf 2483200005)) (node (lf 1035923583015338118) (lf 963877533244899358) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4362592287) (lf 8265096195010743402526) (lf 4362592287) (lf 4362592287)) (node (lf 119311441649815) (lf 7969786148149640167432) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 13758472331) (lf 3449251) (lf 1153055658313941062) (lf 13758472331)) (node (lf 8707709976289488486540) (lf 963875879145463872) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1035937878814244998) (lf 7379562415175108132908) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389402717) (lf 6789140487533087719438) (lf 8389402717) (lf 8389402717))) (node (node (lf 14295441557) (lf 3547567) (lf 14295441557) (lf 14295441557)) (node (lf 31339638464533) (lf 963853888912687128) (lf 31339638464533) (lf 31339638464533)) (node (lf 100344827939109294114947140) (lf 7822338320538517733428) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047258181) (lf 7305649325995941199894) (lf 7047258181) (lf 7047258181))) (node (node (lf 101715094446217) (lf 3457393) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825655861) (lf 918821190502776862) (lf 3825655861) (lf 3825655861)) (node (lf 1728595) (lf 1008918473160114252) (lf 1728595) (lf 1728595)) (node (lf 8389501005) (lf 9076689887159191650340) (lf 8389501005) (lf 8389501005)))) (node (node (node (lf 2617319431) (lf 7852466233) (lf 8781587028970692018232) (lf 2617319431)) (node (lf 31338833158153) (lf 810742495423397932) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691389105) (lf 864790088797028392) (lf 106115691389105) (lf 106115691389105)) (node (lf 5973401685) (lf 8560172030501967134728) (lf 5973401685) (lf 5973401685))) (node (node (lf 95667109314694) (lf 3293461) (lf 9076861052532334362712) (lf 95667109314694)) (node (lf 131403519221927) (lf 1135017070347386952) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535120437257) (lf 8265096202707324796972) (lf 44535120437257) (lf 44535120437257)) (node (lf 6510338079) (lf 9002803819577788989454) (lf 6510338079) (lf 6510338079))) (node (node (lf 84023517546408279848181766) (lf 3375437) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103916265447573) (lf 7895990173451506008088) (lf 103916265447573) (lf 103916265447573)) (node (lf 121509793800333) (lf 7822284278442500816950) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443547813) (lf 7305793441184017317910) (lf 16443547813) (lf 16443547813))) (node (node (lf 14765490316) (lf 3416479) (lf 14765490316) (lf 14765490316)) (node (lf 106115288719541) (lf 6641611579735509680158) (lf 106115288719541) (lf 106115288719541)) (node (lf 64327403610133) (lf 936826796073680910) (lf 64327403610133) (lf 64327403610133)) (node (lf 1957999) (lf 9076861023945032040484) (lf 1957999) (lf 1957999)))) (node (node (node (lf 13355901063) (lf 141304224653533) (lf 1153055657374416952) (lf 13355901063)) (node (lf 11611234443) (lf 1008901980485607470) (lf 11611234443) (lf 11611234443)) (node (lf 1614019) (lf 1135012667535654952) (lf 1614019) (lf 1614019)) (node (lf 119311441764553) (lf 1153049057083326472) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 663565) (lf 3309863) (lf 663565) (lf 663565)) (node (lf 3288719405) (lf 963886874261880899) (lf 3288719405) (lf 3288719405)) (node (lf 114912455614601) (lf 7822284274044454305838) (lf 114912455614601) (lf 114912455614601)) (node (lf 141302345490641) (lf 8781587005880947834894) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 118209782210711) (lf 3359063) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772698647) (lf 7527136356769936703512) (lf 31339772698647) (lf 31339772698647)) (node (lf 100948774286038799349235726) (lf 9298113876334496874550) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577847527) (lf 1153052356557783062) (lf 16577847527) (lf 16577847527))) (node (node (lf 6510092319) (lf 878307490654584856) (lf 6510092319) (lf 6510092319)) (node (lf 516139) (lf 9297969747952281223198) (lf 516139) (lf 516139)) (node (lf 134704470319253) (lf 8707493781512778776584) (lf 134704470319253) (lf 134704470319253)) (node (lf 7315529777) (lf 8560181054193896308774) (lf 7315529777) (lf 7315529777))))) (node (node (node (node (lf 1335435) (lf 68727329169461) (lf 7969930285327948841008) (lf 1335435)) (node (lf 1026919682631049378) (lf 864777994370547742) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953559213) (lf 8265042151815214858270) (lf 12953559213) (lf 12953559213)) (node (lf 65426780905495) (lf 8560027915313891016712) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 80396297311661228071944203) (lf 17248821441) (lf 8560226107782356140102) (lf 80396297311661228071944203)) (node (lf 130303739125901) (lf 900819991971561526) (lf 130303739125901) (lf 130303739125901)) (node (lf 47834058006599) (lf 7379508371979579588652) (lf 47834058006599) (lf 47834058006599)) (node (lf 680011) (lf 8707800028486463782924) (lf 680011) (lf 680011))) (node (node (lf 10182836929063844724740) (lf 3424567) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12886352046) (lf 7822131139562495524888) (lf 12886352046) (lf 12886352046)) (node (lf 1663051) (lf 8264961099116549947444) (lf 1663051) (lf 1663051)) (node (lf 1990887) (lf 9002839851673342902292) (lf 1990887) (lf 1990887))) (node (node (lf 5972893717) (lf 3490145) (lf 5972893717) (lf 5972893717)) (node (lf 135802505322663) (lf 7896161310237346398232) (lf 135802505322663) (lf 135802505322663)) (node (lf 663629) (lf 8265096213702441074752) (lf 663629) (lf 663629)) (node (lf 7449976939) (lf 9076590807967389319204) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 10000343173) (lf 16577781975) (lf 7674728341350577111096) (lf 10000343173)) (node (lf 31338833174565) (lf 1134996726899245086) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575607) (lf 9298167906335885885470) (lf 12953575607) (lf 12953575607)) (node (lf 135804116164759) (lf 1153018270757289992) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 918828891447050372) (lf 3178761) (lf 9002983999846767853648) (lf 918828891447050372)) (node (lf 61026184060967) (lf 1135012670153392192) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535120453701) (lf 7896071249239915102252) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101305045) (lf 7969732108252646506510) (lf 15101305045) (lf 15101305045))) (node (node (lf 14295670933) (lf 3293509) (lf 14295670933) (lf 14295670933)) (node (lf 93089501971846011145191444) (lf 7084324427007554584600) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100344827939107644646129676) (lf 954862082686828596) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693605) (lf 1153011674626949142) (lf 7315693605) (lf 7315693605))) (node (node (lf 828746454143238280) (lf 3359091) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825655849) (lf 1008893184392364062) (lf 3825655849) (lf 3825655849)) (node (lf 14430150867) (lf 8265105227498765598796) (lf 14430150867) (lf 14430150867)) (node (lf 68726792233005) (lf 8781587017975575740452) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 4764852231) (lf 1693417238545760312) (lf 8707836081472738623544) (lf 4764852231)) (node (lf 57728186064937) (lf 900814488306475052) (lf 57728186064937) (lf 57728186064937)) (node (lf 141300197728441) (lf 1135006070465789992) (lf 141300197728441) (lf 141300197728441)) (node (lf 53332287348761) (lf 8560181037701221892104) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 122893) (lf 3359007) (lf 9076897090125446414440) (lf 122893)) (node (lf 96218744414351) (lf 954875284275494988) (lf 96218744414351) (lf 96218744414351)) (node (lf 57730333810761) (lf 9298167914032467279916) (lf 57730333810761) (lf 57730333810761)) (node (lf 15101321431) (lf 7969822180245194080270) (lf 15101321431) (lf 15101321431))) (node (node (lf 118207768879251) (lf 3490125) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025301) (lf 7084360455804573614104) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117504253868195217548) (lf 900819986267308086) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449944167) (lf 1153030366324899862) (lf 7449944167) (lf 7449944167))) (node (node (lf 86441664369572064459407374) (lf 3539325) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864792845495992472) (lf 783713201815928862) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 64327135043605) (lf 936838890701586468) (lf 64327135043605) (lf 64327135043605)) (node (lf 13503516619794991923246) (lf 8560081975002093977638) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 2751537159) (lf 1153060609204125884) (lf 8707755023276515573828) (lf 2751537159)) (node (lf 8633859947400709554314) (lf 864790095440904244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1613893) (lf 963882476215304232) (lf 1613893) (lf 1613893)) (node (lf 119311441666201) (lf 6051171644292049518604) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 5436219401) (lf 3375405) (lf 5436219401) (lf 5436219401)) (node (lf 4362477615) (lf 1135023665269669972) (lf 4362477615) (lf 4362477615)) (node (lf 119311039013061) (lf 7896107279136445759534) (lf 119311039013061) (lf 119311039013061)) (node (lf 141302345441489) (lf 8707836058382994440206) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 7896026205551489900690) (lf 3490135) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104730989123407855654) (lf 8265006119719660945432) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 100949364644899552838074382) (lf 7527172407557188288576) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577781927) (lf 6789149506826970382372) (lf 16577781927) (lf 16577781927))) (node (node (lf 794689) (lf 918817891968114712) (lf 794689) (lf 794689)) (node (lf 94905178124558540946620442) (lf 819741998834958366) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311307415701) (lf 7969633025762309292040) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657385143260282928) (lf 1153049059096592422) (lf 1657385143260282928) (lf 1657385143260282928)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 111830139851395719213236274) (lf 8560118009296671146032) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 1008889885857701912) (lf 1400995) (lf 1400995)) (node (lf 1564843) (lf 7379562407478526738462) (lf 1564843) (lf 1564843)) (node (lf 9003002018649834406084) (lf 6789068426640514777096) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 79791760605869319544422404) (lf 17249001663) (lf 8707800059272789360708) (lf 79791760605869319544422404)) (node (lf 59926672416805) (lf 98961281540148) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681115941660810297348) (lf 1008922871206674472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1008925627905638600) (lf 7674584201973245181964) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 3422740499) (lf 3522861) (lf 3422740499) (lf 3422740499)) (node (lf 4362477613) (lf 1135030259721961539) (lf 4362477613) (lf 4362477613)) (node (lf 128106595131529) (lf 1008901980485697582) (lf 128106595131529) (lf 128106595131529)) (node (lf 1153045214564909264) (lf 9076861011850404134926) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1677910037) (lf 3359067) (lf 1677910037) (lf 1677910037)) (node (lf 101717107957911) (lf 8265042148516679974936) (lf 101717107957911) (lf 101717107957911)) (node (lf 53331750412361) (lf 9298059838636526469184) (lf 53331750412361) (lf 53331750412361)) (node (lf 860233) (lf 9002758795676143108132) (lf 860233) (lf 860233)))) (node (node (node (lf 872488965) (lf 1135041812513980596) (lf 8707836077074692112432) (lf 872488965)) (node (lf 30239724216359) (lf 918823944785068062) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091061) (lf 8265060166213724373022) (lf 16980091061) (lf 16980091061)) (node (lf 119311441748167) (lf 7674593206973476683784) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 13624270987) (lf 3219847) (lf 9002983994349209714758) (lf 13624270987)) (node (lf 130304812916909) (lf 900825483422752832) (lf 130304812916909) (lf 130304812916909)) (node (lf 98531217785703672605851654) (lf 9297969755648862617644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1827027) (lf 9003074034455920082956) (lf 1827027) (lf 1827027))) (node (node (lf 10268876947) (lf 3522875) (lf 10268876947) (lf 10268876947)) (node (lf 12148170899) (lf 810731499300388888) (lf 12148170899) (lf 12148170899)) (node (lf 15772246155) (lf 7822284277342989189172) (lf 15772246155) (lf 15772246155)) (node (lf 1925283) (lf 8707800032884510294036) (lf 1925283) (lf 1925283))) (node (node (lf 48932092846089) (lf 3309923) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076626847213796245654) (lf 9298167903037351002136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085556937) (lf 8265060189303468556360) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040943787) (lf 8707691955289546227748) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 13221601413) (lf 7986913369) (lf 7969885253729721565240) (lf 13221601413)) (node (lf 57727649128487) (lf 100066497314856) (lf 57727649128487) (lf 57727649128487)) (node (lf 12819292319) (lf 1008900880973791272) (lf 12819292319) (lf 12819292319)) (node (lf 9076798002144061571222) (lf 8560117987306438590472) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 5301854223) (lf 3358987) (lf 9003074071839315427408) (lf 5301854223)) (node (lf 91277957943850287122169870) (lf 109964249645128) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729796874311) (lf 7822338316140471222316) (lf 57729796874311) (lf 57729796874311)) (node (lf 16980353237) (lf 1153011674090078222) (lf 16980353237) (lf 16980353237))) (node (node (lf 47832447000599) (lf 3293511) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973740197) (lf 8264916047727113371672) (lf 101716973740197) (lf 101716973740197)) (node (lf 112713566560397) (lf 9298113875234985246772) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443580645) (lf 1153018271696814102) (lf 16443580645) (lf 16443580645))) (node (node (lf 253979) (lf 3473785) (lf 253979) (lf 253979)) (node (lf 31339638497305) (lf 7084324430306089467934) (lf 31339638497305) (lf 31339638497305)) (node (lf 8929188018558074372242) (lf 1008923970718318670) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104127590573) (lf 9076770951952484466724) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 10134560903) (lf 14020088513050675347516) (lf 9003056044246666379320) (lf 10134560903)) (node (lf 1400875) (lf 1008900880973979692) (lf 1400875) (lf 1400875)) (node (lf 1153027620231151792) (lf 1008906378532012072) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 5973385289) (lf 8707800026287440527368) (lf 5973385289) (lf 5973385289))) (node (node (lf 401423) (lf 3195173) (lf 401423) (lf 401423)) (node (lf 8781505959783715651750) (lf 1135019264605519939) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 99135164195684672269221896) (lf 9297969756748374245422) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1826975) (lf 8560172033800502018062) (lf 1826975) (lf 1826975))) (node (node (lf 118207768879239) (lf 3457359) (lf 118207768879239) (lf 118207768879239)) (node (lf 6936804533563976614036) (lf 7896017195049270280216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232238784583) (lf 8265060179407863906358) (lf 52232238784583) (lf 52232238784583)) (node (lf 7986798663) (lf 9002983967960930648086) (lf 7986798663) (lf 7986798663))) (node (node (lf 122058542669974) (lf 89620398538776) (lf 122058542669974) (lf 122058542669974)) (node (lf 105565532881048) (lf 7084360459103108497438) (lf 105565532881048) (lf 105565532881048)) (node (lf 102762974726246480931749908) (lf 1099008059235991579) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7449976913) (lf 8560118003799113007142) (lf 7449976913) (lf 7449976913))))) (node (node (node (node (lf 1335429) (lf 16577880275) (lf 7305793455477668479024) (lf 1335429)) (node (lf 29140078338053) (lf 774706001822973982) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362575925) (lf 7896071241543333707806) (lf 4362575925) (lf 4362575925)) (node (lf 9003002017000365523092) (lf 7969669054559328321544) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 900803497552822404) (lf 140753999085790) (lf 9002983993249698086980) (lf 900803497552822404)) (node (lf 90673421184014633310388236) (lf 1008905279020490804) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 117111747289221) (lf 1135030259721961512) (lf 117111747289221) (lf 117111747289221)) (node (lf 1008925627771322520) (lf 8707655913298387664908) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 12013723795) (lf 3375413) (lf 12013723795) (lf 12013723795)) (node (lf 4362477609) (lf 6420178589958019465240) (lf 4362477609) (lf 4362477609)) (node (lf 128107668906121) (lf 9298113871936450363438) (lf 128107668906121) (lf 128107668906121)) (node (lf 106994141370981130044981282) (lf 6493992585651732906004) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1677910025) (lf 3490139) (lf 1677910025) (lf 1677910025)) (node (lf 135802505339063) (lf 7896125281440327368728) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510223439) (lf 8265060184905422045248) (lf 6510223439) (lf 6510223439)) (node (lf 128108541542600) (lf 7305703376888051138596) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 1409392645) (lf 2023543) (lf 1153049059767681072) (lf 1409392645)) (node (lf 100617059360903) (lf 954849988058832926) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564735) (lf 1008893184392675358) (lf 1564735) (lf 1564735)) (node (lf 135804653084887) (lf 6789194527430081380360) (lf 135804653084887) (lf 135804653084887))) (node (node (lf 42334217674763) (lf 3326211) (lf 1153049061244076102) (lf 42334217674763)) (node (lf 6936768500368374268044) (lf 105564055650368) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 118210990497927) (lf 7822239236948668891180) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810525) (lf 1153003977508569102) (lf 1810525) (lf 1810525))) (node (node (lf 14295408787) (lf 3440961) (lf 14295408787) (lf 14295408787)) (node (lf 8929043885775664726162) (lf 918817891967893528) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 59928820162629) (lf 900818886755680308) (lf 59928820162629) (lf 59928820162629)) (node (lf 1876069) (lf 9076861015148939018260) (lf 1876069) (lf 1876069))) (node (node (lf 101715094462601) (lf 3375473) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953558581) (lf 819741997224230942) (lf 35737953558581) (lf 35737953558581)) (node (lf 15034097868) (lf 8265105225299742343240) (lf 15034097868) (lf 15034097868)) (node (lf 59930564993069) (lf 7969885242734605287460) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 1105927) (lf 7986683961) (lf 9076689898154307928120) (lf 1105927)) (node (lf 31339370061861) (lf 123151745310760) (lf 31339370061861) (lf 31339370061861)) (node (lf 1564831) (lf 1008901980485435432) (lf 1564831) (lf 1564831)) (node (lf 1777753) (lf 7305793433487435923464) (lf 1777753) (lf 1777753))) (node (node (lf 96217938911367) (lf 3178773) (lf 9003056061838852423768) (lf 96217938911367)) (node (lf 131403519221931) (lf 1008916280780783688) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729259986953) (lf 963864884029276204) (lf 57729259986953) (lf 57729259986953)) (node (lf 2072797) (lf 7969786151448175050766) (lf 2072797) (lf 2072797))) (node (node (lf 84022336846697872777953286) (lf 3424585) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702322573477) (lf 7527055291976643887128) (lf 134702322573477) (lf 134702322573477)) (node (lf 130306960662733) (lf 7379562420672666271798) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906676933) (lf 9002839852772854530070) (lf 15906676933) (lf 15906676933))) (node (node (lf 12617678988) (lf 3219847) (lf 12617678988) (lf 12617678988)) (node (lf 4362543129) (lf 7895981169550786134046) (lf 4362543129) (lf 4362543129)) (node (lf 64327135158293) (lf 9298122900026426048596) (lf 64327135158293) (lf 64327135158293)) (node (lf 1067481769849749676) (lf 9003056033251550101540) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 11208351879) (lf 141304224719085) (lf 9003074058645175894072) (lf 11208351879)) (node (lf 3154468875) (lf 864786796906020910) (lf 3154468875) (lf 3154468875)) (node (lf 581699) (lf 954868679756480552) (lf 581699) (lf 581699)) (node (lf 5973286937) (lf 9002983960264349253640) (lf 5973286937) (lf 5973286937))) (node (node (lf 3288440841) (lf 3162407) (lf 3288440841) (lf 3288440841)) (node (lf 8781505959233624260750) (lf 117653516173379) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 110514274869385) (lf 9297978763947629002798) (lf 110514274869385) (lf 110514274869385)) (node (lf 12986944728738600517712) (lf 8560181040999756775438) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 118209782145171) (lf 3424597) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857884217955877012) (lf 7379517368183718068248) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 61029271330887) (lf 1008906378532208694) (lf 61029271330887) (lf 61029271330887)) (node (lf 16577798375) (lf 1153049058022850582) (lf 16577798375) (lf 16577798375))) (node (node (lf 6509813785) (lf 819738699561877528) (lf 6509813785) (lf 6509813785)) (node (lf 499739) (lf 7822230222052832739358) (lf 499739) (lf 499739)) (node (lf 119311307530389) (lf 6493884492663606050824) (lf 119311307530389) (lf 119311307530389)) (node (lf 7449747505) (lf 7305793449980110340134) (lf 7449747505) (lf 7449747505))))) (node (node (node (node (lf 1335431) (lf 8389566549) (lf 7969885249331675054128) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 878300893987373086) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389107765) (lf 900806792127774750) (lf 8389107765) (lf 8389107765)) (node (lf 48934106488855) (lf 6789140484234552836104) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 109961364447364) (lf 135255903944894) (lf 9076861041537218084932) (lf 109961364447364)) (node (lf 97318390292621) (lf 864791188308672547) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670170696942895236) (lf 7895990184446622285868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 761883) (lf 7674674273965792755724) (lf 761883) (lf 761883))) (node (node (lf 1220629) (lf 3522869) (lf 1220629) (lf 1220629)) (node (lf 105564995961004) (lf 7379409281792660979736) (lf 105564995961004) (lf 105564995961004)) (node (lf 8560262138234951729288) (lf 7084369478396991160372) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1876163) (lf 7305739396888977145876) (lf 1876163) (lf 1876163))) (node (node (lf 48929945346057) (lf 3408225) (lf 48929945346057) (lf 48929945346057)) (node (lf 100617327796375) (lf 963853888912998424) (lf 100617327796375) (lf 100617327796375)) (node (lf 5436448841) (lf 1008911876090347584) (lf 5436448841) (lf 5436448841)) (node (lf 15638249672) (lf 8707655926492527198244) (lf 15638249672) (lf 15638249672)))) (node (node (node (lf 4630683653) (lf 7986667575) (lf 9076897059339120836656) (lf 4630683653)) (node (lf 1035927981061849222) (lf 1008895937332641822) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4228309039) (lf 9298113863140357341214) (lf 4228309039) (lf 4228309039)) (node (lf 135804250415255) (lf 8560081958509419560968) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 11610988677) (lf 3482023) (lf 1153056757825585222) (lf 11610988677)) (node (lf 8707709974640019669132) (lf 1008911880586788928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8486466154191170060422) (lf 7527136367765052981292) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6241820749) (lf 7231862345302922264590) (lf 6241820749) (lf 6241820749))) (node (node (lf 99516071190661) (lf 3178821) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864357) (lf 1008889885857480728) (lf 64325255864357) (lf 64325255864357)) (node (lf 100344237589254090412032012) (lf 7896125296833490157620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047258149) (lf 7674584207470803320854) (lf 7047258149) (lf 7047258149))) (node (node (lf 119307280490633) (lf 3482023) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953558569) (lf 86866653413406) (lf 35737953558569) (lf 35737953558569)) (node (lf 5839167571) (lf 7896161338824648720460) (lf 5839167571) (lf 5839167571)) (node (lf 8389500973) (lf 7969930278730879074340) (lf 8389500973) (lf 8389500973)))) (node (node (node (lf 4764803079) (lf 7047159865) (lf 9002947957855609290808) (lf 4764803079)) (node (lf 57728185999397) (lf 864785697394393132) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197744825) (lf 900818886352863272) (lf 141300197744825) (lf 141300197744825)) (node (lf 48934106603545) (lf 1153029265873731592) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 95668115988618) (lf 3162391) (lf 1153051261475323992) (lf 95668115988618)) (node (lf 105015240155279) (lf 112155421147203) (lf 105015240155279) (lf 105015240155279)) (node (lf 57730333745221) (lf 9298113870836938735660) (lf 57730333745221) (lf 57730333745221)) (node (lf 6376054863) (lf 1153018271159943182) (lf 6376054863) (lf 6376054863))) (node (node (lf 84023517546408279781031942) (lf 3391821) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 134702859493557) (lf 8264925054926368129048) (lf 134702859493557) (lf 134702859493557)) (node (lf 130305886822541) (lf 7896071254737473241142) (lf 130305886822541) (lf 130305886822541)) (node (lf 15369543845) (lf 1153029266813255702) (lf 15369543845) (lf 15369543845))) (node (node (lf 120958896734348) (lf 3441021) (lf 120958896734348) (lf 120958896734348)) (node (lf 101717107974297) (lf 7084333437505344225310) (lf 101717107974297) (lf 101717107974297)) (node (lf 64327672045637) (lf 140747554906134) (lf 64327672045637) (lf 64327672045637)) (node (lf 7449960495) (lf 1153051257985663012) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 13356032135) (lf 139104664527037) (lf 7674737355146901635140) (lf 13356032135)) (node (lf 11745452171) (lf 1008913530592428078) (lf 11745452171) (lf 11745452171)) (node (lf 1630403) (lf 109956397858856) (lf 1630403) (lf 1630403)) (node (lf 119311441764505) (lf 9003074032256896827400) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 5436219405) (lf 3326247) (lf 5436219405) (lf 5436219405)) (node (lf 3288719405) (lf 1008922871206674499) (lf 3288719405) (lf 3288719405)) (node (lf 128107668906183) (lf 7896071250339426730030) (lf 128107668906183) (lf 128107668906183)) (node (lf 123709890961617) (lf 9002947934765865107470) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 118209782145159) (lf 3408215) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424767508519) (lf 864774696573861912) (lf 65424767508519) (lf 65424767508519)) (node (lf 100949364581849158054887438) (lf 8265105215404137693238) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040911047) (lf 1153055655092715542) (lf 16040911047) (lf 16040911047))) (node (node (lf 532505) (lf 900809545872900120) (lf 532505) (lf 532505)) (node (lf 516123) (lf 7084369466302363254814) (lf 516123) (lf 516123)) (node (lf 134705007239381) (lf 9002641686692668473352) (lf 134705007239381) (lf 134705007239381)) (node (lf 7047094321) (lf 8560226090190170095654) (lf 7047094321) (lf 7047094321))))) (node (node (node (node (lf 1597579) (lf 139104664576213) (lf 8707800048277673082928) (lf 1597579)) (node (lf 1026915284114751620) (lf 878307491057238046) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581245) (lf 9298059819944828796958) (lf 1581245) (lf 1581245)) (node (lf 103367511432038939215151174) (lf 8707601867903835865096) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 9597722763) (lf 141304224555201) (lf 8707800060372300988486) (lf 9597722763)) (node (lf 103915728511141) (lf 100060793167926) (lf 103915728511141) (lf 103915728511141)) (node (lf 56630687948871) (lf 7527082324569524437036) (lf 56630687948871) (lf 56630687948871)) (node (lf 104576584825608356753915930) (lf 9002947933666353479692) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 10182981044251920580612) (lf 3506487) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12886352044) (lf 7895918115857467949080) (lf 12886352044) (lf 12886352044)) (node (lf 5302231115) (lf 9297978767246163886132) (lf 5302231115) (lf 5302231115)) (node (lf 1892547) (lf 7969885233938512265236) (lf 1892547) (lf 1892547))) (node (node (lf 48929945329673) (lf 3514795) (lf 48929945329673) (lf 48929945329673)) (node (lf 135801968320663) (lf 8265096191712208519192) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510223433) (lf 9298113881832055013440) (lf 6510223433) (lf 6510223433)) (node (lf 16040960235) (lf 1153018272636338212) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 11074084997) (lf 16577781943) (lf 8560172056890246201400) (lf 11074084997)) (node (lf 22542605918217) (lf 1134993975838007326) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575599) (lf 783720896249823272) (lf 12953575599) (lf 12953575599)) (node (lf 135804653068487) (lf 7231952413996934955016) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 1171471) (lf 3211529) (lf 1153040265822011472) (lf 1171471)) (node (lf 61026049777679) (lf 1135012667535679552) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166964805) (lf 8265006130714777223212) (lf 48933166964805) (lf 48933166964805)) (node (lf 15101305037) (lf 8560027918612425900046) (lf 15101305037) (lf 15101305037))) (node (node (lf 7822230218758660702340) (lf 3342661) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593337380) (lf 7379472332187444281368) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100344827939109294114897932) (lf 963869282075787316) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7852564549) (lf 1153012774138593302) (lf 7852564549) (lf 7852564549))) (node (node (lf 972861642219094152) (lf 3375481) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825655833) (lf 1134993975837786142) (lf 3825655833) (lf 3825655833)) (node (lf 16309199059) (lf 9298122895628379537484) (lf 16309199059) (lf 16309199059)) (node (lf 110016824868412175078228012) (lf 9002947946860493013028) (lf 110016824868412175078228012) (lf 110016824868412175078228012)))) (node (node (node (lf 2617434119) (lf 1024123) (lf 9002983986652628320312) (lf 2617434119)) (node (lf 57727649128457) (lf 900827139401121836) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197728433) (lf 864791188308672552) (lf 141300197728433) (lf 141300197728433)) (node (lf 5973401673) (lf 9002902895471056437256) (lf 5973401673) (lf 5973401673))) (node (node (lf 5435940877) (lf 3440927) (lf 9076870070726705397868) (lf 5435940877)) (node (lf 131403384971431) (lf 963882476215304259) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933703852041) (lf 6715425586424339398702) (lf 48933703852041) (lf 48933703852041)) (node (lf 1843423) (lf 8560117990604973473806) (lf 1843423) (lf 1843423))) (node (node (lf 87421443301511) (lf 3539277) (lf 87421443301511) (lf 87421443301511)) (node (lf 103915996881045) (lf 7379508360984463310872) (lf 103915996881045) (lf 103915996881045)) (node (lf 8707800064226900869260) (lf 8265042165009354391606) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7047274567) (lf 8560226081394077073430) (lf 7047274567) (lf 7047274567))) (node (node (lf 105014031999119) (lf 3383707) (lf 105014031999119) (lf 105014031999119)) (node (lf 105565532897460) (lf 7822203200455068467230) (lf 105565532897460) (lf 105565532897460)) (node (lf 102762974726248130400632900) (lf 1062946276330831899) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040943791) (lf 8707655927592038826022) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 2751537157) (lf 1153060608667254972) (lf 9002902928456405270596) (lf 2751537157)) (node (lf 1417261) (lf 864790088998453300) (lf 1417261) (lf 1417261)) (node (lf 46734412161093) (lf 1008918473160097832) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709622493385) (lf 8707502790911056789516) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 663601) (lf 3391789) (lf 663601) (lf 663601)) (node (lf 4362477615) (lf 1135023662652096579) (lf 4362477615) (lf 4362477615)) (node (lf 128107132035269) (lf 918829986730311726) (lf 128107132035269) (lf 128107132035269)) (node (lf 9445746397716005191888) (lf 1153040261392826382) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7896026202252887867526) (lf 3539287) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 9298023787849274884120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1712209) (lf 900825483825446976) (lf 1712209) (lf 1712209)) (node (lf 15503777959) (lf 7305658340891777351716) (lf 15503777959) (lf 15503777959))) (node (node (lf 303139) (lf 83568118751256) (lf 303139) (lf 303139)) (node (lf 1564861) (lf 7822239229252087496734) (lf 1564861) (lf 1564861)) (node (lf 134704738771093) (lf 8707502788712033533960) (lf 134704738771093) (lf 134704738771093)) (node (lf 1657385142991847472) (lf 9076861025044543668262) (lf 1657385142991847472) (lf 1657385142991847472)))))) (node (node (node (node (node (lf 1106053) (lf 16577896691) (lf 8707691961886615994416) (lf 1106053)) (node (lf 1466531) (lf 1008913529116033048) (lf 1466531) (lf 1466531)) (node (lf 1466539) (lf 7527136360068471586846) (lf 1466539) (lf 1466539)) (node (lf 8117540287063797563540) (lf 7969660047360073564168) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 110511187370119) (lf 17248936159) (lf 9002947964452679057476) (lf 110511187370119)) (node (lf 59926672416781) (lf 954862087988478004) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926681115943859833552900) (lf 1135023662652096552) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1008925627905638552) (lf 6789194529629104635916) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 10134659219) (lf 3359023) (lf 10134659219) (lf 10134659219)) (node (lf 4362477613) (lf 1135030264486920288) (lf 4362477613) (lf 4362477613)) (node (lf 128107668971721) (lf 1135002771931119662) (lf 128107668971721) (lf 128107668971721)) (node (lf 1153045214430691536) (lf 1153055654555844622) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 13745439023113) (lf 3391835) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669491) (lf 9298059816646293913624) (lf 135802102669491) (lf 135802102669491)) (node (lf 5436465225) (lf 918839882334961728) (lf 5436465225) (lf 5436465225)) (node (lf 860201) (lf 1153012775078117412) (lf 860201) (lf 860201)))) (node (node (node (lf 1409359877) (lf 1135041812513849524) (lf 9002983982254581809200) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 918821190502998046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1548461) (lf 9298077834343338311710) (lf 1548461) (lf 1548461)) (node (lf 135804250415315) (lf 8560036922513145774088) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 909820592747806859) (lf 3260675) (lf 9076770970644182138950) (lf 909820592747806859)) (node (lf 130304007577741) (lf 900827140743299136) (lf 130304007577741) (lf 130304007577741)) (node (lf 98531217821732469624815622) (lf 7084369473998944649260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1827019) (lf 9076861010750892507148) (lf 1827019) (lf 1827019))) (node (node (lf 99516071190675) (lf 3350935) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308936883) (lf 819738698689347608) (lf 16308936883) (lf 16308936883)) (node (lf 1053954476615417994) (lf 7896071253637961613364) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1990851) (lf 1153035863748902932) (lf 1990851) (lf 1990851))) (node (node (lf 84122774184073) (lf 3342701) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 774706000279437342) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159329734856) (lf 963880277192065096) (lf 123159329734856) (lf 123159329734856)) (node (lf 1071986469458493610) (lf 9002839860469435924516) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 11074183301) (lf 7986913337) (lf 8560181064089500958776) (lf 11074183301)) (node (lf 31338833174537) (lf 105564055535656) (lf 31338833174537) (lf 31338833174537)) (node (lf 1564855) (lf 1135001672419213352) (lf 1564855) (lf 1564855)) (node (lf 9076770979996205891734) (lf 8707691939896383438856) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 5301985295) (lf 3391755) (lf 9076861048134287851600) (lf 5301985295)) (node (lf 91277957943850287122137102) (lf 954873077803057219) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535120453641) (lf 7896125292435443646508) (lf 44535120453641) (lf 44535120453641)) (node (lf 1810645) (lf 6789194530728616263694) (lf 1810645) (lf 1810645))) (node (node (lf 47832446984211) (lf 3342663) (lf 47832446984211) (lf 47832446984211)) (node (lf 101716973740181) (lf 9297933715856727310360) (lf 101716973740181) (lf 101716973740181)) (node (lf 130305886871693) (lf 8265105214304626065460) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638241477) (lf 7305739397988488773654) (lf 15638241477) (lf 15638241477))) (node (node (lf 221195) (lf 3506553) (lf 221195) (lf 221195)) (node (lf 3825639465) (lf 7379472335485979164702) (lf 3825639465) (lf 3825639465)) (node (lf 1744981) (lf 1135024762163740750) (lf 1744981) (lf 1744981)) (node (lf 139104127393965) (lf 1153040262869221412) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 11208302727) (lf 14020088513050675216444) (lf 9076843020541638803512) (lf 11208302727)) (node (lf 3154485291) (lf 1008913530458210348) (lf 3154485291) (lf 3154485291)) (node (lf 1153027620231119024) (lf 900825483422728232) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 5973385241) (lf 9002947931467330224136) (lf 5973385241) (lf 5973385241))) (node (node (lf 663567) (lf 3260709) (lf 663567) (lf 663567)) (node (lf 8781442908838841073806) (lf 1135019269370642508) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912455614661) (lf 7379517380278345973806) (lf 114912455614661) (lf 114912455614661)) (node (lf 1843297) (lf 8707745986390446866446) (lf 1843297) (lf 1843297))) (node (node (lf 118209782161559) (lf 3539279) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424759972) (lf 8264952076524132401176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 61028331806791) (lf 9298077847537477845046) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986798631) (lf 1153040261929697302) (lf 7986798631) (lf 7986798631))) (node (node (lf 122058542669966) (lf 107212584583192) (lf 122058542669966) (lf 122058542669966)) (node (lf 516157) (lf 7379508364282998194206) (lf 516157) (lf 516157)) (node (lf 102762974726248130400518164) (lf 1099008059705819244) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7449976881) (lf 8707691956389057855526) (lf 7449976881) (lf 7449976881))))) (node (node (node (node (lf 1597573) (lf 16577880243) (lf 7969876242132420296752) (lf 1597573)) (node (lf 55528894341157) (lf 878296495940796446) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575917) (lf 8265006123018195828766) (lf 4362575917) (lf 4362575917)) (node (lf 9003002018649834291348) (lf 1153003977105915912) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 109960357789828) (lf 140753999085758) (lf 9076770969544670511172) (lf 109960357789828)) (node (lf 90673421238059478307651596) (lf 1008913530995081268) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412670172896167502018) (lf 6641611587432091074604) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778333) (lf 9002803818478277361676) (lf 778333) (lf 778333))) (node (node (lf 14161207443) (lf 3391797) (lf 14161207443) (lf 14161207443)) (node (lf 401449) (lf 6641539518842936737816) (lf 401449) (lf 401449)) (node (lf 8560262142083443769540) (lf 8265105211006091182126) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892581) (lf 7674584206371291693076) (lf 1892581) (lf 1892581))) (node (node (lf 3825410071) (lf 3539291) (lf 3825410071) (lf 3825410071)) (node (lf 101717107859607) (lf 8265060162915189489688) (lf 101717107859607) (lf 101717107859607)) (node (lf 663631) (lf 9298077853035035983936) (lf 663631) (lf 663631)) (node (lf 15638249700) (lf 7674638258362913259556) (lf 15638249700) (lf 15638249700)))) (node (node (node (lf 2483134469) (lf 7986896983) (lf 9003074054247129382960) (lf 2483134469)) (node (lf 819750800901554310) (lf 954870333990141982) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4362592311) (lf 1134993975838097438) (lf 4362592311) (lf 4362592311)) (node (lf 122610110881943) (lf 7231916385199915925512) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 5167751181) (lf 3350935) (lf 9003074066341757288518) (lf 5167751181)) (node (lf 8707709976289488486564) (lf 105558351306816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1035945575462789314) (lf 7896026213243641315372) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6510321749) (lf 6125057700878335901710) (lf 6510321749) (lf 6510321749))) (node (node (lf 10268876933) (lf 3473729) (lf 10268876933) (lf 10268876933)) (node (lf 1482805) (lf 83568118530072) (lf 1482805) (lf 1482805)) (node (lf 44535388872717) (lf 8265042163909842763828) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315726437) (lf 1153055654958497812) (lf 7315726437) (lf 7315726437))) (node (node (lf 119307280507017) (lf 3408241) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339772813353) (lf 864777994169024542) (lf 31339772813353) (lf 31339772813353)) (node (lf 15034097864) (lf 9298167929425630068808) (lf 15034097864) (lf 15034097864)) (node (lf 7315693645) (lf 8560181053094384680996) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 1006706695) (lf 7852597337) (lf 8560226100085774745656) (lf 1006706695)) (node (lf 26940786647049) (lf 123158389325864) (lf 26940786647049) (lf 26940786647049)) (node (lf 1581121) (lf 1135002771930857512) (lf 1581121) (lf 1581121)) (node (lf 53332287348821) (lf 7674728314962298044424) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 783713206178758790) (lf 3195157) (lf 9076843038133824847960) (lf 783713206178758790)) (node (lf 105015240155303) (lf 1135017068199903304) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933703852101) (lf 1008900880974069804) (lf 48933703852101) (lf 48933703852101)) (node (lf 6510338135) (lf 8560081961807954444302) (lf 6510338135) (lf 6510338135))) (node (node (lf 84023517438318590189256710) (lf 3457353) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702322573461) (lf 783709903281045528) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510062301325) (lf 7527136373262611120182) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676901) (lf 9076626829067826954262) (lf 15906676901) (lf 15906676901))) (node (node (lf 14765162636) (lf 3375485) (lf 14765162636) (lf 14765162636)) (node (lf 3825541145) (lf 8264916051025648255006) (lf 3825541145) (lf 3825541145)) (node (lf 64327403610181) (lf 9298167936022699835476) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135037413930401964) (lf 1153049058962374692) (lf 1135037413930401964) (lf 1135037413930401964)))) (node (node (node (lf 13355835527) (lf 141304224719069) (lf 9076861034940148318264) (lf 13355835527)) (node (lf 7181033515) (lf 864786790463569966) (lf 7181033515) (lf 7181033515)) (node (lf 614467) (lf 963875879145439272) (lf 614467) (lf 614467)) (node (lf 103971162662587912732344344) (lf 8707908112678497615880) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 5435924489) (lf 3211559) (lf 5435924489) (lf 5435924489)) (node (lf 1450033) (lf 123151745400899) (lf 1450033) (lf 1450033)) (node (lf 119311039013063) (lf 7379562416274619760686) (lf 119311039013063) (lf 119311039013063)) (node (lf 123710025179345) (lf 8560226076996030562318) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 100615985488007) (lf 3473749) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002857885867424645268) (lf 8264961083723387158552) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 61028197523471) (lf 1135007169977630774) (lf 61028197523471) (lf 61028197523471)) (node (lf 15638257863) (lf 9076861016248450646038) (lf 15638257863) (lf 15638257863))) (node (node (lf 532511) (lf 864780748853870616) (lf 532511) (lf 532511)) (node (lf 1007677) (lf 7896017198347805163550) (lf 1007677) (lf 1007677)) (node (lf 134704470319301) (lf 6789032397843495747592) (lf 134704470319301) (lf 134704470319301)) (node (lf 7315726417) (lf 7674737338654227218470) (lf 7315726417) (lf 7315726417))))) (node (node (node (node (lf 1597575) (lf 8389566517) (lf 8560181059691454447664) (lf 1597575)) (node (lf 99517413499013) (lf 864777994168983582) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107757) (lf 7822320294045380313118) (lf 8389107757) (lf 8389107757)) (node (lf 65426915254295) (lf 7305649318299359805448) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 1138699) (lf 17249050849) (lf 1153051260133146692) (lf 1138699)) (node (lf 130304007577771) (lf 864791194952532022) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670172895966150788) (lf 8264925065921484406828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 778323) (lf 8707691942095406694412) (lf 778323) (lf 778323))) (node (node (lf 46732801122323) (lf 3359031) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879694508) (lf 7526983234382605828120) (lf 11879694508) (lf 11879694508)) (node (lf 8560262142083443769480) (lf 7527091336166825705524) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1876131) (lf 7969822183543728963604) (lf 1876131) (lf 1876131))) (node (node (lf 1677893641) (lf 3440993) (lf 1677893641) (lf 1677893641)) (node (lf 135801968418983) (lf 1008889885857792024) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510223437) (lf 1135012667535769664) (lf 6510223437) (lf 6510223437)) (node (lf 15638233288) (lf 8781442902787499622436) (lf 15638233288) (lf 15638233288)))) (node (node (node (lf 4630814725) (lf 16577880279) (lf 1153055656837546032) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 1008893184392585246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228309023) (lf 8265105202209998159902) (lf 4228309023) (lf 4228309023)) (node (lf 135804116164807) (lf 8707655911099364409352) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 13758472325) (lf 3547567) (lf 8560262142076933308496) (lf 13758472325)) (node (lf 8707709976289488437388) (lf 1008911876090257472) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1035945575395639430) (lf 864785691690139692) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389369941) (lf 7305649321597894688782) (lf 8389369941) (lf 8389369941))) (node (node (lf 12147925125) (lf 3195205) (lf 12147925125) (lf 12147925125)) (node (lf 64325255864341) (lf 1134990677302902808) (lf 64325255864341) (lf 64325255864341)) (node (lf 100344827885064449117683724) (lf 8265060178308352278580) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7852630117) (lf 7969732112650693017622) (lf 7852630117) (lf 7852630117))) (node (node (lf 119309428007061) (lf 3506545) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953558553) (lf 954849988058611742) (lf 35737953558553) (lf 35737953558553)) (node (lf 7718232147) (lf 8265096220299510841420) (lf 7718232147) (lf 7718232147)) (node (lf 7315497005) (lf 8560226089090658467876) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1543626759) (lf 1693418338862694456) (lf 1153035866164822072) (lf 1543626759)) (node (lf 57727112224777) (lf 864785690951942188) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197744817) (lf 954862082686615592) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332287348809) (lf 7674737322161552801800) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 95668115988614) (lf 3211543) (lf 9076897081329353392216) (lf 95668115988614)) (node (lf 131404458762415) (lf 112163272900684) (lf 131404458762415) (lf 131404458762415)) (node (lf 48933166948361) (lf 8265105209906579554348) (lf 48933166948361) (lf 48933166948361)) (node (lf 6376054815) (lf 7305739393590442262542) (lf 6376054815) (lf 6376054815))) (node (node (lf 87421443301523) (lf 3440973) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973625493) (lf 9297942723055982067736) (lf 101716973625493) (lf 101716973625493)) (node (lf 130306960629901) (lf 8265006136212335362102) (lf 130306960629901) (lf 130306960629901)) (node (lf 9003074085041038983332) (lf 7969885235038023893014) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1302559) (lf 3473789) (lf 1302559) (lf 1302559)) (node (lf 106115288719513) (lf 7379481342685233922078) (lf 106115288719513) (lf 106115288719513)) (node (lf 51132995510293) (lf 140747555692566) (lf 51132995510293) (lf 51132995510293)) (node (lf 7449927727) (lf 1153055656032239652) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 7305658333200028598407) (lf 1153060609204256988) (lf 7969885260326791331908) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 1135002771931029550) (lf 15772016811) (lf 15772016811)) (node (lf 1663171) (lf 1008916274136809512) (lf 1663171) (lf 1663171)) (node (lf 123709622509769) (lf 9076861008551869251592) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 401417) (lf 3408169) (lf 401417) (lf 401417)) (node (lf 3288719401) (lf 1008922877850550356) (lf 3288719401) (lf 3288719401)) (node (lf 119310502125705) (lf 8265006131814288850990) (lf 119310502125705) (lf 119310502125705)) (node (lf 141302345474265) (lf 1153035863346249742) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 6715326495144419672198) (lf 3424599) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424767508503) (lf 7822284261949826400280) (lf 65424767508503) (lf 65424767508503)) (node (lf 100949364644900102929465358) (lf 9298122883533751631926) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911015) (lf 1153056754604359702) (lf 16040911015) (lf 16040911015))) (node (node (lf 794649) (lf 900803493190197272) (lf 794649) (lf 794649)) (node (lf 417835) (lf 7379517371482252951582) (lf 417835) (lf 417835)) (node (lf 121510599237781) (lf 1152998479547695112) (lf 121510599237781) (lf 121510599237781)) (node (lf 1657385143260479568) (lf 8707908129171172032550) (lf 1657385143260479568) (lf 1657385143260479568))))) (node (node (node (node (lf 1597587) (lf 139104664461525) (lf 9002947953457562779696) (lf 1597587)) (node (lf 1026919682161262724) (lf 900809546275553310) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16980123837) (lf 918821190637289502) (lf 16980123837) (lf 16980123837)) (node (lf 103366625961301253300994070) (lf 9002749773083725561864) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 11476770955) (lf 141304157438144) (lf 8560262136579375169606) (lf 11476770955)) (node (lf 97318390243469) (lf 1008906378532118582) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834057990151) (lf 7822230229749414133804) (lf 47834057990151) (lf 47834057990151)) (node (lf 1827037) (lf 1153035863212032012) (lf 1827037) (lf 1827037))) (node (node (lf 10182981059645284720658) (lf 3522871) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1466419) (lf 8264852997332330070040) (lf 1466419) (lf 1466419)) (node (lf 5302214667) (lf 7379562419573154644020) (lf 5302214667) (lf 5302214667)) (node (lf 1892515) (lf 8560181044298291658772) (lf 1892515) (lf 1892515))) (node (node (lf 3825410057) (lf 3539297) (lf 3825410057) (lf 3825410057)) (node (lf 7010591510958326464662) (lf 9298113859841822457880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510223433) (lf 8265105220901695832128) (lf 6510223433) (lf 6510223433)) (node (lf 15906726091) (lf 7305739405685070168100) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 13221568645) (lf 16577650871) (lf 8707746009480191049784) (lf 13221568645)) (node (lf 57727112241189) (lf 1135014319085289502) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575583) (lf 864785690750451752) (lf 12953575583) (lf 12953575583)) (node (lf 135804116066455) (lf 7305739390291907379208) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 2080497675) (lf 3260681) (lf 8707908152260916215888) (lf 2080497675)) (node (lf 91276186993368266130636814) (lf 918844280247222339) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729259987013) (lf 9298023798844391161900) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980386013) (lf 8781388847497343172622) (lf 16980386013) (lf 16980386013))) (node (node (lf 1237015) (lf 3162439) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 7527046284777389129752) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912724082885) (lf 1008905279020580916) (lf 114912724082885) (lf 114912724082885)) (node (lf 7852564517) (lf 8707655918795945803798) (lf 7852564517) (lf 7852564517))) (node (node (lf 972878684850667668) (lf 3408249) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953542185) (lf 6420241643651337650206) (lf 35737953542185) (lf 35737953542185)) (node (lf 14295916691) (lf 9298167931624653324364) (lf 14295916691) (lf 14295916691)) (node (lf 139104127639757) (lf 9076734923155465437220) (lf 139104127639757) (lf 139104127639757)))) (node (node (node (lf 4764917767) (lf 1007731) (lf 9076770962947600744504) (lf 4764917767)) (node (lf 57728185999369) (lf 918828887084392492) (lf 57728185999369) (lf 57728185999369)) (node (lf 141300197695665) (lf 900819985864507432) (lf 141300197695665) (lf 141300197695665)) (node (lf 48934106505241) (lf 1153030365385375752) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 122889) (lf 3473695) (lf 9076897092324469669996) (lf 122889)) (node (lf 131403384971407) (lf 1008918477656555596) (lf 131403384971407) (lf 131403384971407)) (node (lf 57729796874249) (lf 7084360467899201519662) (lf 57729796874249) (lf 57729796874249)) (node (lf 15101321375) (lf 9002839848374808018958) (lf 15101321375) (lf 15101321375))) (node (node (lf 100615985504407) (lf 3359055) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702859460773) (lf 7527082313574408159256) (lf 134702859460773) (lf 134702859460773)) (node (lf 8707854107422429315212) (lf 9298059833138968330294) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7047274535) (lf 8707800033984021921814) (lf 7047274535) (lf 7047274535))) (node (node (lf 122606218043535) (lf 734173610880778264) (lf 122606218043535) (lf 122606218043535)) (node (lf 864792845495992472) (lf 7895990176750040891422) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 102762089264516544363790356) (lf 1062946277337956400) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040911023) (lf 9002803832771928522790) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 2751668233) (lf 1139544861982818492) (lf 1153030369411907652) (lf 2751668233)) (node (lf 24741897609229) (lf 900818892459933748) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115943860034904130) (lf 1135019264605519912) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123709622493337) (lf 1153003977374351372) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 10035389090457404407816) (lf 3440941) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 401455) (lf 1008923970718318659) (lf 401455) (lf 401455)) (node (lf 114912455598217) (lf 7896125293534955274286) (lf 114912455598217) (lf 114912455598217)) (node (lf 1013431976714764496) (lf 8707908115977032499214) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7896026205551489900678) (lf 3178841) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104703966975552176150) (lf 900803493592891416) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53331750412365) (lf 7822320312737077985344) (lf 53331750412365) (lf 53331750412365)) (node (lf 1908841) (lf 7674593222366639472676) (lf 1908841) (lf 1908841))) (node (node (lf 319523) (lf 954846689523949592) (lf 319523) (lf 319523)) (node (lf 1548467) (lf 7896026205547059920926) (lf 1548467) (lf 1548467)) (node (lf 134705007206597) (lf 9002650693891923230728) (lf 134705007206597) (lf 134705007206597)) (node (lf 1657384043480219696) (lf 1153055656166457382) (lf 1657384043480219696) (lf 1657384043480219696)))))) (node (node (node (node (node (lf 1138821) (lf 16443662547) (lf 9002839867066505691184) (lf 1138821)) (node (lf 1351717) (lf 1134990677303123992) (lf 1351717) (lf 1351717)) (node (lf 104466222563498) (lf 864777995108745246) (lf 104466222563498) (lf 104466222563498)) (node (lf 9003002018649834406036) (lf 1153002877594271752) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 110511187370117) (lf 17248936127) (lf 8560262135479863541828) (lf 110511187370117)) (node (lf 59926403915789) (lf 954862082686738484) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111747322053) (lf 1008923970718318632) (lf 117111747322053) (lf 117111747322053)) (node (lf 977398781112287384) (lf 7674638245168773726220) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 12013707411) (lf 3506479) (lf 12013707411) (lf 12013707411)) (node (lf 401453) (lf 711652306692849688) (lf 401453) (lf 401453)) (node (lf 119311039013001) (lf 7896161322331974303790) (lf 119311039013001) (lf 119311039013001)) (node (lf 843877) (lf 7969669061156398088212) (lf 843877) (lf 843877))) (node (node (lf 31337759301653) (lf 3440987) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015777091751) (lf 918817892102406168) (lf 105015777091751) (lf 105015777091751)) (node (lf 5436465225) (lf 7822338327135587500096) (lf 5436465225) (lf 5436465225)) (node (lf 7047028777) (lf 6789194542823244169252) (lf 7047028777) (lf 7047028777)))) (node (node (node (lf 2483101701) (lf 1103514964915290292) (lf 1153040263674527792) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 918841536971112478) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16980091053) (lf 954849988058923038) (lf 16980091053) (lf 16980091053)) (node (lf 119311441748119) (lf 8707610875103090622472) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 1155085) (lf 3293443) (lf 1153040265150922822) (lf 1155085)) (node (lf 103915460010125) (lf 918839888039215168) (lf 103915460010125) (lf 103915460010125)) (node (lf 98531217821735768159698950) (lf 7379517379178834346028) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1728715) (lf 6051198666989325418510) (lf 1728715) (lf 1728715))) (node (node (lf 117108257235091) (lf 3375425) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 864774695634141208) (lf 12282388627) (lf 12282388627)) (node (lf 1679437) (lf 8265006135112823734324) (lf 1679437) (lf 1679437)) (node (lf 1990819) (lf 9002983966861419020308) (lf 1990819) (lf 1990819))) (node (node (lf 101715094462613) (lf 3211631) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 783713199668396062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159329734856) (lf 1008916274136858696) (lf 123159329734856) (lf 123159329734856)) (node (lf 1941613) (lf 7674728330355460833316) (lf 1941613) (lf 1941613)))) (node (node (node (lf 13221666949) (lf 7986815065) (lf 8707755016679445807160) (lf 13221666949)) (node (lf 57728185999399) (lf 123151745089571) (lf 57728185999399) (lf 57728185999399)) (node (lf 12819226783) (lf 864786790262095912) (lf 12819226783) (lf 12819226783)) (node (lf 9076798002144061472918) (lf 9002839845076273135624) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 43433863667727) (lf 3408145) (lf 1153051260938453072) (lf 43433863667727)) (node (lf 97318524510375) (lf 954873085252239432) (lf 97318524510375) (lf 97318524510375)) (node (lf 57730333745223) (lf 8265060173910305767468) (lf 57730333745223) (lf 57730333745223)) (node (lf 16980353229) (lf 7231916388498450808846) (lf 16980353229) (lf 16980353229))) (node (node (lf 47832447049751) (lf 3375433) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025331) (lf 7084333434206809341976) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510062301381) (lf 9298122882434240004148) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638241445) (lf 7969822184643240591382) (lf 15638241445) (lf 15638241445))) (node (node (lf 12684796045) (lf 3539321) (lf 12684796045) (lf 12684796045)) (node (lf 3825639449) (lf 7527046288075924013086) (lf 3825639449) (lf 3825639449)) (node (lf 64327135158341) (lf 1135030259721961550) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135037413930598604) (lf 8707908128071660404772) (lf 1135037413930598604) (lf 1135037413930598604)))) (node (node (node (lf 13355786375) (lf 14020088513050138345532) (lf 1153049060304551992) (lf 13355786375)) (node (lf 3020251147) (lf 1135001672419401772) (lf 3020251147) (lf 3020251147)) (node (lf 1153027620096901296) (lf 918839882200645672) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6510288969) (lf 1153035862943596552) (lf 6510288969) (lf 6510288969))) (node (node (lf 5436219407) (lf 3309861) (lf 5436219407) (lf 5436219407)) (node (lf 8781505959783715651726) (lf 116553870327875) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119310502125765) (lf 7896026214343152943150) (lf 119310502125765) (lf 119310502125765)) (node (lf 6510338137) (lf 7674737325460087685134) (lf 6510338137) (lf 6510338137))) (node (node (lf 100615985488019) (lf 3375445) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424759956) (lf 9297969744653746339864) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 44535523106831) (lf 954863182198456374) (lf 44535523106831) (lf 44535523106831)) (node (lf 6912794663) (lf 8707908120375079010326) (lf 6912794663) (lf 6912794663))) (node (node (lf 253977) (lf 774702703288090648) (lf 253977) (lf 253977)) (node (lf 499763) (lf 7527082316872943042590) (lf 499763) (lf 499763)) (node (lf 119311307530437) (lf 1108015258624950299) (lf 119311307530437) (lf 119311307530437)) (node (lf 7449944145) (lf 9002839861568947552294) (lf 7449944145) (lf 7449944145))))) (node (node (node (node (lf 1138823) (lf 16309182643) (lf 8560172052492199690288) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 783713201077731358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389140541) (lf 9298023791147809767454) (lf 8389140541) (lf 8389140541)) (node (lf 1761367) (lf 6125057697579801018376) (lf 1761367) (lf 1761367))) (node (node (lf 900803497552822404) (lf 140753998954686) (lf 9003056050843736145988) (lf 900803497552822404)) (node (lf 90673421238059478307602444) (lf 1135006073083625524) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7822338331541218279556) (lf 7084333445201925619756) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 761939) (lf 1153018271025725452) (lf 761939) (lf 761939))) (node (node (lf 14161436819) (lf 3424565) (lf 14161436819) (lf 14161436819)) (node (lf 532529) (lf 6715326495137909162008) (lf 532529) (lf 532529)) (node (lf 7969930299079227113608) (lf 9298122879135705120814) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925349) (lf 6789194534027151147028) (lf 1925349) (lf 1925349))) (node (node (lf 5972893719) (lf 3318163) (lf 5972893719) (lf 5972893719)) (node (lf 135802102669479) (lf 9298077831044803428376) (lf 135802102669479) (lf 135802102669479)) (node (lf 53331750395977) (lf 954868679756595264) (lf 53331750395977) (lf 53331750395977)) (node (lf 128108541542600) (lf 7969786163542802956324) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 4630618117) (lf 7986896951) (lf 9076861030542101807152) (lf 4630618117)) (node (lf 1035927981531652258) (lf 963857187447791646) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4362592303) (lf 7896161313535881281566) (lf 4362592303) (lf 4362592303)) (node (lf 135804250415303) (lf 7674638242969750470664) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 11610988683) (lf 3416479) (lf 9076861042636729712710) (lf 11610988683)) (node (lf 8707655931444491223180) (lf 954868679756505152) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 963880284776317062) (lf 9297978762848117375020) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6510321741) (lf 6493992582353198022670) (lf 6510321741) (lf 6510321741))) (node (node (lf 12147957909) (lf 3522881) (lf 12147957909) (lf 12147957909)) (node (lf 29140480991253) (lf 954846689523728408) (lf 29140480991253) (lf 29140480991253)) (node (lf 59928551661581) (lf 9298059832039456702516) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852597349) (lf 6493992586751244533782) (lf 7852597349) (lf 7852597349))) (node (node (lf 119309428007063) (lf 3441009) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339772813337) (lf 900806791724859422) (lf 31339772813337) (lf 31339772813337)) (node (lf 123159329734856) (lf 954875276826361932) (lf 123159329734856) (lf 123159329734856)) (node (lf 7315693613) (lf 9002902910864219226148) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 1543577607) (lf 7852597305) (lf 8707800052675719594040) (lf 1543577607)) (node (lf 57727649128485) (lf 138549404860456) (lf 57727649128485) (lf 57727649128485)) (node (lf 11806208975238779568176) (lf 819754091852234792) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 48934106603593) (lf 7969876220142187741192) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 86871016292486) (lf 3277077) (lf 9003074076237361938520) (lf 86871016292486)) (node (lf 97318524477583) (lf 1135017065582231619) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729796874309) (lf 7896161321232462676012) (lf 57729796874309) (lf 57729796874309)) (node (lf 6510338127) (lf 8707655914397899292686) (lf 6510338127) (lf 6510338127))) (node (node (lf 84023517546404981246148614) (lf 3539273) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 7822203197156533583896) (lf 103916265447589) (lf 103916265447589)) (node (lf 130306155323533) (lf 864791189248278582) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443547845) (lf 1153022669743390742) (lf 16443547845) (lf 16443547845))) (node (node (lf 14765490324) (lf 3391869) (lf 14765490324) (lf 14765490324)) (node (lf 94298575369917379513745432) (lf 9297933719155262193694) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 48933972254741) (lf 9298167937122211463254) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135037413527748780) (lf 9003074047650059616292) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 11208417415) (lf 141304224719037) (lf 9076897063737167347768) (lf 11208417415)) (node (lf 11745468587) (lf 95662746656814) (lf 11745468587) (lf 11745468587)) (node (lf 680003) (lf 1008911876090232872) (lf 680003) (lf 680003)) (node (lf 123709622509781) (lf 9003056017858387312648) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 401421) (lf 3260711) (lf 401421) (lf 401421)) (node (lf 35737416622125) (lf 138546787237955) (lf 35737416622125) (lf 35737416622125)) (node (lf 128107132035271) (lf 864786791201767470) (lf 128107132035271) (lf 128107132035271)) (node (lf 141302345490649) (lf 8707800029585975410702) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 118208171532423) (lf 3539285) (lf 118208171532423) (lf 118208171532423)) (node (lf 1499191) (lf 7379562404179991855128) (lf 1499191) (lf 1499191)) (node (lf 100949364644900102929465414) (lf 8265096208204882935862) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15638257831) (lf 1153051257046138902) (lf 15638257831) (lf 15638257831))) (node (node (lf 794655) (lf 864774695835664408) (lf 794655) (lf 794655)) (node (lf 516147) (lf 8264952079822667284510) (lf 516147) (lf 516147)) (node (lf 117112149942421) (lf 7674476113383164837896) (lf 117112149942421) (lf 117112149942421)) (node (lf 7315726385) (lf 7969885243834116915238) (lf 7315726385) (lf 7315726385))))) (node (node (node (node (lf 1204363) (lf 7852433461) (lf 9002902917461288992816) (lf 1204363)) (node (lf 810742502000967812) (lf 864780749256523806) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953559221) (lf 7896107270340352737310) (lf 12953559221) (lf 12953559221)) (node (lf 52232641372183) (lf 7674584199774221926408) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 1006739467) (lf 17249050817) (lf 7969930297422576746566) (lf 1006739467)) (node (lf 95119232770189) (lf 864791188510081078) (lf 95119232770189) (lf 95119232770189)) (node (lf 1630279) (lf 7084360466799689891884) (lf 1630279) (lf 1630279)) (node (lf 778315) (lf 9002839847275296391180) (lf 778315) (lf 778315))) (node (node (lf 46732801155093) (lf 3408183) (lf 46732801155093) (lf 46732801155093)) (node (lf 105564995961004) (lf 711652309242986520) (lf 105564995961004) (lf 105564995961004)) (node (lf 8560262142083443753096) (lf 819754093462863924) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925351) (lf 8707691946493453205524) (lf 1925351) (lf 1925351))) (node (node (lf 3825410069) (lf 3473761) (lf 3825410069) (lf 3825410069)) (node (lf 135801968418967) (lf 1134990677303214104) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510223437) (lf 7896161332227578953792) (lf 6510223437) (lf 6510223437)) (node (lf 1925227) (lf 9002803831672416895012) (lf 1925227) (lf 1925227)))) (node (node (node (lf 9463472261) (lf 16577880247) (lf 7305793459875714990136) (lf 9463472261)) (node (lf 26940786663461) (lf 1008913529518686238) (lf 26940786663461) (lf 26940786663461)) (node (lf 4228243487) (lf 9298122870339612098590) (lf 4228243487) (lf 4228243487)) (node (lf 118211661586583) (lf 9002803816279254106120) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 13758734477) (lf 3383707) (lf 8707836094666878156880) (lf 13758734477)) (node (lf 1433647) (lf 1008913531800387648) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 7822284272944942678060) (lf 1646665) (lf 1646665)) (node (lf 8389369933) (lf 7674584203072756809742) (lf 8389369933) (lf 8389369933))) (node (node (lf 14295408773) (lf 3260741) (lf 14295408773) (lf 14295408773)) (node (lf 64324987297813) (lf 6641602569237720039448) (lf 64324987297813) (lf 64324987297813)) (node (lf 100344827939109294114947084) (lf 9298077846437966217268) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693637) (lf 9076536757075279380502) (lf 7315693637) (lf 7315693637))) (node (node (lf 119309428007049) (lf 3539313) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543159) (lf 963857187447570462) (lf 4362543159) (lf 4362543159)) (node (lf 5839151123) (lf 9298113888429124780108) (lf 5839151123) (lf 5839151123)) (node (lf 59930162339885) (lf 8707800041680603316260) (lf 59930162339885) (lf 59930162339885)))) (node (node (node (lf 2617368583) (lf 1693418338057388088) (lf 8560262128882793775160) (lf 2617368583)) (node (lf 31339370061833) (lf 900814494413422636) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115557171377) (lf 1008905279020367912) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510288983) (lf 7969885227341442498568) (lf 6510288983) (lf 6510288983))) (node (node (lf 1006739465) (lf 3277079) (lf 9076861061328427384936) (lf 1006739465)) (node (lf 131403519221903) (lf 954875276826345539) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729259970569) (lf 9298122878036193493036) (lf 57729259970569) (lf 57729259970569)) (node (lf 6375989279) (lf 7674674275065304383502) (lf 6375989279) (lf 6375989279))) (node (node (lf 100615582834835) (lf 3457357) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702591025317) (lf 6715425574329711493144) (lf 134702591025317) (lf 134702591025317)) (node (lf 8707854109071898132676) (lf 9298023804341949300790) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1892455) (lf 8560181045397803286550) (lf 1892455) (lf 1892455))) (node (node (lf 2080563215) (lf 3506557) (lf 2080563215) (lf 2080563215)) (node (lf 106115288703129) (lf 7527055295275178770462) (lf 106115288703129) (lf 106115288703129)) (node (lf 64327672045589) (lf 936838887815544859) (lf 64327672045589) (lf 64327672045589)) (node (lf 7449731119) (lf 6789194543922755797030) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 1122313) (lf 1153060609204256956) (lf 8560181070686570725444) (lf 1122313)) (node (lf 15771984011) (lf 819754099167117364) (lf 15771984011) (lf 15771984011)) (node (lf 1728707) (lf 1135017065582231592) (lf 1728707) (lf 1728707)) (node (lf 123709622509721) (lf 9003083039456151584776) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 663561) (lf 3457321) (lf 663561) (lf 663561)) (node (lf 3288719401) (lf 1135023662652096547) (lf 3288719401) (lf 3288719401)) (node (lf 128106595147913) (lf 9298023799943902789678) (lf 128106595147913) (lf 128106595147913)) (node (lf 141302345474257) (lf 8560262105793049591822) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 7895918115861830975622) (lf 3473751) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424633159703) (lf 7896071238244798824472) (lf 65424633159703) (lf 65424633159703)) (node (lf 100949364644900102929432590) (lf 9298167919530025418806) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577781959) (lf 6494001601647080685604) (lf 16577781959) (lf 16577781959))) (node (node (lf 6510092313) (lf 900827138058944536) (lf 6510092313) (lf 6510092313)) (node (lf 352283) (lf 7527091324072197799966) (lf 352283) (lf 352283)) (node (lf 134704738771141) (lf 6789041405042750504968) (lf 134704738771141) (lf 134704738771141)) (node (lf 1657385143260479536) (lf 9003056034351061729318) (lf 1657385143260479536) (lf 1657385143260479536))))) (node (node (node (node (lf 7158066364012550996100) (lf 139104664330421) (lf 1153035865627951152) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 900806791725080606) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058221) (lf 7822338308443889827870) (lf 12685058221) (lf 12685058221)) (node (lf 103367511432038939215151126) (lf 6494001586253917896712) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 13624254603) (lf 3162371) (lf 8707836089169320017990) (lf 13624254603)) (node (lf 130304007577765) (lf 1008913531129298998) (lf 130304007577765) (lf 130304007577765)) (node (lf 98531217821735768226848834) (lf 7896017206044386557996) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1810643) (lf 9002983962463372509196) (lf 1810643) (lf 1810643))) (node (node (lf 83418980840614172431630340) (lf 3309881) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3691421747) (lf 9297870665461944008728) (lf 3691421747) (lf 3691421747)) (node (lf 15772262603) (lf 7527136372163099492404) (lf 15772262603) (lf 15772262603)) (node (lf 1990891) (lf 7969930269934786052116) (lf 1990891) (lf 1990891))) (node (node (lf 5972893705) (lf 3162467) (lf 5972893705) (lf 5972893705)) (node (lf 9076653869361651925158) (lf 8265105198911463276568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 663625) (lf 9298122889031309770816) (lf 663625) (lf 663625)) (node (lf 15906726059) (lf 7674674287159932289060) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 10000375941) (lf 1112522164304265398) (lf 9002893914660080746552) (lf 10000375941)) (node (lf 31339370061863) (lf 94568939094056) (lf 31339370061863) (lf 31339370061863)) (node (lf 1581247) (lf 918828887084204072) (lf 1581247) (lf 1581247)) (node (lf 9076798002144061571270) (lf 7674674271766769500168) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 2080497671) (lf 3293449) (lf 9003056057440805912656) (lf 2080497671)) (node (lf 91277957943850287122169894) (lf 918844288233209928) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 40136939708425) (lf 8265042159511796252716) (lf 40136939708425) (lf 40136939708425)) (node (lf 1843421) (lf 9002749776382260445198) (lf 1843421) (lf 1843421))) (node (node (lf 30238650343447) (lf 3211591) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568007182266614972436) (lf 7822194189957278826520) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 130306155323595) (lf 7896161325630509187124) (lf 130306155323595) (lf 130306155323595)) (node (lf 6778560549) (lf 9002803823975835500566) (lf 6778560549) (lf 6778560549))) (node (node (lf 972878684850667656) (lf 3424633) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35737953542169) (lf 6641602572536254922782) (lf 35737953542169) (lf 35737953542169)) (node (lf 16309215443) (lf 1008922871206674510) (lf 16309215443) (lf 16309215443)) (node (lf 139104127639725) (lf 1153035864822644772) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 4765048839) (lf 2072701) (lf 8707908139066776682552) (lf 4765048839)) (node (lf 89464347826474012186542088) (lf 918841537910636588) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 869299194305118384) (lf 100060793061416) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 5973401625) (lf 7969930263337716285448) (lf 5973401625) (lf 5973401625))) (node (node (lf 3288457225) (lf 3490079) (lf 1153055660864077932) (lf 3288457225)) (node (lf 131403384938639) (lf 1008918473160097859) (lf 131403384938639) (lf 131403384938639)) (node (lf 57730333745161) (lf 7896017207143898185774) (lf 57730333745161) (lf 57730333745161)) (node (lf 1827031) (lf 7305793436785970806798) (lf 1827031) (lf 1827031))) (node (node (lf 118208171548823) (lf 3408207) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702859460757) (lf 810731501045317656) (lf 134702859460757) (lf 134702859460757)) (node (lf 8707854109071898083468) (lf 7822338321638029361206) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927751) (lf 1153035863883120662) (lf 7449927751) (lf 7449927751))) (node (node (lf 104464276177038) (lf 711652308504789016) (lf 104464276177038) (lf 104464276177038)) (node (lf 101717040857240) (lf 8264925058224903012382) (lf 101717040857240) (lf 101717040857240)) (node (lf 102762974726248130400632852) (lf 1098987168514752539) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 131407344877742) (lf 1153018272770555942) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 4899151881) (lf 17249001711) (lf 7969930296323065118788) (lf 4899151881)) (node (lf 59926403964965) (lf 900818886352986164) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926090784102505085681668) (lf 117653516173352) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 119311307448473) (lf 6493992581253686394892) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 1204243) (lf 3457325) (lf 1204243) (lf 1204243)) (node (lf 3288703017) (lf 1008923977362178134) (lf 3288703017) (lf 3288703017)) (node (lf 128107668906181) (lf 8265060175009817395246) (lf 128107668906181) (lf 128107668906181)) (node (lf 1153045214564942040) (lf 9003056021156922195982) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7896026205551422750854) (lf 3211609) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730989123407757334) (lf 7822320290746845429784) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5436465229) (lf 7896107289032050409536) (lf 5436465229) (lf 5436465229)) (node (lf 860263) (lf 8560036937906308562980) (lf 860263) (lf 860263))) (node (node (lf 1351843) (lf 963853888912908312) (lf 1351843) (lf 1351843)) (node (lf 1548459) (lf 8264961087021922041886) (lf 1548459) (lf 1548459)) (node (lf 121510330671253) (lf 5534689829625983565832) (lf 121510330671253) (lf 121510330671253)) (node (lf 1990771) (lf 7305739412282139934768) (lf 1990771) (lf 1990771)))))))
set_option maxRecDepth 524288 in
private def p36815 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24e2471c9cb11c54656402883ea3270eac59151918c6213b4257518f89de46363b6918691d318c427684b2915b041c20342cd915a23a2163c2cd058e101a8afd15f090526064d48980a317028c067518988e612ba8c3c473096146163b9877b05c545fe239917ea30715c445988dca30308d43ba8779112545fe3bd84b0a2fb1de4119517b821605d28bcc5a30df945de35f90eaa2eb1094874495d92ba276c4c85173826e04ac00f50e98d8a43a28b8c6c10c0945be0858406a2db1ddc8b5c473096945a6239877b0969459e100877b0469459620d8462a2c7233c08f516193b625728afc11f22bb24dc8adc9a9119d4566402882092271aec2ac48b5916a244a8abc9cb126925c63bd823292c7276c4b848b39166258a47dc9d111f5455687a8992a2a725c44ed89cca2a322c44ba497992f2266c48d514f8d92453620d81d0a29724e44c788e6a29310648825147926a272c4bf50ed8d9243b24cfc70b133e24ca8a2c6cb228710a40e85141902a104c432513f8f0a08247c8513d921e27044e9513b84de0b8a89cc76b0f151e563a188230e321e2a3c9c7930e1a1e5289bc9cf0f6622bc4d687fc936322cc4d851358832117a899c3d721dd44c620282eaa25702d40e8511b8406081420351138216007a882c26f0561330647589c91265241629086a8916f109c3e2887c885710ac2d186f90de21aec2bd8895113222dc4824b7d8f0a1fea5b5c1bb068a06fa566c42d222d236688f844e916f22dc5be81f311b12a66207840d198129f606581e491b343b488288d916d62e1459d842d076e0c3c42d87b3089e448c4948b5b115e10844e781cf10ce04e435a8b7e91b3231c8768a7d039a073c2a080b508421aa488d88d9021b04340f14a7da1da048c097812d11b1295e494890d93a2243246cd11b03c607940ad80c9003e0c3c5668a9914fa295c3d9842d2245231e23a84770d5122de5be857b1b0635ec6a591132256300c0e181e70dae10d45b790ed1962105418387b3226227344e789d3116e22bc45888d9118e243c0ec813d028e35fc8998d7d102644d4089812f1a3a0ec418f833ca26b07340dd80a700ee03f2899c1310b7207342a086a8a263216c43388630d6a20546be8d1d084243a2895c1e303ca01a4064912aa25f2014412512d8ca216cc2ef512ba2262a945508d830af643b4658830721e21f44449912b039a150405a86a9021a007a895cd4b154a2a846c18105003e04d409b812d1a3a35f40bd8b6f07ba20541d888350cca209482d51298b66187a893d0f70ff94416204840d220944963d9828c994f0c8464cc26f083e101a5bec57b194e326488d81e303ca4454034817102ce02ec06490ed03e60c3c4fb89f316fa2e1459d8b81003e43c405a87d103a207344498421026e20dc1c8912116b62dfc41288150ca2416a88dd0ed061e446a891c85b078220542278863223f43d4494511b83e607b488c8c1b178a0f0440a885b0f66218c4e789d313aa22bc45888b31252243c47f844f07de0fc419e828d0226029c0e64ca79af643b46588307194e444e05d80c303ca300a653cd8321da32c43d9841510b62a946bd857b21e21f44449883d106e35fc6538c0303ce2dbc88981d1039e43a42a081230b861aa2889c4211a3a205443189cf115e26b488987fc994f2a9455081e303ca44540348167072203245b7801f0cbe02d40e881cd084204dc4128d1d1afa0f1c40b905a920b329c4828d831af633b417e87d7018a43c48768cb0a1e3216c20a87b30ff226ac4d688b7115e25744e788670d1a43c2482d11b120a02ec0f29122920b446c64c8904a237446c88a911e920b10bc17d890503c6079488a806902ce034400380a301361aa40e881cd223a10842f7855d0f4e4484227892d116626c43fc87d703e62df2890c3cb07822d6a482c42f120a0f2c1e081ed22332c4c5f2910d8842357609781ce994f35748869119223e448c65383b72241448e0f680c51825448664c8904a23f07b45ea4c998812103464c490585f6113c49388b7120a07b460987d721da0b0c1328bc4a21b360c6bd8ced1a960bf4062843321da44346584d5d83c6079403480bb01a2001c00b801b0146026c3548d5d1b06352c88f815f1afe20cc8908131039944866bf8d7d0b86204c3288807101643526aecd5d223f05ec2dc911d83a20734210813aa23707cc5a44d5d9aba4466217842d19c9357665383b72232069c0e64ca79ab233946ae830f21da44346535119861e44648768316a2333a140748e2b034a073288bc31f06f544560ae81e2a2271e1463251118e861e2a887c74f0925442e47080d5939223aa069c0d3001e0352215c42b0b461aec2bd8899221607b46bd80c321da32c418388950892360c8868cec925f22d44974909916a2422885c5a30af6226422486bb0856442c18790ed112a112c5ea8c1318362f14062910d8f66440a885c44b1805442644a8d82993343b465881f308163262883c161037d44168768c990826330264cd0ed039e2cec0978c98a2071f5c13287f922030b0c4d590ff93b6241287ec105003d43ee2dc8606a1f31fe443390f7935a43d64e889cea1e7276c46c48df9336237a878c6910ae943be20b845e933f27244cf50ed816e43ae21281d0a1d304c40e750e78e3e1c5c0f1815f02ba20fa872c2fb0fae1fea871c51f0aad) (ReplayFast.packedGroup 6 0x12c973824704863e7c7c692eb1d06075c9768cc11f7a0ddc42092b70c323eec7df894108ba26a41f188d706b2054c0808f0c9983012c0338fa900ca083c0318f33097a018475b81d725da3df466092f388ba3efa978c83f0ee24752660c1fd08d2012c002800f07c60f841b7832107161084203829301720c4c29382b70902330411452ef931e23c2976c181036e06c47d98f0d0c26040495d52eb83fa11a404b852f090224e4499898f139223c444f893d000648b42528145018a08a2973c4bd08d21f847dc8fbf25d223cc4928945256e4b9a974d2c125cf21fc7de52e5854a02e429385531f4e00a424052e3800a003c3968fb70e620a947d385530171189e31686270d514b8613c82cb0fc23ee296fc3911f794b760128f0d020a00a47d38471257a008407a80dd1f1a3adc04d801f040a080c0e3840703b60b4c92952db8572089296cc1fd0eba1c2a96bc86b0f921c7c41052d588d21cec2e684828c8f48ec75b46458c8a1a8c323517f80e645fa969c67325a316e432152cf8b9e120a966c46900ba12f430c92cba56e4b2695c814ea58f1d3c2fb9214a21f11c488752c5809e053c0008082a587062c04152c186ee4a9a95fc853109a3e7c1ac8fbaa57b009c0118e82a57711ac252814d25734a7c4a052b78ec6186425252b5931e22fa959c1ad00c6023a1d2c77700ce12ca1d1c3a308020e92958c03724a147960fd91e4a55f20841928824a54f07f495352ad887e44ca955c63109654aa60fe8245044a489c04152a78eba016c11352a588e612b2951c1fd0202061c1b88227029e4a86477929f9352235a94ec50b01250db603684b086d30db41fe8368a5371ae494cc6d90df925c60398970a52f04c43628606a52b18bc25652938b4620a2948c4fb251f1d143c5528da51634a420a8c96a517103c205840d19454a2634e9287888a223a0bec0370112003c05c417982fa00440bc528583fe010410b528387860eb41de8b68a5030f341e48b5890531ae433d86fc904b20a438888248f9f005c058911c8f9b1f3c38787cca4ff1bfc2838700a4fb216c35b80ad23b61ee4146927b93aa23fe4d988fea4f3205440b8d9aa4ef16642c68b86920724c4481527591d624f411280c5245d49ce13282c2843f1d4c10f52718bde1aa2937c58d24db0c1c878526b900a208a934c8050e9e208a933c3fb24cb1b740f25263870a101a930c0ad1d3127b636d86fc93bb49844f681ed13b949860f381f3142d497e220839ca4bb04140bb5113a226101a778c58d1de1414682690510fc2413a92dd25b03ce07d45ef525b96a649660f78b0a9de303143eb8ef09b6316342d085991b613fb62c685a11729083e3ad875d1fd900b60fd802d050e083a92bc1050275495604d80d0a4a7026c0665251813602e2927c6e303c9493688d8407101a0caa925c805104d49265a181e71799043608686a8846b1de411a453b887614ea923c0d104e2026c159524588e21ae435d8494a2df10fc2314705a2de078a381c7050d3a1c0a491c3f91262248a48cc9c11231490e36281cea33f11c43a9919f02561252920d23f248207e40f78b10a48348fc58e81ed16f148fe0f381f503e6303291ec6dd0df948ee04d80cea473080c138801ea46f0dcc11352358876117a919c2b70fbd48c60098728a45f1d9c916c46b094548ae915884f109a4172915d06f10a64352914c321080d415e422884320ad489e06a88b8a44b272c45d52238bce1aa2910c93d139222e290fc0d300e948760088017019d486e13782e0a433176c90bc9d312d727044b550f990b643e290ac4710a0200f4249521388d607f4475893d044e20cc25252118e9221ac907c7c721da1f22906c4ff0f15482e3b4878ca4130eec1e58d4aa40f07ec8a58212a40b1e0c63252038cf62272900c6cf0dd52cb65998589165947fe217844ea3fb274c4dfc855116322c44df49cf881e218a457c9cf115e26f48fdc78510b147e63588860a3ef11a4240449f88d6127a8fac9c9127947ce0fd820e90c7216c4314e8781d203dc07a8e8690c3216c43051f190b6104c43151ef8ed21e2a8f6c4690e62133c24051eb8332173c5cd51e98fbe09bc20351e7852a101a403c8070d51479619887330062084240fc81f10f1478e22581e2a3c31b8c2258890a22b110c88a51df8dbe20f444751dd903a206c39451db882a1ee443351d9887e1b6c44c888f0ee2107435e887b0f3647328eac6db23a914ee137831105cd14d629a86910a75475e35b87b121f1475644c91d3887e22428e8d15111b5473e363887aa39b21e443d88050e921ca2233c1ff00761d441ab821c88cb119c1fd84648127024c0028090a397018c04851c9808e123a451c003114622828e3c7a10a49471604f8541017112d603884b4a26b0c4489a44b588e618f43bb84b4a35f18f48d751c38892224a8e0c745091946fe3a3878ea37b1ccc10751bb840246ea474c47311d146ee1c68232a373111444651b78bf61a12468c8e7023222a645488d0a36b13bc3c951b38c5e12ca2f6c5ed0bfa1aa28d8c2010ede08c28d7c39b232946b63a1878ca3571ddc8d4c805072220fa194c329080d469e190839ea34b011c09d51a3802e05da8d0c10502f546462399190a33f11c40ff8049003d46762dc86a886bb0d2c1ae8406a337272c46651998ea601242485197931e)) (q (ReplayFast.packedGroup 6 0xddc30c92b7128625044c789a911e2235c1148151056e0754929532180ee1dac990933aa6cf2034203533b8f1a1e4c3a2850ea6431dac1208f8d048a3e7c99d932108ae1174228925505ae0b249b3532184823e341228f9f26420f6c18c82d326e20c6a9b3c407101a4d9c41f53718ed632643c9880d0cf220fa99dc09b070a0e2c660831b08ae101c16480d0a64309147cf83e107c60c841208f8d07164b0e660831aa3470cb41a883531e1a3eec2ec8101023d0dce1b98051009a3df475b936d26d11c260748e828c6b13cc3c94373a3463ea499086351f7a4cfc7be876503fa4b0c79993711f66067c04188bf131e23c411383731f3e1c2499d8fb6a5871d940fe8377044e23ac4e488b925854dc63b6847326e14c863b6847300524c829b8c4f325554db616791b0a347014c31a8fbd267e3df49a38f3325ba18d47de8053267e3df49a38f3303fa1d8c07a8f8d01ba03a475b8e8301364dbc0418181033a06547cf8f0d038e04148d1936d1285468e23584a52346183c0ed80d102f60b241c18406a6df07f445f936d931e23c4112936b856e03428d1c46b094a183c8d180cea68f11ac1bb92b726324bbe9778942a67f4da48d89323859e4c1606e8eb68c6b1dac99c86348fcb154c24846359f6e1f947be8051260a3ea48d98fb30c6a4c8c7cf819f0e12020a31ac4730ed6008401492bd1f4e1d1427484b3092218d431d85518aa2150c3545323a3663ecc02881a32646020a994c6350d514c163f28f7d00a23edc3b593291f664c140cf934701054cb604180251e194ca63f28f7d00a23edc9889305010606040ce819503163e7c7868f33267e4ca2982c8bf260a263c1b7932ca63b1d9c235836f07224c6479988f30c2624944a284a4a49717647dd47e58ed608043f28fa923663ecc1188233269a0e3c1ca839b1f4e3e7c79984690052068c02780831176272c49a924b25aa120c07a8fbb0b8a3e343a188051042108c16351b388e61dac27991b28fcb08047db876b08d6014c118823306de0e3c1cd8f9f1e6606443f2808300024c447d98613029e235c4d48941041e12947c6875f01be3ee416f8eb68fcb014c4608925128a083c7c680df0fca3ada107c20f263a3ee43af922ca6d303d47c653678dbe22429b2d3651f7d0a561648295014209e29b2c45d24054d8e0d383dea6c31cac995535f8e564c6a9aec165037d4d6e39d8fbaa6b3014c97453579012101a9aac76d26a14d4e1ca8399080d0f3e435882324060cb422683cea6a31cac3c651e79396268438548738f8e1f2c43991e6a40721ac9018820a69f1d04995534d8eda13a4947534b833e3eca9a4c60106b2209a9a3c0291f4e1d143c65345a5e60f829a1c35926830654786533f8722062c799533d8e221e3299dc76d26731d043c652378eca48da99bc79b0f954cd62248406a6670e3c119533188d200a4241532f8f361f7a996c8f1263146860d391a0a61f11c4987532b8ed61e32994c63323414c9e402886b10411c2645d89cb126a1c248c684e91f4e11a4014848309024b542e793250b8a14bc7dd8f0d1f7a3a0c1ac8377007e3ccc0d39256a64b11a4992470980a207f445d88bf1396263c49a88f1044e1c243b28fbd231a13a47d393258052120c96a85cf24963eec1ac8f0ca64722ec4e58935117e263c478805110963efc7de932506de0dc4991863d1e654c960fe82270ec24c32991c76d08e612cc41f84e9100a3e9c98f8fbaa6433e9c27484b0a44b489449a531f80524b52925c02909064b542e28fbb0e86492a3f2c2df0fc94c7610782cf1f7215b475b530f808e4c3a98dc76f0f194c660fe8767044d46ee3b791baa62f17142fc84831f4d4c5610082328fcb1f947dc5311804200a40129310a627112c371888ea6233c347d385f908e21d14987c4ff09254c163b59304a61b21fc7dc530b88d620fc43f860f1f721d7c252530988d607f43b38227094a0dbc307883ea60b1d9c0fe846b1176230445f89cb124a263c4d0894511e21294112860f056e4c12983c94325de0892982c83f0e3e1ffc3ef870b0f323ee2981cfb9260321fc7df52e988d61d8c30884a4841f0b448d8415382a6083c25b92e91c2e019c7d484c71f664bf69639300a5d303742658eb700da3ea2107c15300964bf470b806700c601940308fa91e663df41078eb708d6075c97482471f3e4bb404985011f66063c30984a52576250408089a91e1a235c0a8836f257e0f7a974d2e91f664b1c28093019f76213c7cf92ff836e024a97ecfb701ba03d475b8f8d00d21f847dc8fbf05ae22148f180d2a5f707f44758225056e034c97cc44b0dc6078a93ac1fd24e94ba60fe846b0c2612944a1898f11e2089415d92e8a5ef001400a92f58e9e17dc24952e99f724ba47df41539f6e012c7d381531c2e037475b806b00da01a47be8fa91e66092497352eb8492064c0418fbf117e263c47887e125d23ee2660c2a10526101a0c6d157127d054e0a98fa700663c34025806500ce083c0318f331efa00040308eb703ae06347cf81b10efa038c7c680930a1a4b847dd802f1d063edc4208fbd1f7e117466052e1800a0044950c5fb06b204ea660c013001e0f8c1f08351068a0e2c203829325c209d4189418d83fa06341b8824702964a8411341539f4e019c7d484bd00c23adc0328f7d00c63ccc10784691f6e) (q (ReplayFast.packedGroup 6 0x3df475b8767246e492c9bb8fb30c2612944a089a911ae075c0c7815106de4d12925c0611d6e038c7c647378e6e48547d3523783ae4bb2114cfb5045201e23c8c7170f1908a69b78e171e66062c94e8f331f523df43b381fd222611ac02582291f66184c2528943131e23c4925831381ea385a114d29d00ea3ccc7d48f7d0ece07f4235804b06263ef430c92b706ee250c4a0898f135223c446b822902a20adc315c1d501a50c4e70b80f51f1a03a47419311253a01d479987911f523df43b3911308d6012c0028011246e183c31584a5127e250c4e5898f126a23c49bd8f0d038e4c5c09d834506260f84228840703c60b24069431383fa0dbc96183d104520adc189537b88d612944a089a911ae24fc4e588cd0202053c1b78119065a0f7a91bc76b0f22444c0029237038e4dec009800f07be0f8441f834508a21c7c6608407059209e29bdc013001e0e2c1c292c3080e0b2413c831301a61e8c22e91e0a46f48dc96192510d92073c22b933b88420f8a3c8ce1726f63ea494e8f7d0ece07f470b911308d6012c79987911f66184c2528943131e23c407a924b9f1a492c7de837704523efc15b92c988ba0c62925c76b26751e46799818108d64c440da8f0d02024df4041824101d23e3474187911f7a186495b837725911e460da8f0d020206043b3876b26fe48dc30786730cee19e495d879103de492c6d452378ed648da9bfc3d525860c6a9bec1b51e1a3ccc0c0846b117623044e58925119a251495b8fbd0ed60404988811b0f1a492e3a2874324963e9a94ed29d1c2d4dce06e8e16a227444c9b953778a161e4a9b9cf9f1f52012c70b93731f664ddc7be825f1e664dee0349304a6f3112c927425f8c26097a9bbcfa91c2e4dcc3b7933aa6e73e7c025937300de01a47be8eb7262206743b3824508d64aa404182b70576230445f8fb9124a263c3b4894511e212943b293190c1e3ef41b793758fbe1c7c41f5373a6223e7c0258f33244e4a747be52278322489a98bc737262d02f605e8002a6e31d7c2b6922ca6df01a49add3051c2d4b2e38f87de84bf11ac12f43758c320dd49655325887a077a12fc24504bd489e1228083244e024294ec06b2609097e3b3932501230dc498c40799f6a01e470b93690121040e0d980390115024603c8e171f6a3ea4235911326de4a7404880891f66140c0048021007200dc7d38f0d1d06173c08191bb04be3df402f8767094a24fc4e5893526b611fc2418fbb0a4e14bc3958fb70f1a1c5c3e3886b1f7d040e03c8e171f6a444c9b7808900723c3404885031f4e4a747d98f330312040a9b7cfb500f2385c8898181035606dc9b8808d0a064dba9b8c0791c2e3ed488981ab036e060401e936f82063e9a9b4c4730eda13dc2585361840225c29adc021007a4b547d3460d80720222304c6090d3e18329aac1d71d6d4d467868f9f1f760da419a8b5aa5bf1b148a6433f83063c3212fc60f0c224b7c0bd41039f6601e470b8fa908d63ccc02e861302061d9c252893f1396233412f8089004200e419f8f0c84bf184c235805d094a24fc4e588cd03623c34080803304bd040e7d48fb31e66184c02e8fb500f2385c2358f7d020608043b7823303620dbc1c78f0d1f7a0404965534d8e86482a47bc02f067f040412fc5cf0235040e7d48fb31e66184c02e8fb500f20ea42358f7d04021dbc119836f071e3ef432292b71662250412f8843135223dc7dd88d71366053c488810302020cfc786835916c54d2e370933f887a079299ec47109254c9697784a4a227444c7cf53218d8a0732889d1130f254a3e20282e0a46f4cf441f51b3856e0c528d8d2531d6d444e2858fb3109621447de8fbb16d71dac8d6499f8ede234e281928e900300cc2e781010906053c499820f9392234a03ccfb500f24d5410747e586e2089a3ccc47100861f92107c20f2696060403c872b033a3e7c074818b032a3a0c7998f0d020a1cdc01f930f02763e9c1ac935a8e6f17e42fd935b1f4d1c26319839102f113fe1ac85fb104d083e7d4805300f201dc10780f51f1a4cfc7be82451f3e03740748eb71d06026c27f93611f7a4dc49a88f330e361c747df845d0f260c6418d91130a1d13fe1228f9f1f52014c27f8fbd26e23ccc0d7937326891c1e164840689ff1cac3b5934f0f223edc27f87371f4d083e7d4805300f21cac9b4820f257a4c6c7be80dd25ba3adc799937126563ef21a8c351068a101a107c05300f21c1c041870911823df449291b1128a083a384c053010622e44e492751d6e4dbc04d87088ecb07f491b437381ae3a0a03cc0790e1101ee653831a80f30dcc03d933f1efa07f41208f8d26421db49a68fa700f23ef43b2863501ba3adc04d80d11f663ef416b8fb90f1a11a43a187411f763edc40092d50f32267a49cd15d090501e61b99321269a3e9c99f8f7d04823e341228f9f00f201dc8d98fb3264a24e44c788f116d64c12961c385071633025b5d2f323661db40fe9255056e0b4c16b8fb90ec24cf4114836f07b60f8441f92c30c7a2daa990c373267e3df41208f8d048a3e7c03e807900ee3ea406e8eb701364c847de93711e664dd47df845d0f264cec18d83190a1e1c6c38e911385420a4c169804322254dd67d48fbd26e23ccc0d793451f523ef49b88f3326e70e0c1c48cc124aa0b24203845706354dc63b3846b03fa) (ReplayFast.packedGroup 6 0x385c03c891f1f7a21047df8fbb26fe06bc08285fb06b21a1409d88250dea00fc8a1491f8546191c1e78f3300e208d470b8777072249d448f42a38c8e0f3c7998071046a06bc70b8079117622fc15189cb131e3df44d0893511e207f43ae822706de46840bd8f0d0012009496b8fbd08e601e441788411f7e3eec3d48fa709ce4bd23d4c07908d21cc4240870b0a4e1e5c3d48fb70e924dba96bc07123423c3403c8777254646542738fbb1f4e1cbc95ec5d9236311a424143cfa3623ef470b8235079e01e44208fbb0316020c48f80250e321c3427f8f0ca363385c1e786470eee062c48f43cf8c8e11cc03c88bb117e272c4c789a111e20a8c7be81fd0eba4b0411292a71f7a0dbc3bb9195107e3eec3ff872f26023ee415d87d31d6e4b640368469271e12ca151c8bb139624d411a864708e60c4c7c68e1700f20804039877b096625c411884e7071e0e0416882c71f4e3ef47dc84690e6200a424185c50fc221047db8fbf1f761d2415192d6846b01e47cf938106263e3470b83cf00a2013c0268f7d1e663adc1678234879f191c3bb83cf1c2e067448fc64708e60c4c7c68e1700f2020c0148025257a3e9c78684e70bf24724259855325c6054a1e7c3131f1a385c03c83cf00a2013c0268f7d1e663adc16793ac879f191c03c88bf131e23c41e793810eee1f9603c93a726020dbc1cd8fb91efa1d643b2c1fd044d0f3e3238e171e6606441e7470983fa1d743f243cf917e263c48f88f108e601e442788491f763ef47df8777100a4e9c980836f1f724a9c7be807309661f847db8749079d191e70b8fa900a6191c03c875b08d61c2430784a5127a272445c92fb1286263c478893f139624d41898f8d0eca18cc9d98fbd10823eec7df845d25ca3df40fe822706de4d0c1ee47659c2e3ea4029864700f21d6c23587090c1e129449e89c911724bec4a089a911ae0c4c7c68f330eca3ef44208fbb1f7e11741f183e106b20dbc786818525891d967998e171f52014c32380790eb611ac384860f094a250c4c788f1127e272c49a87651efa07f4112818b23610a563cf8294a3630adc03c875b08d6385c02984a5127a272445c893f139624d4041802100024af495d93a903aa03048d852fb830206d499647659c2e3ea42358201071e1de41198373800a01ac75b93a906e51c267d486470eca3ccc0d787091f7a385c02980790eb60c4c7c6877d10823efc7dd845d25ca3df490989c9117224cc9d981951e1a0d6408285fb0d0e469428852e5871a0f823b2c7091f7a3ea43238e1700a611ac95b8619127a272445c818b01062cc401281b51e191c267d487652602191c38483910dc6112c0d783131f1a224496ec45d07c149d68d0934098bf07f49b882bb260d1d961898f8d1f52191c3b28f7d1e66385c0c58c5f0c8e385c02980790eb611ac1898f8d010600840148025257a3e9c78693851f761cbc7df80dd1d6e4bec04d89c912664b94913cfb70fc24c3262fc1fd1c2e014c03c875b08d6230445f8925131e251447884a3044a4c0491347659e663ea4100838f0ef208cc117844900d60b4475b8fb90ada31fc62f814703be2eca323c0791f3e4c0c7be86471e661d9431993808ecb4c0c7be8f9f1c2e014c93a88bf2762263c7de88f10ec949d67cf8e17033a3e7c9818f7d0c8e3ccc70b805300f21d6c96e93b300d224cc75b89c924e94ece70b805308d64b74041800527524af29d8c1fd00f21d6c23588c1117e24944c7894511e2128c113822506de4e9c3b892278fae3ee2323ce1700a601e43ad846b0322489c1b880910042000495e88ed11e623bc4e58925135224d44a288d72752128c0a581d50186191a981cf9f00f24e0403c875b08d6385c02993030c1e12944a089a911ae24f44e488b9127e272c49a82011f3e18cc3bc8f3303224b14041836f00424af49d48232a6073e7c03c93031e664ec49c053039f3e385c03c819127023e7c70b805306263e3498189251182020c0148025257a3e9c78685f90ef201e442793a71f763efc1cc8395100a1d3c4108cc1112e0c6a981c779040225149d5823100d63adc9b89302a5bb014c96e53b18ef24ebe1cd93a6a75b4e0411ac06f04020e6c11a53ab859e0b4475b93711f714ea61898f8d1c2e01e400792e325ca054a9d3c079109e20fc4028fbaa74b1d2499353a3a73a01e29d0d31727394e669cc8078a73f01e41008971071e4e764238fbc833700940cd8082a5bb4b74041539b8c2612929ccc8531f3d4b6e0fe92daa72f01c42575395909e3eea9c6c051271a08047be539384020e3c4b853918d3625d64ba89c1130d4e3e2738fa6a71b01440278f7d1e660e344b8538b813e1aa29c4c06d22d54e1e4208fbca7074d1c9c15385900a4d263a79348a6671de499948c58aea02644af89d111894e0e98b8fbca70321247de5317a62e01e2994c07910924ca29bfcf0d004a4df60ca8082a6e71d243cd936f90d61f1a994cfbd262f3efc988c87f0fd23ee2987d22501054bb60808189029d18ee31d93288bd717ac35452a388e601c431e84b2a497016c951520d8eda12c6239806709611c260d7870892431d144904fb58db61c0203ccfb500f2444e25b8792924317e498743f993b624841fc42298e8a483203cc079045201b475b806726e508a603c804b1f6a3ea423591130452018c03280611e66)))) (q (q (ReplayFast.packedGroup 6 0xcc03c81b703fa1d6c2358227094a24fc4a189cb131e268449a88f10f2e0dbc1f087a904864bcc7c647a9817a18b47d38b310c663ef441787a88f2f02f43168fa700f21cc42358935090617142408527036e4c641218f8d0fca0e241c183751d063efc29787970ffe3eda3f2c0bd036e4d12113c0bd1f6618b47d3803300f21cc403181b708d6183c113836f10660f7c1f0817b1f7a0cb407f880525e21a142e2915e844f04f403c8785044d1e5e03c8731017a268449a92d909021e5c29383751d0614bc7db874910e5089e0fe80790eb61f9411347ff8e9221ac3ff88208fcb02f47d992c71f4e00cc03c87310eb637646eb88ed0946272c41689a1126a1ea63d48fbe8c5b00f428092b2895b054403c80bd00ca08d47de84ad017a05440328fa900f206dc31684b7097a023c01e8fa68c5b02f40a881b700ca08d47de82011e1a01e47d4875b10823eec9638fa70baa3ccc080861925764b341b7822d07be0f8420b83470876101c16c93548bab02f40328235036e08041c6822d04661dd414a862d23850a5605e817b001202220a8c15110dd054e4298fb282a33e7c03c8fa9017a054425e8fa7258e4e520a8c64b1f3e3c3403c8fa90eb602f46ec8dd702a23ccc0d681531f4e1cc44508f7d03fa091c4248fbd0c66128c3f282270ee20dbc7dc87e9052a3e32251c03308d623b447989cb124a24d44a284a2852b01e44278fbb100a3efc31980bd035a018c0bc93a702f621fc38e870d0012042c22588811f7207943f08fb701160a54901845b080d128e2408483094a128c2ea85c90da6146c34d89750c3d228605e81511e6601e40318f9f06e64e02315c0890737001c0684375998205f21b9c201073645f20a9c0bd258e14049a841519f3e3c347d480bd02020dcc7de81511efa0194189815282a301e4123815086273ea43bc831286e711ac1ba4313840208cc118836f059e4eac75b894103ae26a446b814a82a73e7c9948f8c82a301e423580bd268e1c244278fbd11da3eec4e592c7126a3e9c398803325ce120c7db85c5274a3efa05ec0791c2e054c12e8f9f017a014c9c68fa8817b385c03c815304923df405e83131f1a0804039877b264608c205ec0791c2e054c1248f7d040209747cf83131f1a228470b818b00f23ea43ad846b1c2e132c05e860f094a24fc4e5893506e6385c03c81531f521d6c23584cb017a183c25289411352235c1248f7d06263e34982860f04020b3c116836f0c5605421b9c0791c2e054c12483731ef92286799838d00de08b4167935a817b02f41898f8d00f2385c0a982491efa01bc100825d1f3e0e34991822c8f9f08041c78779045d02f670b807902a609247be929d1e6601e470b815304923df412e8f9f046a3ef405e84ad908e3eca05ece17031602f2151c201046608c41c082c6817b385c03c815304ba3e7c05e8f0d036a3ea423584cb04923df411a8fbd256e25044d488d70c3208043be8a01170214442fc8047054608c4116870d06de12540a780ff003e124e36487ce85473ea403c8e1702a609247be83131f1a0b3c1688eb71f7215b45c940bd80f2385c0a982491efa4a7470b81850202009403c8fa909961d6c235815304923df4100825d1f3e0c4c7c682351f7a4adc30c893f12824aec4e589a91142235c0a7836f046608b43ba82cf1f723adc2b68ae9017908d6100933282a7385c03c8235096e135c26584df1f4e3ea47d9847102a6012c028804f1efa3ccc3bd92aa82a7385c03c823509ae3e9c23884df1f66132c7d484b702a617e402384930e1a1d3c7dd84ad0c5e4e1a0a9ce1700f208d426b8fa709be3ecc2658fa9096e054c3188471272d054e70b8f0d00f208d426f8fb309963ea425b8f33020206140a9860f0c5e3ef4151814f11ae26a447792a722fe3df20a9c0791c2e08d426f8fb309963ea426b8fa7096e24f403692f71d6e3eec3978152927b01e470b823509963ea425b84d71f4e11c425748eb8eee4a520a9c15301ae1d2c3cc8e82919b264c45fc9d112d108d670b92711efa01449388f7d127a23ac45f82351f66385c03c8847109a3ef47dd8fbf0c7a201479988cd1e1a4afc9c28fa700524bac7db874910d6208a938c93d11d608d49cf8fb2919b064c03c80250336040445d89cb10fe24d44668fb922863e9c93887e11f6d49c63a7932710d61714934832d023d450e2348731259d24f647588bf0c1e08d47d98e1700f23ea4235875b00a6129449f893d1396272449a88b9109a3eec0cd8f0d00f2211c7de93851f4e1cc401480830cca120a45fc8eb046a3ecc70b8079108e21347de8fbb1f7e247c7be81fd0eba01448a18f330722465443f87771f723ea462f846b1d6e01a48d08f0d0336230445f8925131e251447884a30fae08928a1c079108e3ef44268fbb123e3df402881932286066c0418f0d00524e147d3514380f2247c7be875d118222fc492898f128a23c4953836f232a1ddc7d4897188d64e6a48fc779071e4652475c23510df4e647d94647859e49522ffc07322d10f3e2ff927085470dbc1bb93611ef908d603c8e17046a183c323862f1f7a18c479988491f3e0c4c7c688411f7e3eec1518f7d25820ddc47588ef139226a445c88d703164b12151c45d040201cc3bd897104620e04163835310de0f8c3398824846b191c70b8235271a0a8c1e78f33046a) (ReplayFast.packedGroup 6 0x245244fc9c9113d200e4dc88028e17268c385469b931a1a6a474c9870d35235e4c4869a919f260c34d48c393161a6a452c9850d350266461809880072294001489f913e000a453c8a7000522ae4558002916f1c7c3e448a18ece017c2b3922c90e71dcc952486f80b24dc2417c1b525c11ffe35f923c8fdf19bc94d47e580be4c623d4c4c926b10db6239836c843f07fc10f402d8e7200b2384c05f245d18f623a91c68c4f094c8f245c388e24722292c43b226912ce0389190895f11c48e044ad80e223a213cc20304f108c61008230845f080411744a388ea149210ec1ff043908660ff8218843707fc10d422d840208b2247c471091d12562388494892311cc259432b840a0caa246c4770b85085e0ff8216890711c4248448188e212321b9c06f06e511663bb92a288a701bc8dd43a580d64db21c4c44523bd0cfe039916683bb11c48cc411b8d8e22da05ec05900be3ab203dc549092101e603c8fa900f6017c7be80bd0236018c1b9833f00b23adc0448007019e03440ee82df23850dd62dc863e867f01e47d4807b00be3df408d80bd03560cfc7cf435f82aa007a03cc0bd0236018c23980791f6613d431884ae844f06ac8e54079823601e44298847109a3e7c7de8fbb02a718f48d5411b817a046c0328f33044e01747d4877b230e01e41af8f9f017a3ccc113805d1f5213d40a942b580ca08041678230844f0d7c11342af855e0ffc15a435f871202f41af8fb302360194799805d06ea3ea21c4c0bd06be3ecc08d806500f60dd63bd84f5230d0d7e05e811b046a4e8a1a3c4eb230d046e7998f7d068e0d7c7d9818f1e663df41a3835f1f6601e408d93a11f19046e7998f7d068e046c78683a506be0dd47d9411b80b601ec05e838909d63e9c25b835f1f66046c03c43a580f2016c03d80bd071213ac7d384b706be3ecc0d88f0d023704042e78313006624dc4d488cf02350e56033916a8717134c8a1438980b601ec1af8fb3017a019c8c380790eee4e721afc05b017a01ec27a92fe868f01e47cf81531e663df47cf807900b601ec05e81512701089e113886e862700cc8a14227817a01ec27a92ff044d0a5603382338ee6461a113c079017a01ec0a88fbd10923e7a0a8c4f508e618bc1d2407b80f21e0c03d8151030201e41898f9f044e3ecc4238fbd1f7e0e44256422786263e7c0a8818100f6089c7c68fbf08ba0f8c1f0838307121cda113c07b06263e7c1af8f0d044e01e47d4875b08d602f498b8fbd10823efc7dd92c71f4e00cc1198f7d04861fa49098fb9139224cc24087ef0a4e4dcc7db423380f60c4c7cf835f1e1a02f403c88411f764b1c7d380331f7e089c031815103023ea4235820107160e3449f83e107be08b411989cb08a611641a387190e361c3438b8935080e120c2408273052a171429388210a4a21b4313431380f604f40a880791f521d6c05e8dd91bae214c4278849079a0eec7d98fbb044e4b1c7d3833f1efa0c4c98c84a31e190cfe03c88530e123eca03dc1511e660cfc0a881811f5202f403c87e51f1a0dd47d9807b096e12f497e8fa686eb01e442992bf1f3e0dd47df407b8fca3e34799815103023ea43d48f7d06263e7c1ca8fbd00f63efa3f2c0790f063ccc3d48f7d1f5201e412193828f5302f401c815103021e6603280888f2f1d2c3cc47378632326418d45d58882329a1c5c0bd046a3ef40328151030201e47d4875b08d6129495b860f1e660e3414a4227817a01e439787311f764b1c7d341519f5202f403c8151044e3ecc2638853108e3e7c7de8fbf036208d47be84ad0f0a4c72113c0790f06089a11ac0650469089e0a880bd03663ea41138f7d06263e7c1af8f33072a3ef47df93171f1a01ee22e83e107c60e2c03d831887332494479439580f221049a38fbf1f76090c1ac8f8d06eb11741f1435f817a06cc01c807900c604149508fbb10823ef41c8863323410c4e03c884f10923eec7de8fbf0bf64e949134227817a05440d980391f5201e403285d51e66089c7cf823502063ef428088411f4e3eec2fd835907be04ec1b780ff2599089e2ea8f33017a01941008151044e06cc03c8fa908d6213c4248fbb1f7a3efc96385fb0ef23e9c1af893f139624d49d28fb70fde3e34189823300020e641ca837509010d7e03c88491f7a1de44278fbb100a17ec7df80bd00ca08040d9875b08d61294985860f07320e54342887f112a3ee4897937106be3adc20382d90461175603c85d51f3e1c264248fbd0ef218cc9d7462d848e1c221a9c381080d089e05e80790e561cc439b415180f23ea43ad80bd1e1a054411384c7108e21347de8fbb1f7e18b443f84ad1f7206ac3f48f331f1a48dc22e8eb707b60d4c1a3831905a61c1a316c079098e1d6c235836f07223ccc30992ed25721292256c07910fe3ee43f492dd1f19089e03c878302a23ecc2568f7d00f23ea423582271e6618b47dd88411f7a3efc3cb93111f191e5e7dd80bd036e3c3422e83e107c60e141b587971f4e1404049479780f21cbc01985d91272468a316c0790f0a18b21bac0bd0a4e14bc1ba8e828c5b4e0c7c693471f7a201405e81b7165201e49638fa725ce3edc3a49364844f02f47d981b71e1a11ac03c80630c5a3e9c3988033044e3eec42085d91f7a120c1c88633126e0f7c0bd89a9065a03fc8b142279e1a02f47d9862d1f4e)) (q (ReplayFast.packedGroup 6 0x2e409784210a9a073a8e3c061047a471a8e4c061006e023404d8061006e13c427e8507215e424c86891c10bea471e3238ffaa383018449983131e5602248dec853234706c4836519f90a6434279ac0611e693e36760902e9e6f3af479ac7f3205e1f9c86d8ec185ae495275ec0f11d493ae601d8039006e3f447958ea51d6e24ec3f387f3059a436c870902f0c4e0b5c964906c9d6700dc06d8ea49d53214c8364ea781ca4312741c23d048e39e67e8906d1663119c574c84d21b929f627689db8fce43122afc75d049208922adc55b0d42157a15cc76700be0ae42b28ae88beb1d9c02f80d526d608922f5c2df14f90cd679a86131e6d0b462fa85ea830f04040c3814a817b02f40328d1705a245a475a42d19a2e02f4032833500f239e41688eb91d062cc47538ea90c263e344ed86e91852370c8cf81ed0e063ac422e8d909d4f06ac8cf8eb09d07440c4ed42d180ca142c75d89db05a2468a73ccd17017a019419a84b700f202240048021007a00dc01c8eb31cf23a9c29680f31d5e0b4475e8b310ebe3b0475d850b1d72173c23f893323ea127c4b886111d063aa2760c75f1d6e24cc8fa922d00ba3aa41b9817b237a3b024b8c05d12e146f61c688491d6146ee1ea845e85330a643cf8fa8a2db1fcc3f38f94a2bf0c841b14fb18c0212527d4c09d04f13e9e7d88f309d8708fc04849d1887a118a05ec0791a2e02f44e84ebf8ed24cba756c84d1f2d2e063a0920a86ef4d3c7c940bd9a2e3ab419a84b700f20ddc75c850b09ea140475d8fa71d6a3acc05e8b8122da26240318ea91d862cc47d48eb11d7e3ea4758898900c63aa4753818300664dec30c915ea3571b247be4ec38e123b0c4a28eb1073218b275fc82f1d7e21048af4ec38e1225141cc8ec2a2db39e475b893301aa47d43848b311f523ac4761c7850eca3b0c1b792dc9f5321248af4b81835a06cc0db8ea91d4e3ea475843779a2e3ab419a80790c961ba48b68eb5017a467c758837717023aa4309818f173e1c0c7e4845d163607b45bb515fa2be3b021bbc767096e06040d581b11d523a9c30984a512824a7c4c092ed0cda0dbc1bb85cf0ba23b047598ebf0a06465475d877123471f9c75e519f90a621444258ebb1d7e2dac760516d866a13dc0338ebb108e45b47604b8180c626245c0519984f60c528c8c72b241546062228406a2fb117418d4383870605ea8b3c77322d5458e7cd8f9313323e5a8afc87f1d85450635d85569d6f00bc75b4fc39f1e18547cc4fb387f60e9a7d3c75d0ece3eb219ac3350125329e22381de866b329c68b8fbb1f4e0cd47d9803722863aa475680791d6a06cc75381b71d6245047d4c05d048e18b442789cb11da3afc8ab92c71d6600cc2bf91ec9f1b077c221844704593cce1b882471e653df620d81ce9baf00cc96a4ca78f263eec19a8fb3006e06047d38079194e345c7548ebb1d723ad43ad861300ba12944a089810dd2375c3368eb30b9a211c4298ebf1d82247c7584f378c323f0a79acf350c223cda653cfbb066a3ecc01b81811f4e01e465381b11a2e3aa47538ebb1d5a3ae475a875d00be184c37484a5127e25048ab89810626375c7594ca79a2e329c75849cb86e23cca19ac079066a3eec0728fa891a71a740e743359f4e01e468b8ea913963e3475a84c11d7206cc0db92c7133e3a9c7588ebf06d23ab419a83711efa2cc44694f7d8e8a47ba4e5c06713963df28a1c0650119345e072807891a7345c1d1876b11a52b365668fa11ef2090c7c351418f263aea89ac6c9039944be017875b1d6e0634252512b8dc60782892c6a50df9440e03282d09f63184c30a8fb0a0af0dc41238c5c9baf19b442685c51bad3f2636e81e09f7f18048874fbd975e0ee45fa4fbb80ce46227dcc03d01193df675d8f7d036e4b1c758884f1d7d3ede29080a480074a7c0014fb3970201e27d4ceb509723aca7d3c0791c2e00dc5c04f9fa2ae46c27c6cebb09863ad27beceb909b23aea3f5c7f30fd63f22799c70925de1f92786c7410f153ade29691ec95d32ba43844e8386e63b0270bc0630119376644c84649baf4cf43a78ebe994f3ae44298eba98bf1afc0e64b8181ca03c473c4b318ace159475e4ae9928a0e641124acd959a3e4411f8f7e959b091c12c8f7685a30b4453ec7750461280608c915b000512463bd849093b703944e8c0fb1d5d272e3b684909393017c9844801831220024e0c2f3220526e602e92ba9367014495449a990b6475a4d1c75f18bd23de0cc88f684bf017c12f49a1882a49f24cdc049233d26663cd9210931f08048c0498d882a449203dc47100f5262e035808c931300dc044498780c202224c2c1b52541260e23592b68123017c04849759082415a4b4c1fb2379256642d91da92af47648ea49538d9244aa434c85b10d1084e0fd8212842307ec108447d88d211f223fc46908fd12162348484929b0eac56641d983860762252c46b094908960fe82249297111c53e493190b64502432c85b10c9128623584a0894f11ac253486790b6219a189c4d306252476498891c9187266c461494393362662492c99b12b122ae49288aa9183249446048a7931e229a49ec98f128524e64d98956926b26cc4a648c99366232248ac9c11295243e4e0890e914b274445248f393a2254a401c9db1005233e4ed88ce8133276c04c48ef93b6) (q (ReplayFast.packedGroup 6 0x25c015808f09e2124404680930c1e00f401d818102ca424c7e88f6d08d207ec02a81010006053a047c02f1e06036c862405782fa434404780951e5600bc781805721ae089c03191a3212600cc2e7856d0a1213dc86290af114224fc8ab91b108fe1cac39f852d1fa23a9401d8757853a086a2b6c22700c600bc2b68f02844f015c86b8f6d044e0254795817d21a20624080808f005e3c0c3b3861303ae26e202bc17d21a23a0c02b462780c606ac044405782fa4344754802f1e060254795817d00ae3f4459890d080af434402b80310eae189c4b4906d04f61e660c3831a8eaf1d7447080d5044a0adc429831920da061e22e90e082fb023c0178f03012a3cac0c3850109ea141c2859093215e431486b80330ace228449f915711c647b475b85271d4a1d5c0be81b7035a41b47998f6c8eaf09ec14e8fd1047a25a2253c03b042d061e0478221005e3c0c97f906d012606b47b683a303ae0dc45fa81df088e35640628ce4811f12dc04987571fa2023c849873f096e129c97f906d04720254795803306620844470820f005e3c0c02b81ad1eda075c1b881868eaf0254795808f212600cc23484b7094e4bfc836802f1e06015c0fe803b011a4acc0338f6d215e04041b881d7097a061c86b88d50e8e228c10d8097053a3a92047c4b7011e431425380950eae3f440ee87530a924c8490a4757812a3cac25b84a725fe41b496390dd00621cf411c88a8894f12dc86884a721ae131c26990af2126019c7dc44a7a1a212dc0178f03094e424c25d90af00ce15b6046803701b23a92253c08f218a12dc0178f0300ae07f404a8f2b007a1d148d1807b23de1e3c03380631d4a436c3ab90af1eda025c015846b0ada040430988ab128a129a047c4b7011e434426c84c121ae4834857408f896e023c3c990d6811f12dc26184cf215e424c033803d258e023c86e81b7109e41b204ac039012a43440d98799215e019c27a808e8f33025486881b300721e647fd8093012a434428090930a16435c28390c5005e3c0c02c875b096e159c916893f22ae3adc7528945073200e440080631eda18b483688cb047a3f4414e8355042d232e02c875b245a25141cc8225056e4b248704801812a43440d9860c812b00e404a8f6d056b018c0d28088812b04f43258039005e3c0c0eb8095218a0ad485786450c26200486b85092286024c7fd81b120da0e8c1b88bfd1f9216b2400c2b5215e184c325813d0c8a0254862802f1e06075c0c784c70eb625c44dc893f0002455c40084fd21261cc48fb85270b563f248de8b1a9003305c0ef84471b4a031467c42b5812a431401c806723c9089e85780ab80ce4da204ac02f01ca3c0a017c061005e424c8d190d71e6a4704752402f80c202ac25b88cb20da0ad47fd802f011206c40db81ab1e5643447b68095127e089c49b915b11ee3a9479a90d709ee42bc3b38970844f232c8368061005e02240d88f2b036e43442e78033015612dc18991b121ae1cfc1138fd0812b232c8368061005e02240d58f6d036e43440d88f2b015612dc8ab919b012a23dc752402f856a3fec05584b7005e01840038021007600e47e88f2b0e7e08f486b850b09ee142486890af218a173c8d8893323ea1c242b280d105ae436a15ac8cb20da02ac25b8061074a0ad416790d70ef608b439890af06de0e347b6862b00ba11a40d881b71e5643443098800919700bc03088cb1fa200ec11390d7048e3fec15a82cf0e1a08b410d821d06420a6c14884070886034a113c03b015614243a390c504360a7475e40ab805e0184049808d004200ec01c80371fa23cac752873f0156089c83688cb84a608e486b83a51ff5089e0db822721a23db42e788f722ba46c2055c061005e023401d8fd1012602ac86b83a51ff608e483681b721a2133425d90c5231e42ba055c25309a641b40db90d0805f0184055802f212600f4280808c805f02ac0178021007600e47e88f2b0e7e22a4285850721ae3ae486248a981264bfc0c081ad20da3db4198810111a2084244fd15b11c902ae03090d118c23cac8cf90d7074a3fec8d190930066173c0178007007600dc7e88ea50e7e476c0498181015641b4198821111ca456c09040ab8e7e173c019846903fa089c7b6810100b623dc46588a922b6227c473893723e602ac24251db80c212dc27b91b123b642ba017c061011a12dc01751a3807a140c046519fa1a2018479a8ea5233e41b48d19093238300f404684fd01e243128d1cc611e563cd4752802b09a61cc4189802f127600ec16690e11fa247cc82bc45d04f60c6a630c0610072023404484b7036200bc83690930a06262e42990d6805f01844c3802f21ae0e947fd808d09ee142428590af21a2480c04d85f51266025479581a51eda191430991a307520e8c1b88c60812b00cc2e7847f2362149c39f92b1053a3f42017c98708d23cd4752802f238243440d981b7035a3cac8368f6d0202262c7fd83a303fa016c31688ed114602548ef9056931747048688f3513163af428390c4a3833cd48e092039d7a43128e0d1c1215e01848f2c4f1011947064c3875b238247d44b88f6d03563aa28efc0610a0e13d486290af1d6e476e2fa8932a3b317ec09d51c78df2438279ad1c71e6a43128ebc84f21b9472e097842123931b240e751c7813600dc03091c90112471c7e8829d250a) (ReplayFast.packedGroup 6 0x944f28b2909f613bc84990af0b9e014c3af8b2f0106182445c874301aa47d43c6922d0ede1f5c22b49e585a6268e0018e751e560094500899f17fa015c86d81bb236a1e4c22990af096e3fec02989a301063c0c45c809b00d217d244fc89f023d0b4e0c38a0117fa015c0018e7506320c6c0578c5d13ca278c59380dd03da07e47818b071666032c16986dd003e04140f14c5d800639d414e8fd1004e28044cf90d1034e3db40018e75009e28045fe805721b646d43c990af096e1d7c041922112e12ff60018e75133e067c8684b31800639d401388f1256a020c25b814f166242ba0a7c0031cea053c25f804321252cc60018e750eda0db44654ae9844241b47b683a306e23172500d0c511cb000c07b8e7488af08947fd4057800639d402b800511ca435c4c58ea500823f4411d824d04a23fec817906d0ede0a8c22b82a10635267e28287929317000c0748e7491ef13bc1b648e5800a001c0018e750492096c12a8ffb205e3f440208ea5000639d406b8f03059e03420a5d2bd21b9015e0a580571d4923560018e75098a12fc8629291212523460018e750322061483683551e550e063bd823080af000c73a80d71e06015c86b824904ba096c12a8ffb20da40bc7e8806b059e08b41188381070e1c3410e821b069e22a6148840680af000c73a8057205e0e947fd823b048a3f448368747043a086c14d82910686101c16984510631015e0018e75048209347fd8fd100d6015a0a7c0031cea12dc26284bf029d052e0018e7502963f4411d8ffb049a40bc12a88a921ad232e06e8f029157000c0c58e7491530e94450cf031003000c06e8e748297000c73a88a120da052c7fd824904822002450c0031cea095c12e8801a05e435c351c29d054d052e0018e75011e40bc12d90d70e8e4c6a047c08f053a086c942870d0e1e0d0c15182c7001e08bc13c8387080d023e1a7814a8007023c9bb90d721c2023c00190c50df2141c2d6462780660cc4108405b80b60dc43b2452d92d623a2248c7510439119e34e864285b31c3410d42b982b20442153c7470435089e57490d08007000c3f9902e812f1a8c37e409592760b34108408fa1a2000c8178095012e42bc04782271fa20a9c010803d007200dc8498f2b1d4a12ec2e7828102f90a9e8688095012e42bc11382a721ae018c15c84b7098212ec04590c5212606943a2933d00f64c8215cd0d1012a025c8578227054e435c7e882b90e7e124215cc2a721ae3f4404780630a5a0b642339093020a00d479582b90ad914b615390d71fa2023c001902f065a14b40d281ab1e560da401887430422238447380d5232e15b48498503133e47bc7fd90db00be1d9c96d456d8b9e46c2296c0630111119e047806305b2424c01a8467057324ec1668211011206940d582b889230b648494467806a46c42e285cf1e56069409d42d980c6468a15cd06d06623caa153cfd1054e000c8178021007a00e401b90931e563a942e7828105b1089e04a90d10076089c86b82a790a6189c8364227807602540478097215e018c001902f00ae1d1c0468ffb096e142486282b92416436a047c063000640bc1138fd10076189c8368259047e023a113c24f046e092c86b8ffb08a641b204bc09500c64344001902f012e008401e803b007200dc8498fd11e563a942e78281044e0a0415382d9849e134c0be4227800640bc25b84f702fa093c86b4097812a4344001902f012e089a153d18d21ad089e031808b035641b44c580632319052e1538216812b052c04a414fa18a424c3a2807a812b0254781414b82963a9401b8f6d21a2000c8178061011a022425b8181044e3fec02d82d9215e184c3b384a5127e25148ab83991d8641b40d88f2b020226e40ea9253056e089411b814f1fa2435c233850321ba375c84942d980c213dc27890d71e6e4312113c06102963a9401b808d000640bc2f590db044e42bc27b87e921ad089e03085eb21b6052c7528037011a12dc04d8f6d21a2000c02e86130ebe129449f9157044e435c28180570ede424c7e882310e7e00d48fb82d90a4e02e423fc4250559089e86d800303f71fa4817417d8e7e47cc8a591b0812f13dc278809721ad053e001902f04b2093c73c414b800603bc81740978fe6431204ac00301c640ba047d0d71ff6015e3b78747262a08c410e85d5043500be3a9821c8007015c7fd80650006023c0159093005e434426984bb21ae01568da90ae805f00bc7818003096e015c7fd8065011e023401b8ea5012e00ec7e881fb0056424c23480930302008404a8f2b25fe06b48368f6d066201540808a00811f000c25b80571ff601940178f03218a3acc046400380063a9401780d91e0500ae01e84fd0119000e0178f0300ae3fec88190db000642bc437893f22ae019404a8f2b006e023401585090a0e13f486b90d10626424a015c0571ff6019488190db218a00ac8d180588057000c01780571ff6440c0328989006e023478190db215e21bc49f9157012a3cac8498033011e00ac7b681ad21a214342e7935f236100ae0178f0300ae3fec88190db000642bc4378941253e025479581010055023e86280571ff6019488190db06de4c543b780598fce435a015c18100b2075c0a5400380ae3fec032802f1e06000c7528037011a13c4753400380ae3fec9b0836f00ca0254795802f1e06))))) (q (q (q (ReplayFast.packedGroup 6 0x9404188b923ea1c242b188bb23360d5c86e832d023e172c0c841fd80f6000c73a88a100da42bc31490d70996001402685eb1ff6014402b821d0e561d4c3a890930a2243740148c53010622ec40b8f9e8323000c73a84cb0ece11ac02881fd00ae228405d804d0fa2379c6f4832d06aa0d5c79590dd004a020c45d88b92336228c06a91f5023e089438487f30bae09ac2b082c312121a6a054c8b311ad01ee02688a10bd63fec03690af0ece000c73a805100ae01a47b6862921ae132c0c888f1044a0adc3f280d303aa01ec0548001005226e4849861309f24342054c57b000639d4265876708d601440fe80571bce37a404188bb1172455c8fa870912e212948688617028a13e445190930a3a1cc439e80a923ed01ee02688a10bd63fec03690af0ece000c73a805100ae01a47b6862921ae132c0c888f1044a1f942bd846b03fa02ec3e88de718e601ec04188bb117247d42528617028a228c28e826b01d2231203dc0031cea00a401190931d4a1d4c03d419180ae000c73a92b5127a020c4b88029004643448498ea50ea613e403d4091809a22842f58ffb1eda000c73a805100ae41b41d18ae9012206441b889cb04be23c459290d1256a1a040418c630052162c84984f9218917ae03585ea91f30fe447c828c919748cc112489f8e324b2a400c04104351d66427885321ba43442fb84e7267915362a690d68e0f1d4c024821a8c8f47dc0c6870880b31d4c02c46298a9a01322b5c809065515363a3920a82971cac3a987510296424a259c04506b6109410b44ad8086123a1b0c7530092125216cc09f0c790b4e3d18278857700a40414227821212320fdc71f0e1e209a047c04506c2124202cc04926790136026898b1d49015631486230d51013602a90d700ae000c73a804d096e137426584df09ae431485790d12126010c2a4854d03ba123c395870d0e9e3f442e285f9095a43740138f2b1eda0cdc0c28101113e0842026c05521ae436c0fd80031cea01640268f0300a23fec025864680b3089c02a90d7011e3f44399856b00b242bc86d8057000639d404188bb22ae238c4b4821104f61fa43f3902f218a43848be906d06620b4c4298f2b21ba434401f89a314fa1be484985af0a4e47da113c0031cea089c07b90c4844f016485780031cea067c0c590d109663db2047c56b00b242bc02b80031cea010415d8f2b044e3c0c026808f0106066c0c290d101c2037c7b690c5205e12b414e82d8811f089c78190db00aa435c04781fa844f0aec795804103fe15ac02c90af08e6015486b8057000639d404d806d003e03fc91d81d50bea1c1c04188b901aa083c113860f02d205347b64707800639d402780511eda3fec0b491688beb000c0ca8e7485770164857880105763c0a113c06d000639d4068916b056e1dec11342bb808211cc0ff806d0136007c08380031cea48ec068844701ea40bc0e38706811f000c73a804d0082015486b90db117203540478ffb0576157a2b5c059215e015486b90db000639d401380291fa2424c3a989db0a9b139403d405980b200840218041007e424c7e88f2b00ae000c73a80530a9a4ad49be454d80aa435c86d90e10fd240bc398805711ce189c4b4905720d9089e2af8ffa80b3000c73a80591195023e02a90d7053a086c047875123ae41b202cd0db00aa435c3ac80031cea026c02c90c5044e15340138029004a3f448498f2b0ea6152403d84f91336434403489711ed9153686d80031cea014c02a90d70eb2089c916856b0ad2129402c90c5014e015c6f38de90a9a3cac0ca80831176455c471894521261524928827b084a25a40e78fd10d8a1d4c24a454da1b6015486b8759000639d40298227094a183c916856b0ad20164862809b014e015c6f38de90a9a17d486885fb1346424c4a2893b1182020c0c091c70d09268e27c8fbe928b1cc439e45f5800639d402990db00aa435c3ac8057033e25c40418f6d117201a406885f51ff60b3c0fd454d80aa435c02c90dd0a9a180642690d08a9b153486245c38bf2170a2a6c05521ae437486d87e9109e40bc870906d038e1be422e85ab113a153443e422780b2431404d80031cea014c02b89451182089c04180f5033a062c0ca81f303ea067c817906d1eda3cac8688069020a438437c845d15662adc00f422780aa435c0018e75004e00a40128fd121263cac3a9854900f6125427c8601044d016686d805900ab000c73a805501ea40ba47bc73f23ee47cc293827b24a121be3a284fb00f51e3e0238fbe80f7010c03d473da36247dc35985b30d4714dc49c88d68adb1d1c1aa821c85a70ccc16944578e7e47da1d2c76d11ed0b4e39e821080ab000c73a8055054303a4752414f8e8e1e3202dc321074101560018e7500aa008401386a31fa101565008bfd08ae015c86d80031cea01547fd876100b622e404184b7029e42bc3b6836d0f1e3c0c3a382bb1fa22cc4112405ba1b61d84169906d08ae015c06a805b044a3db415b82bb062a3c0c14e82a100d2491a02aca0117fa115c02b90db000639d41d28f032226020c45c91f510de015222bc0031cea01440268ffb074a3c0a169ca0117fa015c0018e75133e434488982d30042010c020803f21263f44795873f0ada24ec46089a301062ca402984ef215d0b4e500899f21a2444c5fe805721b6000c73a82d31e56) (ReplayFast.packedGroup 6 0x1b6c44a86fe9b4b1ec42984da3a2ee073c01f80af0246007a6acc1b50dfd33e60f78d8097fb0c7c4e5490991ca2ff40f3890916dd272e20989ca91b710d436a8147106607641bd891911b533963a7848298e71dd4117490986de242420f83da98c31afc0e74c5d912a21ea629c44905c124261d481ef1b0243b435f9175039e35f4089812f036a3474484831f18a60cf4209910898a7243c4e988c522112ff647281e703da2dbc5508aa51a960f4c0f78c651a3a360421290ed0d7e45dc05980af22ea073c6be8123036a06c440b801f0f261e141868bfd0456314c8148e6f1fee0a7411d8fca98a7242444a882497fb3194186831919da40a471980c1011e3b347c8806b14012cc60698ed0965b16a437e4b29881e1ec48914ae98ee2473253ec8950e0504462de8110940308ec7ec49e5925e271a4edc6d7018e07624dcc2ab11db1d3410e48e591ca26e4395c41911da1caa4e5c33d121e274c43249c18f0a0c343fe49b9883243a4876899b03de31d41868dad18ea36a46d1878510261ad44d9c5990f62268e8938860933710fc20c889708c6262e8a286cb054a21ea316c419062218b24b8c5b90c8125961118378928b1b6433b86fe927b146c2ba493b80d6007a1aec71106b924262d4870291ef16644d448e58832079c47281ef170623b612f86bf039e106421f86db113233044478461101a041c1a292c3065523960f388d511c707bc5c148d588321caa468c9d712861baa462c6b5126123060f681f3162522ae36e911491471ec460848a18eee4a92443c807104d1e6636b81470932460c0ec4759a27a0cf239ed0f512611cae21f889908c51c2635a881310c91a6e09c81ce8c8f10fc230463192d6176a316c43b08c517a62f486a88c531afc7be46178db219bc37f4601921225922fac8b113a5175e3bb84b08b9724944eb456d8ea208622b1c8150ac3274c2a6c8b110b1147640990ce89cf3bdc0eb8f608967128c354439b93aa0e2e49c853686bb1c7c3e3435788720f4487742cd808a085a150c8b30ae109ae3a3821884bf1afc8a642338432085c3868005046107f635f81d0839301c48c441a388720f54230419188820d4c175414f80a213243b38083244212920a5c7470076086a048c105035200fc8ec407b80d243f202bc76704490136083832a80070134450814b01fe02440018e7500f63f4401385eb1ff6014402b814f218a0e9427284ed21ae424c86881191e56064415b82d70abe40bc47680eb22ae238c752803f11ed0646450814b00da000c73a80d101360a820a7c8a100da01340018e7501da03e47c68ea4829706440018e7500f63f440138057029e23848f9827b009a052c450414f834642bc0c8814f009a22842f58ffb0ece02440018e7500f63f44013805100ae02ec06a91f50fca089438482b70866034c47290c509f2424c22586e3111e1be42d5852723ee24ec16689c123e5068e86890af140207f486b804d114217ac7fd8091000639d403d8fd1004e014402b81c9117223840418969034609ec183906d0f3240ba0fec04d029e02440018e7500f63f44013876909f6424c0e4893325aa46b486e41c9809a22842f58ffb0ece02440018e7500a2015c06a91f5044a25c415b8f6d01d201a492a8ea4832301ec7e8873321ae464402641878b1a166432341858db6223a0a7c09111ca43142d685a9085643820a5c307205e0b5c18a4091914201340018e75096e03fc85784cb0122435a07fc06d04650246026876911a901ee02680031cea01ec04884b7046642bc26590d70ed246fa048c07b000639d402688a10bd63fec0288057012242bc3b9823322d603fc795808f21ba052c86b872f029e139c27686310cf2424c8628f6d00520614499893b01aa2304953862d01060dbc83688d107bd06160018e750052013475b91f71d4a149c16c81c900a9053e07f8f2b011e43740018e75009a22842f58ffb00a20244857807b0466052c30090d68297011402b80031cea13a4279856d2126434483680290346047e98792d481ff01ec04890af009a1dcc8b5823301fe424c08f814f21ad047e0018e75009a22842f58ffb00a2015c08c90d109da18c433c8675218a3db40c28b2c823300940cd9225071503fe03d8091215e013411980490ea613a4273821d21ae434442690dd06ae1d648364091809a15340018e75009a22842f58ffb00a2015c048811f01fe3cac022808f06aa437410e872f0ea6424c0148083117621348ab90d1236206d440b8b2281ff047c048804d114217ac7fd876700f6000c73a805100ae009404188bb1172466c06a8225056e052c1968343069e438444384070f46028413c87df042a1c6c91c80ff0231052e0018e75004a455c0a5807b11420e6c10e411f80ae013445085eb1ff61d9c83680031cea0244028811f1e560094041884f21ba22ec8ab814b13660adc03d90e1110e034400380a106ba087208fc08f23ad02460018e75012206748364091800639d40488355032a3caa048c18111563db404885f51e55024603d81ff1142011408284b3043a085c389801f2472026c158818707c501ee0018e75114201a47b6818b114201a403690af000639d431490d70996024402685eb1ff61d9c7b6805100ae01ec86281fd06aa3cac01280831172035411281010fca10cc0018e750996015c02883551e56)) (q (ReplayFast.packedGroup 6 0x3f2e44b88788683104410483c506813f1609781ca9f831d3410d4601818e0b0c30085749f7f226c43d48e38e56228c0f388e29f7b1adc4334b7f860244fa5a4c1091017202c24649f7902a272a4f9d27b10cd238e47189f713e62cec5a4895717092d2612f80a708361afc0e784150f660c1c5bf89d511fe3e344c68b4904c610ec44c86db080e11844478345070a3ee6406804c96ff218c384881516fe1a6c5ad4fb58fa247527a5c8991f6930460538c10983701bc1164baf88220c7c1d68a1d84120ce47a5828e92233e6c81882198e9a086246fc8df120d185e35c86169183106c92148a3943a30644518be51182306c488872b178a1ecc20a86b110ce275447f89d3121e0ea440a8289175d2c4e29b86970dd50a26180820905120fd419d48a39146300c48883d703ea2c4a50ec8a31806244444c8fb917ca0f5c5898baf0f26024c3c28a1c9f73228c60191d50fa2230460d872b178a1ecc20a8baf102a0c043c2886321ee1fda6a5c41b1823044c0e549119146300c4888d4b1146300c488872b178a105c5f28c11175d304e18f83b1067530461808785078a1e4c80149119146300c21f8baf05da230460d872b178a3044230841712222f92608c72b178a228c60188c1183630444ea89b1175e0bb43d9889918321e1460987fc982310fc3d9841510ce1ac460c841b11321182488c7b3082a082448889d511fe0a3c05380ad229e3042488c81523e123064518c03122230643958bc51182104436581f522312fd635686610dd5288610c87510e9a21f250ec07d1ce1230645188c11832300c488ca1d1442255a460c8a31806107444b843f08c60bb42308fb9182a1cac5e28bf51f7a0f5c5f28baf102e0824460891111fe0a3c3d386cb10f53ef660a86611146300c20e8897087e1184372872b178a1a2c3659145039e21e41ac8baf0f264a145f282090f0a3f027dcc8a3180610743958bc50d8643a434d81cf16262f9444b887b10f21d242fd8baf043208243348fc49f3f19842ef4f8d84ca0bcc1464bf5814e4512460c3a903460f5c5fa8be5175e0c7c104833a91471cac460818103f2306435f91190782228a7b6c7b90d6e21a26f3c42910f5317635b895891472f1418188a2910f471444348a39eda1afc45187a70f66306c2148c5c9147379c053914511453db640a8817183630547b0c42921d1379e35f8de70226073c21488a39836228c8f84de7881a379c494844f07e20fbc146833d1e97243c47e4de791f624346f34f37881a0c144c683f122453cd622783ef0679304e2c48c129e67146c29b4f2b8ca2204c42a4f038e92209c76ec71f0f95379e14683f50679228e20689d313aa276448788ff125e113c1f883ef051a029c0fe8c5f0842044c5f2881506791cae39588a31181305e36d8892916b22d44e348e592d6177a451c8e51146306c213872b0302288450e830f03f230648ba86bf182a44640e7840b0782205c0898de7089e24a4486833d063e305a75ec22b24bd379e5108a1d085a305e5748bf4914723943958181081e305c187842521da45d435f8c111146305488c81cf0d6e204c1e0912302260fbc4e54c178e5623940fc8c18954310e48dd49099376215a395c8e5180623944848b1303ea1cac60c49099212266c60d49099212379c5f290ed182245d460a86b30832104c40c886513a6243c4588aa107520f545fa831f067a044c0e786bf1832198460b4aa1a1da30448ba8c150d6624246f38be51032104c43289d51362106455081131d7a0bb45d788a30b323b0e3c287fc9d7b117c21c8bf51cf30c7c1d889ca9543242420c8aa09bcf10641eb812f154307040e581bd006e385a484d0ed1822060420c8909065a0f5c097911903961afc3658c191836165c550829d054a228c2d78363209e0c847de4aa187ae352a484d175182a2f945508c1b10322422550cbe521da304420c86cb039e06d42928bd51542117c232843911362fd460c85af0762165c17e9000954343b4608841913162ebc44d87930b3216bc1e28785209924265508be50c9643b46089175182a1acc20c841310ca274c48488b10226073c35f8c190b2e305c6a5829d054a228c2d780790662413a6a5c43f08bd305e1d491fb175d242632586b313a625ac2ef85b3182e19dc60c859712112a865f290ed182245d460a86b30832097c8a281cb1832306c08985970826206448488a310d1242632589d313ae25ac4a185df0d2a1baa472c1e711ca24240f68b6f154233e2552c5950dd52a868ba8d7d21da10945528aa10d7e368c0e78113025e34746a58d831032379c6bf867702c606fc0308c65104a0f147a581d71db9379e6bc81c30daa16cc40c885b0d6619442ef8ebd12cd352e35f8dd7084a1afc0e7811321da35e48ba8d7d0d66192c33b8d4b1afe259c2d98e790bbd352e5528aa112c6379c6a58ae98d7a109c36d8895088a21ec44788910f7e2ba275ec8cf0a3635ea75cc74b26793ace46189d69d532364432496f916a25ba484c1ed12113a9e18f881913953a9635a88550bea2192741c6bd1bad37a643385cb0a61242647289091d0637a467c4e83883e109c68e88151b0537a647289091bd2079c5b78e79a2ea073c6be812f102e347273ac78510ad37a635c86bd1afa204c6c14da38d7e368a6f3c64b0cee19f46bf8d7d0daa051c41991289baf) (q (ReplayFast.packedGroup 6 0x4c4605b9310a49f112c05d924e9c2f070470b81bca52f19cc2dc9296a6ff472c6c5532d86463262065c0cb26594df644e9312a6f718cc3424ea590261994752537398ba172c96253719d8a424c7eb536fa6d63b0a929d253000a49429b6c487237d4dae0f2809b25e908c60378230a6d31b8c88a536583ca028497a535f90420d9a9adc129026a007a9acc3cb076e2db29aac3c9076e318a970c6c125c14d461e483cb16654b1635b87b925894d1e8e081e2a68b148497a534384c6101a9a0c3b717fd4cce5cf814716394cb6064801ea653078c086817aa64f2db46b9814117fd4c8e35a8866999b33340618bcca63f26c4496531d8f66331a98cc323003d320664080c317714c5e95d8d98a6231b240e952cb90764b2a34dc6c908421a6c4a981cf1296124c986c129003d4c2e184830318854c260e7930103a14c1e6b580c317fd0a9e02082a6a60b034c97b8ed2a60701ac98a5301807e02e297fc1d1039e00fc9284343880e0d0c15552fd864a101a97dc7110e1a20fa96cc41f25b1263e037898ea5ef4bdc68180c317bd4bde06080c518554bd60f181e500d20342979c0890a2122a620f834311514bc60218494a5df005c0bd52ed86120be462552eb8a9e16aa973c30d18dd0e5628b83950a194b96032822ca5c716ac6d8901e857f0fd415f52e1890e155a96ec0a104f14b6e243867f0c114b6615692d78686101a96ac6e30896224a967c13903a54b363ee8728a59720dc39452878d8a4a1a964c3c918ad4b160568f338b023cca95bc7b9256d456e33f915aa58316343fc52bf8fa21fe295ec443080d1d5e0208756a577108434d51278f6216648938fbd8f623ef295cc2af056609bc18c52b7815a0a32959c92512014a8e097842103a54a5621081ce8f3310d43cc41878b3e061a79bc7b31e6d489695092a29f3f1ab47cf411989a60462897c4c3225d124e003849289031d3c24051bb8d9a4a528bec05324490e8622283a0931716e48be485d8afa46ea144c3c50511200e213898a82fb00d40be438382160e0a0e2c85d100502660e2809888af00d422b405780be015a7fbc41d1fed4aae26a931e9edb10547b6469b8d8a1a6a475c47311d5260e02e8982a55310f49325123881e448a915d22b10822124423905aa54f106c874525f869a497a7d8c74f1f613efe20e8fbea2bb1b2c8ae421f8092087a951c6e323c24c4c88a8771107d4a8621e91828f2f07743cb82aaa53f07448e380b8a50f073c0e8809b22e51a9e36d92868903120436486a69b4710946d152758e56112c93a529d884243a294dc2fb23fd4a563269128a4fb0574221839ca4eb0794395493b85c60b9c04d893aa4e3103c384437f88961caa1bec37f07de0df21f6c3ed07d6235a8c8c6d30b66464430e525f820e15aa2afc0510abd3ec60238fb0a41b140c9065231806a1cfc8d848cb8ece017c06a88caa3e700d439f91f2a217005491846278e7e189a4b4d10b12d10aa602082a89f8301147e0524b80e218fa3a6d32b11250aa63a682a90435490e0f581e9156d48de01d8fc0a4671dc43ef4fc1853e3f02917c239244f0dc45d55225897e48b2910c0370119485616b80d2870301cc1c041938ee64cba0a7c1930c26053a909c767249548462848792a4071dac44947918e821e443e551fb80a612928f6c7170f95479629784d723ed477e3b49290903f1b0c211881ea3b71d2c3a48602a3b3246449551d78f421aa28e7c6c501461aa28e3d145007e44228e0c16902de007a8dfc5b90ce218128dec27305cd46ee3578f3282e3110c370817103c546d638c870d104d468e221815d03bd467e370815f03c146462b8918f916625da8c1c6e102be078a353c74f0f1e4cf405a81d2851f1a9c352864285170a3c1f4828aa2fb19cc8ad50fda102398425f909891c707c44f048a38972134471e472ba1fa238c39588a303ce2dba8b4c79d0945457621488788c4b189435451198b66194c2ef4dd7a3860b643544cf98d7e17ec6eb439b8d6e0e6c7b6472b91c6228c39581ed19f1379e3658de6a2131b2c884502f825e0da2174c6cb22310b96174840305c93f1609893209d8710847e249598d5e23444ac488786023b0a395c8e30e5643f44434c658b66233a443d13d0d7e1b6c6328429228a442444a911321d221ec43c812d0e92221a632ccb11b0644f468e881508221ecc8f889d313aa243c47f902f18c90e8641e83a0a2b704c4302514b82c606fa8a1c449112144fe2068305089d44f635f910ca23304bc88451138d7a1b6c44a8700a21310a40e75103885245142a791ce8513205420a87b310c6274c4ea890f11fe0a2287ec1ed114543be053811318bd438636c86770df93efe35e8fbe845f1de411750d7814e072a868c6b11261369e20e843f112e118a696c26505e22682471c8e311461cac868841b1b4e07bc6d686cb228a073c0978d2d197e4a1486b50dd88760c5286bcc7504121e4c1e2878521ae3f3286dc209078a1e1486bcb7f08ba3e826d3c41b21d207bc65f8da90f66105438489d51362369c4e08c749b4f16346d350d19ab2238a862c41d10f5356635f841b039e10fc44c86db1ab21182857c41707ae1182849c06b04593d9e13280c705853bf67b381d71df941b647289d2874305941d050578db61bfa817c3c505113fee45a88589fef10fc7e8c89708c1) (ReplayFast.packedGroup 6 0x48cc169547d915227449e886e323c21f449dd844b27864d6480483dd0842446c98692e2a8ef1b1430253d1889610a488d93d0915322a4a4e5233a4664f2e059812d03954eee9f88b0528ee2ada9b1c39107b938be1cb949891534c4c8f0877108961b8c20d93cb26f24f0ca2a8cc128fa22a49dd4cc1a626106c9e5844b0dc6078c1c8937923c2526420382d319824d8c0e54def9d0e37bc0778e2ea94b529407880f71bd9529e74d80e91cc9529674980e91c7d4ff603093fd019d50060039400a947001c00280cea943510c9dc403b80760222a4fc01700220332885d10b00360332a4ed455063148ce0659232a93744541f154998216525e406832aa8fb515418a51a3a212048ca3e91a2a5cb082463742bf84460ee415f8964845b08b4972806f037152562099126a8ff1b24096947ea23f103c1d588c5223e47faa49c3d1051252465f781e716c9523e59981e7177152365d181e71871522e5ef81e716a552265ff81e716d9521e0539414a90b058c03081bea68f1b849a35311884a4c42a41c41329031e1489350dd9026350243bd0dd08c115b62b6821910ed49f693e82cf234551c63d994708fef102c19e47618f66448a3aec75d0ec21fdaa3fc0b5039951f68e380caa8f705740de5479854a0c5aa3bc40f11ed51d62078866a8e7010c92853458d4a4d124e8c41b13a151c640a8862a8df141c081546d800e005c09d546ba212471c09d5469a63a36f43da8cd8a63b1ec498e53f78032004c06647d58faa1dfc3fd52b59066194442a419ba56a066a15ec3f5063a4fdc15e49a5802e0044068439987322692a33c077037551962e58f32a8c70ebc1bd54618b7620faa2fc8171b9951763c19002a8b720f49695453901e17041954e9d9d3a514c6934e9d87820ec46aa4e8f818634f2733c31f067538e6278808a9beb37d471c8e8f01da407a6face6701e603e46fa4e679d3a03ac733545990321ad408b89caa8af104c7de5455a3c20b5c9bc53ab888a4eaaa29c3b71a31514616b831685a70b7416949bf93a60f1c4df544f8d32186a1c9c39305c10b163a3821c85830b141f882c0a77f1d0c9df544d8e861822639c7430f1a1c64411422f845e31cc449544b82aa0caa024c58d1a7900be024802ea8931d0c411544780c20342a22d4451a320ef46aa5445875a0ecc69354438012004404442b185620ab40208490a88313c4320543f88464f34230543d87ae3fda9e7ce85279e3b12966c7db25994ecea1b93b3017150ee206828ca8730b9c171806b247550de0078005017150d69bc844708c60b5c8f054338842200222bc4b708ad200609788011d8550c620a942b8f0a50ac384542f8e321e32a16c067011950ae33288130ac150a6347861ea84f09cc0588fb684ff09fc43154258e824efaa11c7470e860da23c3c7870b3e1ff2a10c143027e30d2a0fc71f0e2e20fa434c7b310d145c633885b9090e45c2a0ec91d138d506e17f8c6e8ef31de441f541980de0b92a0bc20304020b8aa0ac415060e1ecc4c6927b10c5504e36f8892850f40147c382871d0950461b193e9043526de48189b6a81f16e433886c1090e180aa06c7170f91502e0b68167003d50263ba806f05c1501e01f804106d11dd617382e10eea4c52a02c897087e0c54231519d8d824672a01c44b26d5500600280d0a7ff1b8c97a53fd800e02229e6d3cd22b90b4e05082d2a7f710f49b553f98cca37229e8c6cb1bce4f443cd91e0a7ef08841ce530da576108436491cb12a6124c98653f5902621a29f9c5050d0543c62c690f0a61b4c3494a4add95ba2b8400f53f1918e1b245704801a7d220041b153efa1ea1c229f6cc5d24f64f7a9f5c9cd0e114fa61b1875106cd4f9e47988bf0a661a642ed4869882a0a3493d8868a57b0c8495e537fa7ba4dfa9f2c11322114f8e20a8708a7c3029c8a753df815a1ee4145417580d205d29eec4151eda49ec95b53db906616cc32881470c3d4dc61119370a7b3094c7ec52ad862a4ab2707ce211c1e094c71253d78dc6231a901c76924054f361ac9108a5cf0c3c9734a01a79a3e445008e32a79b4f3412482551eed4d669ac825b18dd4f5614e8362a7a7018403282e09d7b058475e434b880a0d2c15653d1a6264784371877127454d469a88c6f079a2de29e7c0d71c554bb69768c6f05ea33d29e6ce11047a387a9d7c41f042a4eba9dbc41f042a4eda9e5c43d08c1096e1dc83cd16d9095e12b825b04823f8a9e4c0c11da54f1e25e8e54a78b166429b53c383c601a40f24135883e04d405981caa78302244c480390395482e03181748e9b482c3a653bf8f1a482c3b5888ca77b0d2420353bba65e491a315c0610c554ee6031817aa76f00dc155537187724dc29dacc73045e22329d9c00902f54ec617382e10eea019498a41878e7e00d40c34c99888e32629d7c0b3055544a63299128a59f1b14967433f845e0cfc116806f0c894eb62078864a75720f444953a98b3236e29d3c78310b14e8e46391cca74311243ee82e30fa71de496a426d84da1f4c161539f8fa220ac96a539d8d3e19029cdc0430c094e6622586e326dd4e5e0d781e2a72b1e0c3fe412182c612ac322411d8b2611ec29a40018242000408e538f840a4c629c6c41f088e3b0c6ae80af01661a744a5932d003d4e1e355910c86bf056c1af538380c202329c0c3b72011)))) (q (q (ReplayFast.packedGroup 6 0x152903c41b03950e4e20283929d1f1b7421e81e2890b1cfc24243459d1e0d12869c5d118a9290e5218a4507562902153c29d054d4326720818f1c1141563d990549c4708e47115095a16e430c2e69082a0ab425486f4e1ba0aa386c72282391c4d415682a8251048a3e0282acfa304763f92242d20709090cce03c90c90666415284ad0d30b9a4252622c7b518894d1e21e9346a84b226c43c54178d7e074a87dc6b90cde43ea9d6d1fd2759501e33088130d6e216c2d986cd17ea26444c988bf21ea176c432886107d614a446753db888e1b8c9bc81e302aa032a9dfc3ab089d4ed61048078a6bf1db495247c18f82207443e506d918a206483653518daa4f6a8adc6c522b50a4e21a82929277505c49d436b88424d6c9c7836aa68707ac50d532f9c9e133c7345319882a219215cc12505714c1e3a784949f43010c24145538aa63e823d2c3730c7d09de13b87a4a60b38ec25e8e3ca5ef40ec25f9044a513498c72792891cd14bc600b800901714b8e0ff92e2a5df1b2c43e5235882e48d2973c0a1080d4b3e21092cea0ff135c83f4e1fa6b6073a11fc23f1c3d498e9319087097e4272971c20305594b5e9318e4f251312f472b52638996135c83a5181a80e494215cc5c10571425e365914501364a7a1b2c7430e8e0d92743c7452679389632b8661185d37be6f68e2b01e638fa1a5c41f06952b6635786ad15b137ae51f8303148909660fa81ef160d095e6f78e8701e203ec6f5423f84ae08fc12182591c4108fe12b8e25047e390a2abc6c90aad0ae619182b88bd317cc2f44459a5aa112c22c81e29fb3425c85a84cb1cbd3e863a592f09eff19a432b866117310d3e1a792d69c330c848c04b25964a0edc5934e0f9c323e847bf823d04aa383a7d0ce1904ba091c7074f7f9c2609247bc4e199c323dfc11c82511c1d3dfe7f1823b1c8538667d08f7f048a386270fd2631fae3f6412e8e1ea4c7498c71982471c55498e12482452005492632b86611b2d48fe38c848ca3bb057c33c8640a06b1ac43578c2491eb23d481a5143a2364c6420350af8da2233a81ad03505ea0bc461e5035991e0bfc6234ffd8e321c344104f258cd2198458c4f05a55e40ba77ac66118653aee75d82f906122e9a75dcbd305ea2eb2747c1f903de2eb250ec66914392f165e286631791259621989649abb1ac435786ad1b6d333632b8c0a9983198460f4c818dca490250ec66116e927461b3880512234fa49af48f586060be41848c3a8f471b3430d4739801e4bba1cdc7b9082a0e6a16dc7250e3620fa149c6d5028e076210bc5912729084e3928713104d083ea148930829b1b0c8ee8878820333044e840318f4609849738217065a1084920923f24660ba46ae91cb1d8604bc34e8db10b560b6c97193511e4a0c641528293053a09ec05780b308924cb48a190c725fa01e488d888f003e48543ee8739107e00c402581631dea183c1098f5f03ae2384080820f02990b6e10b87a304c249048e592e7088a0c8439b92e2842f1e8c10b844904c24b9c18c9304842f085c876826125ce4b8c10b90ed0b5636c421287a304c249048748803104a4374864421784c21e8c16d842924820d1441b88f50412098418d92e71f36244410b947f28d10b6e130831b25ce1e8c926834505b6511441b88f504120f6c7c348f5997607b45e648379a4e0ce60f68bee85b71e8c130924121d248cc88d833922ba379c8849145238e46d43a48123104e1c7c41b88090f9646e420380b1265e0b6c00f8161074d191e0b0822b07450d1663781ed17710ce6130831b25ce209486e903484c31e8c20d843f04c24aeca1f846108c642bca4683d1291e1e143238813068a0c449da83391ffa4efc7fc434584c21e8c21f90af287e523420d84612576191c409924926a21b248a79295014e0d149a194148c8f30c40f38b9a84c310fc20d8463143a10fc20d87a31d76098418890ed25ee517a19cd48f2912088ca4542618f46106c50e864705da0ea418a92630d3a1b7c0e78f0502264c1c7478c81199a03743c2831f041210441308339121a23d2931c43f0836474c44782cb080e525c00b8009020e073c0e586c901713c163d1843f143a191c20d8ebb07be4a9c18a8f0522ba44248da925f232a101c165888c9e0b209486e8f04a49b4a1416681ca9d77034c90a82c9243a49344464a1d883610fc23187a30c8e0ea41ea9499087e106c176831124c6524c3d38219284a52441658407063a0e1494481d1039e029c0898ebb1d1e333464084111439524610c83d50836474c0c8869d04e60744984854f1d763a3c6668c810412345a75dd48f292249243c282091d75524e3d1864729320c446f383d5291e4924a49948ca4c7485416492632371526621f841b08c61e8c97b80d3062a43b4a2f547d9f72101a993d0e9104d22a64549326a2df106c8b753a38d964e8aa2fcdb10b563bd2747ce8f17dd5086411870d2329437686e945f1a91437640a90dc93171b144c553f78d8a0742323c41b0c8d442e9fb910b0e514eee0348176a6a351a46d885ab0f9a431a999d49f02e948ce51b81ed156d22a6a1093328f474c4c8f086e308961f443b888a913a24f449bc81e325ce4eec91991152306055441f880d0f46108474e83db201148ce45489d125ce112c37181e3262651f49a8839120111e8e88d84070f46) (ReplayFast.packedGroup 6 0x101c7c186852396068c1954f83a54e2782582c88522dd2b46390871b070e2b4421f87df06223e0c58290549f0710fc390871b0fbe0c447c186c520ab231c44291649f0714741c38425087e1c8438d87df062209bc2038f2d15ea1a2a796c01d0e4a2a84899832a947b07bc51e42db8cf2068c16d4ee7a1da16aa582c6c90b552bfe8ae85fb8bf64422568c7210e360e1c0668a1b15fe2b443ef4aff870e286c28e8a658dc64f5c22586c503c64c4c3718a6526f52bd638d871308e6005400684710f1a4bca568c62d141928c687a886094372214a62889c941b07e451845a58622486a28ecad10b4a0e1c06687210e2611c423b801b03f227848ad8a0d03de286c5168a270cc22bd43e38a05147a1ec428e4af588361b2c4cd929e941b0e1c0668ad113c2169423b847122b6182c36490ed221a2214109915d03de1c8438987c908e228f4516905514192b46371860b0b4a0e1c2d59492958f106c22f45a5870e033496b872b0dc64f5c57a948f0b4a4b5c55f87210e2611c4a6286c5140a2b443e394b9158d2bd696b872b13e31b8c30548e395ea238c4f84af583ee4d0a4f0c1ef03ea2782518c1ef1435284e5188a2d142619342d9906c959711cc2388acb21fa12f4570c4cb1c992b760618ee6959711cc2389073278e426255bc939132d2a364ae86ea94cb4c4c526d1151f051cf6375873d132528de36f82da8c171b24463415f887e101a066c031019a2adc30592a715ea1c84389801d002a003400d8a3715ba16640af8b05140a1f1c5708a9e946f033455b8acb21da299430591cb149a2a32502c7130e4a208c95d88208c17182c5828a050e421c4c39281e7146e4f5c37186c90d8a4fc43e38ae115ea20842cc8a9f902616ac861460b8062057e0668897156d03368ee860b151a113406687130e4a057c51b8a9f2576490c4108a05025e2274796415f8dc65314582840f27ae1aac8ee886513a625ac371844b03c6182c54680cd25762bd48968aff02be48ca8eec60b151a477458282e9246707cc5024a9f8c162a342268a3705d22a7a8eec60b151a4aec8ee4a9fa4862812305d355065a1c4c392847108ee07cc5028a9f02621b14411860a953f11349198af526aa2c1440c86b5019a0f0493889cb13a60c7c4b58a9f225a05c457f5355889a53143719232a5ef205c8964a7394e64bdc72151dd90262bd2526c28914990336a4c8015019a47740068088a3bb4774526530593ca21628eec0cd140a044c238847723ba0cb408b8af50d8a182c38987252212208a8eec0cd140a01f40898a8d22124aec57a8b050e361c4c392882110261e3473750d58852074a846c417298541be3ef92d49f071c6c392883f1df3112c8c14a73a60a132c26b9036819b03345398ef9035e4be49194f6390263aa277cca73156e033432581130e4a3be4546923322124aec2109295160a244457a86ab102610041909183153e4d5457f883327593be65398113065a1c6c39292332212112c3719183222a2bfc54f883f10663be2794cf971f06090470e4ef9960a1c4c3928a8d104620541d8906e9dcb225c0184acb912e2c12539c1132212106c0e786c915c21a749f886ab160a4a9c57a881310c227544d8859913822932066c1130e421c4c00a800d08e211dc00d92d715963ca451b915b15ea3d8c20d92072212073c582869d0d924fc405c8a4d0f8e2b84186908d08262a341eb8525019a29cc0608ee50b9e3be2846c47308e2449c3be85ab0a193d8e79492329e57112c97a4ea9881e3aa246cc41311b22312794c1130e261c9423893e51e523cac55b83d7104618248468af49e534f94239847725ae2b2c86a81130e261c94238915b28f62bd44108f289e570ea496b8acb022611c423b8f2b22b62bd2795cb0508e611dc96b8acb21aa2bfc38987250b8a204c938882113a622c479486511e56057485186191ec5435637091dca11b0f549508f29953e1c6c392847115fe20fc328883321aa3ca42ec908ca98b1b2c46354c386420f441b354c186420f4421c839ca97f15f44ac54bda1ea2312a5dd4bb01d203d474554bb9c6a03bc6f84e7b81b203746f84dfb9bf603a473d514986224522a5cc7b12129297e3d887b314bd52de36c8640a96b1b7c32054b387ae48d290dc43b243552c635f86fea953111c8c152d7801a005425b808d25ad422e85184bf21154b5e238847325ae52a4931d2630992137c26a9076a95f1b7c35454ab8976131c7284485806a1212570cae10f622c1296bc47108e612dc38d871329564b5c3c58e68a9571c4c38d84b708e652bc25d94aaa95f1c4c38d84b708e2393c2398e4b098e1e2c72854ad89a63962a55c4d30f1639621c3c6bf070d52a625b949d8e361c4c3c553c789ae4f1aa4cc78514992df617b8b7ca92711c4239850d29231c6c389878ca91f16242ca8ad4870f1b6c4634001832e00021a9c38706a51e7e3cd879f05cd47b638691ec9bf3523c07a80e31bf1523e76580dd1c61523620a87b30d62219aa45c41b250d52263a4886b24d5517e42490a4a88b1ae437e54298f0a1e0c63a5425806a46c2998c6bd284910ae21586fea23313ac7dd452d8b6614b488c530fa88604ea75dc1d71d75479639884d726611cd698793308047008c39691e48577135c15d452b8e6a1734295847c80b301642d18360a84b1074a1240558de6)) (q (ReplayFast.packedGroup 6 0x1ad440986512759430618f9458866f0cdc3454fd78cbe20cc42a46fb8db219bc37d4f4190663d02794c89522b93c56225911a84fb09f41fc4f078d964352714c2091f2d382e3d989a29c0710fc7014e0584962a3e38e87150f192a1654788151509380e20d911a9bff3ca46ff8fdd047638da121c20103fe090a140cfa3200a0a0474a4241848238ac11d8fd69bff093411b8e28834337fc0cc819f0342380a6ffcdff1c82065c7024dff833a065478a418f831e37fc0c581951e0d37fe0c78e050306382a0c7c199033e063c6ff50bd833a062c7a3509b93aa276447f892f28760fc42275083884a02e2836ca7928ae2a9a73dc7230e2a43b421287c725c537ee73d8dfaa0af11ec8404fa7826206f254ac5a30df50cd619a8fa71f550ef61d683bd152941562d187029fc710a488d4fcd801600648e480b895f3290440a8a4e951f2a3c40b8af8950b204c5424f85863e518a502ca052371222e41c888a927b15fc49e4f8381964de2422c84520b2210c8354845908a212c867491b9286246a725d4ab1c953de60a383b1106610d488b4f5d86420f4c1b34f2d90b61ad44524f2b888e4992747c6d30b0e12642bb4e1f820a073a6d1c6e31e5534de2238ad885df0bbc8ff4ca382264a5264dc8c518a345545fa4b238e864562582c729111d2bd620d86bf03fa2bd40e749f183ca4f0c4f84835907220d43924af59d1e2b2c9544ae98db6226421f888e95cb1b744a5488b8dbe222a56cc6dd24ca00340f14ad58db61af4447872911212b4635f90569447288c8938a38959b021c042801e9597026c01f800c958707941fd81d08f371af436e8429039e07f48e3926503c6026c00647298ee221ec3cd8728957f1e6c3b98724821b112c08649c98b661b3430e43758db20dd2465c771126603548fa88cb0e3e2722550ce19107d2a7e0218553092a1d3c43e407b813e128a006c00d00f529a6006948a94cb00349ed4a5f801a4d1a52dc00d1c3d0dae006836a949b00349c74a3d801a450a0a6c00d029928de006935a945b0034a05435f801a0d7a513c00d2345286e00692cc94270034986469b801a1a6a065c00d01952836006938c940b003496549f1801a4a1a49dc00d127527860068da2930700348e04957801a45ca471c00d15d12236006923890ef00344ab4729801a4732392c00d0e51007e006801e8e43461c38b84a2868f019c1a3471b98c607bc5d547138d6a41b2345c68b0f661ec464d468b9a6e1ed4651460b8e821f222f9c7b31801163e1fd81ce8aaf10fca094363880a0ffc1b1438784120a2a066c0cd164e0f0459140cd878e0f2c628401b92d62552006c01b001a0e1c06685571419087618787fc84271b6c445401b801a0e1c06688e304264784006889d0dc6531200ac6e308e5003650d80cd001a005487692a715b210640f7801b0d3a44340e781130aae163c36f8a131479006e00690ed254e531450285570e421c4c3e38a1b019a168451e8a2d144e1ec454f4015943603344f0800d21da10643908713002a006c9bc899b01a21f1c188821d0a49007621c801c88ef0f448d34473912e474a00ec3d100b500360068a1b08e6286c2d5801c84972b3423b824b049e08dc7f144778d1608e49ec446587ae40ba13cc87708c9003600687130436007450d85570b1e106c9538a0504f240bc06685ab0d92182c0e786df022628f435881ef142509e62ab82790e36084c00a801b07aa4c5423b845d019e0b922c7cff7112e0f5423b455784264b543718a4c84f310fc390801b04f20c5420d8f2d080d1476498865711a111de109843f112228dc23ac43f111911c61808a0085b72344a464103836e06ac322401d88ee040c00e87210e2611d423885570f92106c109843f112e524c16d888c88ef007450d8473819a27c44f04103820611cc9eb872a88e71b2400e4103820652742398aca82074b5c00e8015020646aa239ca1b0b360332230c41b1541007650d80cd003a163c23b87210e261f2c230801d08e611c484d9083217a12f455f8a5b001a006c05c926088c311dc00e8461002a00340468aca88ef0074a4e446194b61ed455f401d8e26003428e801d043601e200ec7210e261f2c00e8de7112e007623884732922143439087130f96147425b8213003a005423a872508c211dc84d90c1210642f439f8a5f218620842e2867f0be619c42f4942527ae22044998177000647d44c18f5c94bf213c827845d0fd2406a23bc7210e261f2c23b451d8a3a286e10991d4918f130c26e8e4a8deb1ad42d9811720d909067bc8f870482384a345cfd7047a400a10ec43d0e26003413782ad25b208722fdc3d50a49163e2fd8ad50b1e2b0a2fdc57d0b062afa121cf9b1f9a090c7c2451da91e0332109c2130a3a0e1c2fd451d8d1614741c38a648d17084c28e8885118e1bd450d45fb941a033223bd0c708c3297c53487b515c9084e568851d0e421c4c23a8471070e2c1423085570c161f2436f888522ba17ec34291cb042511861c3841b087e2b4428e8473001a11dc00d8af51f061a2c34186df0172072c0d481b50c9221fc2304f83870e1b1495388c70dbe1a2257acb0515a21474006801b0172106c38d871308e611c43c68af50a2206cc0e54b05870e2c1430585aa960b1c8438d87df070e033420d843f0a3a007439286df0dc6221458282cb0b56) (q (ReplayFast.packedGroup 6 0x10a450942a18542294c7414ad988d611b42c08570959b27bc7b08aae952b1b540e1846f08da194c7968a94957f1ec456d4a9592e6296a150c1e705412a1635d8a9485432a140f68a5305421b6c55342a195960a842c6859915a50a860e1846f08da2afc5548ad313f24a9c46b82a11e5a257a565c6d713f635645564abf90b6070c55cc46908de11b435b88cf12a23692555c8cf27d52a9e35d9178950b1b6c5424a8f907a1912542c1ed1576226452994b086e30dc47f748d788d611b47da856e8543216c0e1846f08d611b456b8ae70d6e1b5c06182a111ad29e647486d713f529ae234846f10261ad490c927094a7192c33a867b0d02079c52948e98d6a23a2534c5dd022618a2532c8130d6a176a52fc445142523a6234846f08da216c40986318c6223a252dc46f08d6050430e4a53838611bc235846d13fe27f436a8a5312e6186c9a8882b13d61a9c574889513de281c42d92710d6a3aca529c1c308d211bc23688bf1e5a281c884811303da17844f788112661293e37089708d1f105c91445e18bc21a3c2f243478eee0d1a39ac73f09aa1cd2524c46d08de2292393c3b707760ec45ac418d80be12ec974818d2461025636e872703c500d601a8094948b10a484b46c785e2099496292b31609002e21f841d0d8e002a520c23b04a23fa230ac6150c223d1251fc01f027602bc9fb4a398d6a0eb47534a37880244c2519cf451e9a18447a344738e921e74100400b801611ca3e2c00b0f89223e005888e945b002c5654a0580162812513c00b1599288e0058abe906b002c41a472980161ca250dc00b1a6d285e0058ad89427002c51f4a0d80163e0a4f8c00b13e127860058af4801b002c0064983801629a24abc00b14c9238e0058a5e90f3002c52d436b80160daa0a6c00b029921de0058a369047002c9d14727801628b21afc00b06bd1c960058a268e3b002c50d47158016284a34dc00b0d35032e00580ca88ff002c50643bd8016260a121c00b12ad08de00588e2840b002c4f04203801621da100c00b0e49007e005801e812b48c439f809483ff4d5c43c400b83fe002c70183e30402080c70c81ff0016380c99d420183fe380c1f0800b801607fe1028201077a07fc702400b8016081473d8fcc80170ef4701800b0602090a005c7150e4e4594411800b077a081438e820303fe2ae453c82372672285c7cb820908fe294a11bc00b22ca2ae438a87271046285c1de8205040207fc7cb8fdd047a40a2005c3bd040a08040ff800b151e2802009c69d03c5002e51181b1036e113411b8013113a1b6c35f8c5f0dfa48842d1800a944706c48844237877a081438e8715046d1cf60eb8f3e8b071ac433386cf0b061cf250bc81514f1282635f90e093c71ae434343bd9c0629141de81ed14110ef68b28a231c0629145198deb0dba081438a8727077a1084520882315f20f0450b9006877b288c7018a45146608140f989e31f9a22ac8a183bd15f20f6c8034a339c0629145118205040607fc13d9165149e43b4212800b055a07cc08987a713c645d489e8243150a4a7c5204a239492380c0fc8a44942f526c1ed49dd8f66162435890f891a33f7c39bd29f21de426a391c7b321f10c2e35888d11189006620f8e1880171afc0058019039e420c62f42059c060814224911b084a0c6a102c20522ca380c55c831703da0c2c51c4205a53245941768205081e07b421290ed1e2a28243c28a22840b4a6470191650e461c7438a8727040a29ac21290ed0f8e2a9c3d88f151466285c4ee910b018245d489e8823150a3c02102ce0325324594391871521da1f1c93080a715562a9c35b87b1040a3ccc49c89d508921cdc8364ab388922aca79ac9d313b2243c4978f34a53f0f04207912323e20fbc3ac52999c060c6a943c3c51f493f36210812f1f9a3b0a935c3c11d51498610181ff084a0aca3d2d3610f4921f6363887ca48719d494c4215842a293291cc76d00e245aa919c75b22f9234e46981e283b701a499980d103b64b9a90dc5f9039d47fe0029188a3bb027c2a0863c99f3442467c8f28a3a71b7c2dc855113154736358881523fa24c28e4c3c7102a15847ef51c188524bba241c483267a151e2a3853d24451cd60148734823f00a426a811e80130024002817aa3732eec5d88bb30d6e1ec4a328866a34f4fbc4c94fe38dbe3f8a73dd1651cf5272632689c8a3471324a554a43899e4f1a1c9c40107250ef61de8a428a5713342954fe382ca516a37dc6b90df50ad601c82b486eb19bc1ba479b9fc61e6a23bc43908ed1f0636387c0a2df1d0c935429589e20a52815d3c326510afe21982be857b0fbc15e469ba3961a6a7fcc7392765296e2108a5a9fbf1044a384761860a1d82582c415256d11663718458911f1b7c41a888e8f8b1b7c20e843f08e7225c5828472811f10a408d87c5016e4c4404792b895ab4dac7e245bd8b7a181251fc89515a9090e8b2824305da39ea185c4251e29090e7018a53061628fa11bc78d0402090c11b8fdf047a40aa11bc237049e3fe28b2cfe322de45942258a3294ef0eac18f87f6877b0ef453c83b314ed37ae6f5830905fe294a8b2c89522c945ce1ac83dca2df10fc7f151659fc610fc214915d22864f444ee51438e2a1c9c89e932695671b6c4484a339566285c0fc8a32956707bc0f68ab2a22f06ac0db8642a1ab) (ReplayFast.packedGroup 6 0x192c101896712da458449a863b11362b3c2718a068c7708a44f086bb0db21c048818aef14761b5c46b456384521aec7be811321da278418286770c9611a423786b50bba25b44b5893513a618ec73d856309c6070c53c463b84064f8c2cf8a58845308a40c98203154616145564229832618ec50c830504062a8c22580ff25f218cc9898783045118ee18286770326079c4f7456393be19ac2714305860a080c36c86bf1659116649c80a70a650c1636c8193060a116450c819304062a8c36c8783089603fc77c863b0cd627ba22cc6bb0dfa1bfc4f0842b21da064c2348a191416226c12f841b147615242a78b050f664222182d0ed0db21aec37f86fd0af6064c235846d03ce2b2c44c89ef155a295489e80c314f615c44af90f51d063f7c55d42a188de11ac524419385420c1422c819315c5116618282a114fe158c56b87f514ba4aec5408815081e116418787b311a11fd618282a122ea07cc4fc45638cc629aa22cc30505420f2c1e089f9227a2a02182c4590db61aec182864b0dfa15ec53f866b0cc61e0c8768a510ac6279c4f487b31fbe43dc10e45638db60c1453f865b0cc651fc2b1844b2306255c56a8af08ac7158c54c81ed1455158e0f68a2e88b30c143258e8314fe196c335866315f6281c54c8b00860b11647a28da50ac6253c4978f4508b243b45338305081a44f4a3f8a9107824a6c2278a750862255c51d45639e8a11647a38a7e88b311640f6856288b329fc3c186db0406112c07f845923c218ec2cf82288c7711a4235909d20ea1d142b9d2030f1508a636d846908d61be483982292131116653f937901761f442b98783040603fc31d8a6b027a2b9c22c8aeb0b3e1e0c234846f08d613844a38949122a258c87a89af0c3a18843fa87fb0d1a20cc3d982fb12622a6c5308a6f0baa2a0a2b9c46b08da1614753857322c2251a22cc46908d619bc3f7909d23be41d207fd37901fe1162114d2030451158e42f8a7f0f0643b42b1463ba5f229fc3c190ed1e8a158c4e38f4d1522472c31d4f4da1da3d144e38a6714fe1e0c97c856308620f0489f892d126a3d1e7538aee938f29fc3c192f921da3d142b18a6b138e0ea41e583c114a22a1c4f4867d1f4d29468e592bb13f9271e2188a7f0f0611a423589c7102a294449689350b3e1382528c43121da44fc0f48a512396279a4e3c40f0f0611a42358859137a270c4e390f5126a24bc4e784e10fe2113a2b1ca0b147629ac51592bb14223f7c1e085629e8b444c44a91029533474c7e24a7f84061cac9bc92f900d20a8455e844b21da1e6c38a8a59159e2a6453f8305102a1ecc7ef83c1253e3cb684d8113014e44d2215c6bb08561bf2753c46908d61e0c2c284e0943f03fc3224a1b884a45dc05781cf0166286a507c46908de231440c92188b2320ac30d44e388d211ac03f84e288e700f4033808a8543283c15081930b2211cc31dc1e9140d11ce7538193141e0a842c88783086244f454883c108e62bec8ba8a670f6a0c1489f931f0ff911ce3c1846908d61acc3318a1f09c224544aa419399f210a435f820308d211ac794889514be1ffc2408de720fa064c1098777100a20fc239863a9e2b14c400d85da9d4f16440ea8e7b84061caa150c46908da0a824adc78309c116462c885270406178e2d491128b23256c2f1820308d22b3c2c88e7b143e1acc57d8ea714ce1ed405685349d4f1b74212844b13e139ee4ad85e304062b3c7028a670f6a0c1447989ad042d381635f8e03884a45dc05781cf016637a62258a16943f080c567859108d211b429885330f6a029c8bb8a6692b7080c234846d0f621adc2078fbd13aa24e44ad85308bc7080c234846d143e16442f182a11475178e2f18cf91455178e21486bf039e044c0e880a70406287c2c8846908de11b4359853312aa25ac2f188111e512c16335866313be43a45154af9924a26d2560d1ff091d283e101895b8b22240e2bf8ac08fff112450942a1881e1adc57c420385421ffc2d1820312062b4c5078d3715dd240e1508d3705421ffc2d1890308962b8c36e857b08d211ac35f937925f202ec5148a5d0f9a4bfc3d9926d08421f445408893102a12d4856926920f1240e101830f05421b743ff85a30af611a4507844b0d7e078c0f28a2914ce4bfc05687b5084214d4548895b078224bc481943b07e210342274a298d7e10948bb8829945a073a150c7ff0b4615ec10182a1144a28a44148a3b141f103c35b8b0490530a84101830f08d611b444a84291bce284c3d38449141e03143eb857322c226ac3fc47ff854220a46f48a7d0ffe28ea6f5c489237d37a641486810406444c6d2c1f3140d34de225879a905320a4325867b0d02080c535820303e627f2582c46908da166457cc7b11bd120a641487ff04060a840f98af895eb0b7c1d343a186420f4c1d048298db620a457a4af99412277a57ac20305421ffc5178a2b0ca229aa524ca4912e6187256dc9d5127214e2101c2a104062b6c50c844b0f361afc3ff8abb2486192c33d868126f24be45588aaf13de1bd453d8421252a28b40fe4adb8d7e3d2a101c5a30af60a84101889915a211a423584f909da41f2101c2030db611a4235846d15762aa45568a190d6e1ec4225853112a224e48b089d50d7e4f0c9bc80bb0ae61f5c53680c9126221e453d4203912a080c9e88a1894a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b242bc8a2b28fe07e455780ff229915e608d86cd05421d2c35886cd0d9211a4237846b08da472ca3f81f90bb629ec5088f7d229a044c058857915051d2e51d8afb0e961dce0fc8aba8e9751fc35686c908d211bc235846d1efa453408980b115de15e62ee835f0b16259c9929161017615c2150c1ef0237031c58182a10af228d40e1874b15e6046c8e58a8a8e97031c32ed2a70c6307b455a45798542031c8e5947f0af22a2a2fbc4470196077a2edc6b5141d15e6063846f08d61b8c22592f912ae04f49b5861d1f8a25cca5e8af28543031c3698aec8237216c234846f08da1ad440c86308017007408d92a72212044c15086cd08d211bc00586ad0bba22fc4c985a117e90c161ea8ff68017002c0f78a2a8543031c772411b803a031c08d8ab5018e07b451a9145238e03fa08dc01d030207e456686ad0d9a11a4237846b0b421bac4c88993132e258c45f89b10f46176c40891c102361e9c52a830710821ff207fc0b106be4be200ec0ff018e280c00e86b1140e0a84182889713dd0c1606381f914050a860638a03003a1ab44fe86af13f21ac450384290f8211a42358de722ba207c3de881b13d2080415089df060a20cc4f58a050ee6429c2fb907c860b031c501846f08d61e8c4bd891d1ef227ac41d8a050ee642ca150c0c71406007435893d1140d00760638a0308d611bc00e882b0f4645444ca86cd0dd616244fd401d818e280c00e8a070542225c0fc89ee85434f444ef80c703de280a00ec85b0c1e00744f58305027a05e422582a0860b216c0638a030d9a11bc235865d0c3a051c2bc401d90b6031c50186cd08de11b422282a1027a0c144ef81c303e2230c4f789d7003a24c44f4465d88de11b44b988a5038615e697c89de8543031c50186cd08de11ac236861d054225dc0e188b313be1b8c96a81e50fa202ec2bc89fa8c43040451545938b261baa2f0c43d0025164e55b853281ff07d407f45918406286229cc7b90a71161e37181f680171b8c00540ff81fe031c579858703ce28d2271c85b09c5161e06386e303ee07cc55a436184864c820fbc41b087a27c208bc4290d962a7c78380471f6212543a591c0820310f40098f7c81ff03fc063810103ea28d2080c11702024be409e846b08de4c4c415862112ee22cc8f087d10b0e4de405d846b08da1b340fb85791559040697c813d08d611bc989882b0c4225cc45f85c50c1e031c23485910d5a17742ed8113032a2044342937925f201a408092070e2a0d822c8c0c727a2164208bc0c7022e4be49bc80690bc2225c2c98b0312d61ad450788130c9f274c54588610e2a1ec456f45e1818e080c1be8b028b27031c44b85918c762c0a08bc6ad03ee1b342e2860f08d211bc23592f926f204f44e4897322a222fc4ca85dd0bb61bac0898195022e20442c880c708d2481c7be86850d920d841b5c59515010d8604d8069211a00241b583611312393a2c8c58b1559161e8f087d1262620ac063846f08d611b457686d30c3625dc459924f0af10df60638a6b15690c1609e92f88447088c1be4229818e28d4101d2f9032745148848a2d26f103fe0f486d514b62a544b988bf018e11a40f58ab51606442444b811322ba20442f0401b88d211bc236801a818f161c0c98aad0326197450c80ff1576444c2bd8895060a08a455882031546193c2c880c714da112455981850fa220ac2c945918452064c558865d14321b5407f8abb222615ec44a830504062a8c327846f08d611b42b8879912c22a5c8a885910d4d19760c980ff1576444c2bd830504522ac41018aa30c9e11ac23692f926f204f405d9191155903fe0c9865d13de0c1410185c508d6217c3cd81c3143244f407f8a7b103220946ef479b860a1ad442d819304522ac41018aa30c9e1e6c50c92f9027a1fd4150479b860a08a40c98ab104062a8c32786d511d1197632e83050452064c55882031546193c234846f08d6079c50c844b25f21e6c09e8abb0d6a17744b389630c3a1fd63698aac8cbb1afc18281930226045c94a8a7a860b064c1018587154608a4558830513de197455792bb19f229ec55d83c7102a104c3c191c910b229544de90ed21ea3ef455443058326161c36d8aaf04522ac41018aa322ea44f433e8f6114aa29eca228abb0af6196c1828fdf21ea25222c9c46f08d611b4369856f231e186a2c3c2290406161c44c8d590d0e2b422c3c89915a21afc7a585638dda1afc7be825f23aa477416844e38d6e0a8222cc6bb1e95006e359853300361772182c46908d6256a114c229060a19dc337864b08d2158c2c3859308b22b5c4fc84e3129222fc31d8ae30d7e4cc47be88110226178222cc5930b0e08a418286770cde192c234846d08b227f4271894911e6097c05385330a6a1adc3d38fbf15f5116611483050c9611a423786b308b225b453444598b0e08a4234846d08b1164e2c3856304520c14337864b040611a42368abd158a1acc2c98acf0c7625b422cc45904bd164e3598229060a192c234846f08da3efc99887a710223c522c3c2030ac6161c4818abc8b0f158c2c9858715a5158e182866f0ac619dc4fe822913c2079c515463b88d211bc53245638d7608a436c82030ac618ec2bd87011136167c567463b8ac608a435d8f7d0226278418286770c9611a431d85e110224cc451d81e7140d18ee11483050cee) (ReplayFast.packedGroup 6 0x31c07f8531146a002c32585b9027220f457686d70dbe1b14354828f02e6070c3e288c11606090c42d852115be15fc55c4139818e03fc2988a350386002c501866b15921b7c36285b90d52192c54e8435027e0eec2c8841b0f8a10fc581885b1182044c09c8a8b063e2054209833d121623bc1fc8f8504c620ac203828f0c7e12ac8bd459181fe031c5018531146a07a60f48ab48a6303fc063800b140619ac56486df0d8a16e4354853102de001c05185908a631b7c8f144819ec2280a1bec43d0dc20df49a54469818e03fc32e43ed94ae29da095c46b0f19046e2a4811681ff002c07f812b08d20fb4298401b8852046c240801b1e0d0fb636587c507da176c77c81f10bb9164e0b185928bc302142c9d1450a7302c405a801e88d71d0c3a091c088d3198457d4347a5f24de40ad8fc528fe283492a41eba1d20fec8c1412b81fe002c09581eb1ec2195c58041eb8256192c0f5898b09120d1c0b18159003e16e436286df0d52027c7e241eb8256199c4c592970e9e04c45678f0703d63e821a3c98b02621b7c9698971068e06ea0b7c6c502de0ef41218dea825719a4362864b140e4424333865713ea27fc3e2812b13de07c44ef40ff801611a423686b101fe0fb436292bb0cd227a423586670cae24c499081cf13ea27fc4ea80a7084a4db449c89e70a7227e2235c3ed25761ac442d864b08de11b44f486670cae24c44fa89ff139a04ac4ef81c3215d0fb6334846a81ff07e4358846d08de216c00586e70bc2273446781c307da164c9538fc515522864a3f80fe8bc30fb435885e1254e43a4098840910ca204494b81f915522ac496d8655154517862c983ed8dd21b9c35887b107d9164e2988ef90b261b442eec6611455176e3308aae8b273be40c086b110b611bc236866115ae29445438a2b0b2624c2298c6570cc22bc21f6c46908de11b4298893913aa0fb4433459383863aca095c6e10b7204ac09b8591239e0ef400f84ab149d164637085b90d8a0784561938b077911ae33089fc86d7453c5168f7c84531b142dc836a8237011c3c78eb92381006e2a991c08017002c063801b02362c0c57e8229018e1b2c3e2863083d7474c0988f068237046c005801b03d611ac0f78a3a89c7029c6a5446b9df207d450341eb82361b2c3e281ea87d71b849a5843d228a44241beca2d03c507ae0fc811b06fa07ac2c8437d93de3be40f78a1886d719c4303411b8016006c580811b1562080c0f88a2e8237002c44b93d103de28ba00dc0c702362bf4358801b156210fc0f78a2f0dc607dc9e18af10c76204c507896b1512274c38a8abf23f10a8636794be8237046c0f7811b00360a8450c836b14224aec515863b102625ac4e9948d23f2282c3d890ed14490dae2ed8a2b254e07d44ef42a19df2112c36f82a106d6106c4f881f513f90dae77c81f513dd0a8631d896b13a61c241f588e90d9e3be40fa89fa8237046c06381a980362ad208dc43f0dbe031c08d8a3503521ad457992a703ce280a0d4c0c70dbe10fc08d8a350386216c237846d03522bcc95d8a8b03a724c400ec9cd003a233a0d4c0c70c76204c4b589d32632218453187b121da2b7a08dc41b018e27c49e18af30d6a18ec4098a0f12d6193a00ec6d715d9006e06381f903da07cc57e8a351df2280a005c01d0016006c0d481d31ec2046a0e9c0c715be11bc23581d322c2258c57686d315b2187405d80c3018a04f451a8ca714e1074e36580c708d211b44a889670542074c1b542a1818e11a423781130262177457941a9803a002c00d81a922121b34234846f022604c408d8ad70bba22fc4c986210dd506a600e800b0d9a006c234846d0b2e1abc8a280a70b25006e2f0801b03520a84366879908d211b40fc8aa90b2e1bac4ac899314aa23cc21290d70a650a860d4801b0bc21e640638adf018e2ad41be8af30d8a074c15087b922ea298a150c46908da2b6ca3a41d3818e029c05681d3084a298a0d4c01b0bc21e64063846908da481c05381a915be0a841b5c74b0a650a8606392a705422bca0d4c01b240e4a9c2f0879910b606a43cc836b09c618862c58ad289c7138c0f78a2489c73df434e846b08da040421e81e5027a02ec8c88ad286d71b3490380a708d211b43cd41a98d9a029c234846f08d611b456b85970a6625444b188cf0c3a070c09e8620803717843cc846908da044c098812f09c606a4053801b0d9a0dac56b879b8b2e164a1b5c01b0d9a1e64234846f0bba22fc4c98a0f06d61baa00dc0c715e62b7c00d874b8b022bb2271c12f0262031c2718131025e1d2c08987990f3607e4557479b8d9a11a423785dd0ee722fc4c98aa4835304bc09885e103521d2e56b85db150106a60978131018e06a4271c74b15e506a68a6869d02621b342cb81a903de501c51541a9818e10f40f1813d0352138c2d58de08bc3031c234846f08d62b8c58185970d9a1abc3b9811302622bec2ee801b12ce029c056896314ce1874212813d03f207bc0e88abb0bc228ea3b9c0c716061e6c90387728f37031c58186af0d9a165c234846f08d611b4053853312a2258c30e813d03f207bc55d810114751e6606386b10d6e2b7a08dc0c702362bcc3598ade8e97176c54542a192aa25ac31d411b8d5a1abc56b400b803a002c08d81ef05424a9c08d857903f228622bcd47f01fe3f12150c11b0542)) (q (ReplayFast.packedGroup 6 0x43ac33381ed28062344617863b17d9199e89e8cf31a4a3624209896d11ed11fe333847f0e96321c39b878519aa105414491271a8a472c6dc479b902a204c69f466788fe11340f789030e961e6c5db92a7185e204c35886670b421e147058bca8f3711fc22681ef12061d2c33385a10e964da44ab92a70836256c09681cb0f9a16ac02080790f361b3c4a889b326e6082463c49b39936333a4a8c9b326e6358463c89511a6526ce64f8cad12a231023cdcd6918fe1e6c4a8c8d707720f5c827447f88fe26cc4f489b312a21d2c4ab8dc313ba51fc66a93731b7126ce0fc847f92a211fc3a5495192a226cc4f389e983da30d24f3c9b312a21d2c686842f0dc64be488a81551ae6279c66a8d2d1b72472c1a383b71a8a23646e449e78dc644546b9937925f245d42ee8dc9223e35124efc6551a65206e217881a93bb10949e549b383f22542333c97b0b42199a4bdc81f12ad11fe6ce81ef181636442c5847f19724dcc6c48947a8fe255a23fcc0b1b221b3c23f917512f63492481c951128e240a4a7d27b1319240e686874b254e372435a890319aa099440993dd1b72453c053886892071d2c39bd2a71b92204c8768db90d6a240c3d887371345251e0f7874b254e26cc4a38bdd179630bc20a82650e12253c4ea914f11fe029c4c6494783de26cc3a5843d0dc64be49e18155128e271e29c914e928f4be40aa9369083610f42d09379138e0d7c92880a1240e3b0c4a384069393247419549c7a54e1ac40969207014e271c6838cfd1926198440989590d2e0e6a4e3c9c7198a36cc46b826527e9271e6968ccf10261ec44d18785188126ce3a590ed129230842cb8667a1da4a9c333497792862fd24a8c74b1b3a33cc0f78c0b12ee32e44a88d89239634946c886cf0b16368c00b834712f7365c924830a92ef36740f78c0b0e9643b48ba8d891b2e165c9248d910d9e0c2c69292f90bba4de24b6c7d71b21259e2cf93948f1f1b443c746678cce2eda4b0c3112965002e453800a92b71b248a7947f1efa02c4091835f0bed25563c283c510b10a6e148829b080d25463638d90929310644a4874a929f2f746108d2d1795199e61a8c21185e1ac43c287b10ccd252697c8155087a1b8c9e1937926d2207c2ee888d26d6101c9038947809a24d6a4b891d8e321c7c837490b825e06f2481c5a12751235e3d887b31989207e09680b3240d1d2e40f874b174207cc6cf81e713c230da452c30d1911207e3a588d7114a07b458d8903171643b45a08303081e4de497c80690e2a1ecc5b1881f102a0f047968f349207240c0f68b1a92071afc4818e031681240e9b98b928e171afc50d400b80161c2a474c00b23cd229e00588a691af07cc45248d1886210bc5ee4443884a110a461c0c507cb1f5c1f2481f882a3f7c384881e914b22943a5856316ed11662d1845891831e0c42b48b38f624f121f2c7b10b320bf44d487f907d20f9488048a58e96158c4524741814e43aa2b9c7410ae5229645281e7181522963a588a513c236442c68f2b0dba111c0f18a291972105435f8ae5019221e469280bb24da4dcc3e88d8925aa20ac45988151fbe3a944e98d9711624a4c42a866b1afd22ce4f083bb078e354c6928421088522963a589e119e62784702888f9972364443ac7d7018a49ba3a5c8750e9607a243ac74b105307d40fc8b76903f2d8c95d8b98903710b46734009801228f23ccc6cf1b891d2e3a587991b9e1b8c40d8cd503ee43b46e48db90d6a204c2cc87b110c227544d889c1190d206e20d937925f2370c9b9881b1b711ef618f89648f331d2c3cc87bd0dc607d42d081f717262e647bf86cf10262fd4185899316c643d434d91f90f622e2a40ec6cf1725206e8a786c910511fd620a89dc8f83165c4ac47bd8f321d2c0fa85a126f202ec371843d27864be420d8b5117264bd49b587d724da001c00b80a10e72481c5a08e19147d1ee697a84930b551e8e97e8aa08f37332c63f82091a751e660fa8ba08f1f1b3c614474b8e522e7c0f38c348e6f1e14643472983de07d458d46e78896107400a8897244a0b4c9b393128cd30c8493e46679026268a32ec6b51ec5195640a926a8c9f1e141a083c51ff518ee1e088d88c63509c00f45638c52097c35f86db23aa2ba444c8f4b15a247742b18b490d5118863d98fdf102a1cda221c6bf03fa073c01f80958886025404d92648c3b206435a8e788c0f442451691448bbb04d4761809b06bd176e2138a128a6343d47ef410b821614c22c8c89727a114c6037817a89031e0c2c290e488df16eca24446d8ee24dd207fc77701fd06a63948a230c7d04fe36f85b90d8621d443d881d07f6223c8eb889082731db427492a481ff45ac25a806d2255031e20e8fca803b1f5c21b8f66801703fc063800b02722bcc3288afd003a2c0c36587c50351007607f80c7003a2ad407f80c7087e04e457986b51026002c3328a03027e2a2c8e5913315be0bb452584698f0a26ca0e9c599134504fe06380ff02722bcc35a885b0016194457e866514063be451a81c308de11b40e9401d818e03fc09c8af30d6a216c005865115fa19945018ef9146a070c237846d003a49c209cc13f018e03fc005813915fa197c50192a703d32274018413f818e03fc005813915fa197c2404139818e03fc09c8ef908d228d209cc0ff018e280c2988a3503d2) (q (ReplayFast.packedGroup 6 0x3fcc7ad904d1e4208e490942f583de07d4151819105ea0f9423ac99b163d0f9687681ef03ea2c543578b0d1262275449c83e5163216e436290eb014e1b7c354851911650f96357893113ae250c0f781f5069a2c5a17ac2a313360bd21aec67906b90bd615192a703de43b40c886df07ca2eec5f08c2517e230cc17a83c50f0a198440b859710b226ec4e188ef13621fec3e893ab0aae300441587bc87cb0a8c95381ef21da06441f28be7183e2ec446288190cc2118e1e288ae87cb0a8c95381ef03220f945ed8beb176a0bf4a4143e58b2e0a8c87692a71aba07bc0c883e517a21984498830b13aa1a5c34a893908c50f962cb82a3254e43b46ae81ef03220f9440982fd0f62268c3c28ba887cb1b7c15181ef0322104c46289cd22c20bf42e488f70fa24eac2ab882b07c9118e45984e30e250f965fc8661076247321d7c88d080d0d7600f8a2722950d36367857d17e90b2e33c84ab0c810a8e0fc819103de32048768c05084a43a46048bd3180e0a662cb86cf0b9225745fa41918dc205c421290ed0322111c13781e503c6032430383bd016604d40e580450566101c1ae804c84f31a54389419183ea43b4370819103ee0fac6ae92a104f22d545c78b9d0cc2165c5cb86cf151a172213cc19121da1b840fb81f5087a078c0b493c3269602ec950842502e21b9413c936b240e49dc3dc93c103b60d34a538813169e2e241f28b9084f310f49e1842501a24dac0038a3f240d07fe05780a50d4243aa0c9c3af218106460fc8ef903ea4de48768b710d5e165c0b884250dc2112c10192f9278627c45bd8b75143a204c0c8936b03b62dcc0e583490d9e491c5fa87a71462264a0c8cb7b16b20c2c3678b7282bf16844bb40918586235c1a3809122ba1b2c8628749254e44344138805221210740d1925f229a057c21d846303fe0b2c23a415f8532057a083d25f009a47043888edc81230b0c8e391090d960d1c8a6841d11aa235c862915d0e9209e49e683df0872118c18a819300620644881870315fe02444c284ff105e46d4083880505460e9a0c8c6cb0321064e0c98728832329149849337013a064246bc347112e0b0a46ac2c313360d1a469c011000a04ea468c53f0b5522de01c930e8f373dfc9fc8b9e868f0d1c16181930f3623440f681f3116e2c6a468c3470586064c3cd8c0b03ce2ddc45bd13d1ec222547a28f291e06379a1a3c2c303261e6c1a381ed03e62c6c187913d17da0f0488488951d06200c0da9008868f0b0c3cd81931816079c5bb913d1a4a3d848848429112a3ca411b8e830ffe200c6f391b51aa61a040da83470e921e2c1d8945d0e55229e243867b0a1d2296331881710b120a63c193048217042c170480d914e23c23cdc2c30f3636740f6820318691eb6059801e8f370b0c0f781f90406302a106c20b041a002a3ccc0ad0f6a0a323c0c7d724e51d2e4148b9f03e636720c9c6e308960b0c0c981e28ccf1e043d687fc8b931b3c06285338fae24f2161c533114a0b0a299c2c30b9214cc16182ed11aa0b0c187830d18d914ce16185330b930c341838c408a6720346e1874b0f3243b46dc85810a360b0c17684611ae64a9c6e4866710b60bf4686881b0a4a258461a83a91a8a1e6c0e186d7118a0c7c4e689d5139603bc46789390b9214ca406c74b0f321684953880d103625840f78c29185e2fb471286cf0615203616188b703de203245bc9490f31203617e8bdc8ef34d4c40687788f330b0c18787991b3a07bc605488f82aa048c469479985860c1c3cc874b0586206c1a34799861e32e21a3c2fd061e33ca161c2c30e9635641a3446d88ba3f521a3c34708da335c3a582c31b3e07b461b913d1a8e22ac6ba83ab063e10b49bc92f9017604f489f8927125a43fc47789b106f620ac96a87d124e6343c4ab8dc528fe16346dd87b50ff10b0e3a5834708da373c44782c30b42335c20d8c8903de30dc9b4943512b635d42d58dbb0f9a0ee43da904f08ba406a161c5a11a1e22dc9538dcb03de30dc9b482c3120e250c3cc8bf48587343c6ba843319ae099416187d71b8922de05d80c126f230da236c74b116e234420c91d511322ba431681a308d923461a38d9f116e38140f68c36911f0d1c44748b7868e373c45b81ef186d22de3a58347111e25ec1a38949111f373c0fc8d9e903727744ab47418e2222da39bc6bb0de21aa223fc681154d0d1e23f8563068d18863c19126868f11fc3a58347111e1d0440d90ed227a103c39b843117da2f2c1e086208e6f07b439b481ba27a103c40d84311842449c3c28bb69037206c3d881ed22462fb240dc81b1a66448c8ba88d68e831b6c89e8d250e8236248768cb90f663f7c4ea89b11b2216343fe87831afe1a042154741a27a349420986bf0d6e1ec47de89d5127236449b98f330e8232e2447c8d112ae51fc455888f1ac244f4385842d120634ca447c8ab12a24dcc447842d0e1632b2447d13d0e16223c64f49519ad21ec489e842d224634ea468c9571b221c2ca3f8cb926e6362240dc9df0ccf1ad435b8db28c771a042d443478e9611fc89e863b062e199c0f6834711a21cde5f6876117950d1e36d913d1156112c97c881b2786055439b8539068e317c412879b034a3a340748e368e6f1cdc481c761111f2ca4662473799be34cc6968c9e8ccf223c679463b8db644f435f90ed22ea) (ReplayFast.packedGroup 6 0x3ca467c8e83051a1aa44088b190c9623f42d886b311c9291652282b7062e2a3444a93c8951b0bec1798b389427108c5094a8b971a2a2c5d18b33061a2a32545cee515152a3635b87b10b321e1489389a30826204c5b292bb173518062bf86d70c012a2e92087bd840607a21d9c7bd0766464a544c3ff04e64c224dbc53b2872528c4dc4387860e27044db838686974afc17542b186960ac2543d081216a13547304a83a512498c725450f8a2e1db42874a2394462d1a312c0cd078a4a022b1c89915d21b6c8ea86bf04be158ca588f4b23ba1892540c425120529fe4e08b2694f729ac5b84a35968e0bf45b48b2706320f8451a4a798b9245da536d1d91299127641991cc893749ec536400b8936127400541438b1636ba0a0c14302822fca53bc6e308964d9253ac4e31791221e4438bba86c7225ca1f429185220d8a538d19525a9298e1398a6286cf10141ff836694df22b409d4a6d86020e1a532c7cb142207d40fc8b70911b1b3c4464a5b8b7252ba508c7cb03ea064452b8b3d07d616845c7948d0f6627544d889c116551b0e36191db027d1f2e2cb819103ea29943708a11088e1b942d5847503ca296c53681f9015a4dcc10187cd0f960c1c3da901b1d32431c22e82cf2562010470d8b3494db07e45b9859103ee106c5cb84e31721296e0c88a690dc216440fb841b14b529ae3e58b7294d307e459c47cba6e62dea00ac01505ae369a13ac7a104ea128a3cec79d0f9529965328c8094cf1f444ff4a6583de07d40c88b0914ca292c58f4a65a6e62c5a531c441245109d613a82e294c303341e1928094b3138c6134a11942229640c8890103ea2d2c5c78b3d10ea2e1a3fac7d705e61fd252ec5611261296636f8a110836292c52c81f714ba07d45aa84e3169d29765088a590dbe07dc525841b032207d452d8d2d173a0a645cb4a5b967e138c5a24a599422292c0c88a5503ea29446968a4e92030c546d345958f6a165449289011f19295e0f781f5162929560f781f5161518061798265086e146c3eb8600924b1abc4a18925162529460f78b08949f07bc58f4a4b8d961f12524c7b10f6a2d12485c7b10f6a2f3a459c7b10f6a32ba3ccc3070f310e0635b88b2867f0e0419f435b86b64ef237ac3d71215164e0ac85928d1f10e434746538ca61bd2239c4eb08e528f6030898894770c4491a43438a4a09bc21d831108320d0a465c4bd119528d615b93709463103484d4a2f87763f5a411c429104528ae217843117ad0296052801e944b1ec4a3a4a2387922c8250ec6cf17b1286e3c28bac94331b3c3688c068a5f3a5c297903e85df1034177434da4e245541a64a11942206440fa81f9148a2ce45b88b471a5a2dea291cd951b0a34b465a42778a4609da508d3791901283e13894ae8f2f48ac865438187021f3c1c68644875f525c1d741dd83ba1e5c1564a0b88d61e2a254c4a90f1921c631c94ae81af3b3471980d71d1112ce43887bf0965281e40b8c32940b03145d94a0382ca2a3a254c4a90ed619124ffc6df275527f63a2932a81bf3b5c80080df1c7d022e2dc89fb13f2022a4fdc03d007218124fcc06300ce25c24fbd17f0bae0e8a4fac931186527be43f8644938703044e149eb880e09c4a4b864293d307047d8851293cf01e4128c2511c7e08ec7f0425184a2388a4efc03d260d26e6188826f083226e48a449c3818634124d9c6b10d5e2e3a4c2c0c1018a2c5a4bdd3d5039525de03193c084e3514c20341ff84e207fa4b6c4df09a63932483c96d120e301a4b6c0c3018a2f4a4aec5ad2175256e2dc863f00e24b424a8c76d0c892526367851b0afa15c249ec83d0745241e0608cee89131224289490384de4cd246ad1b50fbd22be38687110e1e0cac8f4482f884a073a3dcc7bf03f647023d0c7a10146128a0b9c1730e4f1c9c3dc41738e4e20ba0b5c17302d6007a446c6d1183920be1e587bd87822d5a3dccb69078e344a3d6d2791a52204c69147298776316a162c2c51315119e34f8466845346fc9348228858b339494b402f858a00bc28946979026177a324d0fd14862b8483943bd815e02cc1de4017802e170425945e5815e13fe0b184fe8b9302bc3d6454d80ce38e2201c4032786223223ac6e1088e07940f1816901950b2e2c585971b090a8e3308c08824319e40904191854606441658c810a4a0ea421d826f21da10940fa81ef162a11d43578407063a138c58c86c525763df4586811313ed138e33084e28597109487482a321da06440f782cb12c215344cd8c3306221b944128bbb17e2168418688170b5640722a6c311087607bc13786e510be20942d085ab0a9a204c40a8bea8a9b407407180ef01ea3bcc74d8e6527a648ea165c1ef03f2277421290e921da06446048c050cc2138c6079109228a0ba40898123015e2f8c00f88170dbe0b2c45f8993069a301a165c1630cc21ab47cf85e50b6211ec165872a89ff056400f44e38b2a1abc40987b123f2274c4ea89d712d624e44a186eb0d2e1a5429b8c111f3d0f961e287850a990bd60ac812303790a8e15190ed032207d40f782f525760f945858b15163211d42cb82fd0d5e204c3d889a30f0a09621f2c135257643b421281910dca183c88682e9025e0f5c15c8ec30d3e1a74057835d003e1cac0b1859d03720194033864913a21004899829d0f2616bc3c180792132)))) (q (q (ReplayFast.packedGroup 6 0xd8a3e5c091139224d43738aa103de149c3e58ec3014e4a9c1748191082e2a8c4a78a74954730cc14cc29918592a860f789350dce2a8c5504aa9a26e5232551c19123962f1c1748ec315463092552ca2d037d2a8e053894e9543272449a86e715411fd63fa8b169543064453284170d92292c0e880a7153a253c54fc1f51611253e13282f3129e523254ec1f5163d2a6e0fa8b16952f19845e44a55a39632022c4c589180d272637386e5068e320417491cb257622744e481f9143b07bc151493583e21b9c0f78bd083e324d43738a5503e2472c95381ef17ae2f6c2cb8661280e2f7450e819112b22ef214dc12f07ae105c21c832108c20a6c8af434d8cae0b0a0f8ca55126a1b9c54b81f1253a472c5ed8bd7069a2f6254bc1ef17a5295649a86e714aa50f40f78be094ab24d43738a5503e20ba467b4a5585d22f824e4c6e5032223d418b90270cf216bc2d0901e926b1b9c52a47158d961c52447c6b10d5a342a38ac7c5112e1a1406985df1df51b9e54b9399080607e438a8a972732337420d843d111e32349508cdf26d24be416986e719b6101c67188331c5e0cac3d9874100051e0617987808e2b24d454b87150805227e9b492f902aa112c37193c326f229dca008407075e2722201c6e308962774212888f222a4f0ca018403075e072c20392d5113e013254cd2fb25a924d6371844b152e1c540fc8203222a4be40aa8a9908360b4c203893506552a6664b8d290fea3482407c80f06552a5e38a81f9152e064404881f50dc62d64876859103ee2d742d08b67280e2d8254bc1f90e2a1b8c0fa8b59166e106c508859103ee02445b38b610d9a52342d08c50945f10f456340ff81fe459c96a42d3a6f21b8c22592dd05a6439c96a4715a7321c522fac8650bea28ba54ac3b91ce91c56371844b26f24be49e18a7708421c544d28e1914ca05ea508ca1115231b247be837d03a12a3e6988a8d876e29fa40ec6cd103929fe41990d49453500492849db825e3b0c94a80b3015e1a741af81e1288e06e242ad1cb23023b0a107c81510aa26ec4de896321ea083a486c43713b509fe18f8411125209fc4868e6687f33de4a0e92b484ff216c493892907f243d413f423394523e1c3be84a7046608fa10cd2850431103635a840c944b3f4c22e8fa292db1334512425d87fa3eca129cfb1037508f611e825d04a608e47fa425d9f8e091c7c0423da0be3e8c11e8fe4848b29fc122824704ba389a122cff5048a39b2266c4cd12da2a1a266c4cd09b2136c7284a8b9c8a413c262904694ff417c72282491fc929ae7308fd9098e3952512d32f1cbd05de5128bcc80e301c40bb4a49979a28945f74a45a1ba41c23cdc1810f3528d62d9939126a122d645a88a488ef27fc1d08fe3236a07ec3ef412790823e62088c327024e04421b2c3d106420d943c6931b0ed611da373c6e726f128a6801826b1f0d1e6e32f879a944b08245dc4219843e08642ae48c18cb62302511c3c1259128863c185850ff90e9e94783a6930b10a43658a2092f34d448e882928c6706e431981c09213146c681417d8a3605f247ec3d311f1088e41983b9028e4d444bc822291f30c84a1948f1814e3b0a472c83326a219444b1890890f323bc4a6413387824a6a092c1250266007a39ac6cb221a3d846f38f0322b91b0e2dc86c2829b109c09f87bf02991a5e3d894570d6e51922efc985169a030c58545378f9a3dba01ac0350ac62a2a29ac5b30d2d10362d98aaa87df146c0be89cc86c316e433786b90dba252c79580c908ea090c9cd8360865f07b458b42378d6644b20bec6d318c900d654580351c0a05f20cdca2925f105f60be8b710b322c448bb80a716e6146c061819b16f61ec41c088f3135a29fa0cdc425046e1ffc51a411d8d6e204c08e85cb10c105f652281ed162e146c1879177014e066c0be88fc8337103c1c085cb1f7905f635f8425039e08dc44a8f29161e45cc4019380806b2a2c01a819b02fa2ce429a8b7082fb066c0be86bf167a1ecc187937925fe10845ae8fdf0782085e40a929f21de28c20bec19b081e3ef44ea89b113a6243c3d8830f10be1f349bc92f9065e449c47b87d10d7e4bfc96a8421166e4d8c40a9123042e1e141e0906b07de2094934833b0b8a05f481e432fa5f24de4034830f1a5a0cbc064840f1f7a275449c88ff0f621adc35f8879015a263479983f122462d7a197c40f1f7a1ec418780ad144628c20cdc19b04062e3a0cdcd37168a29242cc80ad0d7e4de497f842116f60c3c9bc92f916ce0cbc5a287cd07820e1c0cd8e8b203640c480292b1145a494437c83dd071a38d478880410086408c7ed8f93202201442e7873483370adc97c937905ae515416792d5096a4d8c8278e95208e3f942d486f9256228b402f8057096e41647228f17033623c2197cb7b168a10343e6831716aa376c6ee8e8b085e099447c8a2d24a23c44020832f1f2500d654588e5151a00d459c853590be29aa01ac6b7144a27544d8893911fe274c4b5830f081e217c52486bf03da2c249ef8599015a449c4e082170a6e14d479b8a3110a6213c34c8b0d006a328c2ef48e59516239447e8429151e1ffc5a34a8f8ffe07b458548e591ca2a365b88a4583da2c52472c8e511fb2dec0f68b1e91cb1afc5468429228a442498480a70226027c5228b111612103413287b50db6) (ReplayFast.packedGroup 6 0x702271cbb509c62ec2238c63317d10fe620a8c5d0e1234c21a6c2091f9d09ae1e282090f0a3e94135906283d730cc1448bb4835f002c0fc81af03d5093e10482ff06363e3a0d7c00b03f2093c19b81af07da07bc1a6424f83f2002c7b083450cc206bc0fc800b1ec200243658429228a44240899309013e093c04e80a707da07bc5f184110b2e1ed41838595124a2f4c4da84490ff2299c507424f868a0fb41a3824f249207bc3578be30ee64bda1f6c1ef18090d0640b83c50f1222d41a043e7902e0ec41fc4363818636521a6d373180d0d160f78c08866f07bc607424f8d9a1b44605424d849e09347304335885a1d82199c3ed05450bbe2178be0854710b49df42a197e208245dd41af801606bc0fc81eb83de2f0a0d7c1ef001607e40f58c0f291a275c4a186b1035e0a8c7e291d3199907ae0fc800b001226142d08be30dca451488481230a7210a4183852706360d1410480790b5a4bac2a484b70bc221f47c98f891c221ebc06e80291d5e47dc303806d00d624cc7c584711eee47d42828b6b0ece0cd48fd415792623002088c157022106be50c85890dd5002e0d792a7001506be22586e300162b540d786e3001600243728f6103d61b14098911512ae3f1402186090c0a16eca10937c835f0a84005867f0dc6112c9cb8203035a4de437285a70dc600242d087cd113a06bc86391e101921a2ca2887a11bea17a405c804106650a862bc800a84e73f144a3936a835f0c5c47a85ad113a407a0aec15d2895050e1d88833118102662bd851c804304f443c400b84e63be404882030dca221c0d793690016008419b834d0541008697c813d04060bba005c2731df2024436682030dca221c6ae81af25f204f49bc80bb26d2255c010800b0b421472005c6cd1aba2bdc6698dc11b6e35c40a180ad0a360c7c32b883307621bac4c8899322c223bc4b188f312920dec30f885d07e216d42db87ab0f6e02640054273835e1b944438203001209ca150c3e705410cde3748d5e85df35742be8db68543359c1508caa835f1b9444393691df206bc169809125f204f49bc80bb0896080c371800926d60bbc20d9207080e0134717891c85df1b9c19b82ef03f2148a177c64d0d9a1ab42c5857505dd0cde32686cd066e33ec64887c11a090cde32686cd0dce1ab42c5857506163402177c6ad0dd60c2c4ce8cc91b1a359449782ee835f1ab4372888725f204f49bc8ef9040600244ab8091025a1b34326882506c6106c3e685ab0b42493437580791322258c8dd882b25aa0b5c51781af1e3e42dc19b90b886c7193436686ad0dca4df441591bb22a226541b186ea910f4be40aa844b0dc64f0c77c82030d92251c9a285390d524534405937c9003342c447851c8287165c0a14725a6e6363a139cc9d1a7234c49b98d42820f251c22391090d961c94214930904e6041c20347238e461baa3e5c1130e251c8e46692f6893b205c24e471585961baa2bec6cd1b8235c4685857d063e10cc32b83b110661bac48d837a8dd3195c1f345758c9a15f428d86eb132245844b18575273e46ea16dc5a105b51a6e5138682893b0ec495a43e787621272177c3ab05dd057e326830a8013002435686af02be1a6c1f392bb03ea07bc58c469b83ea4aec5c443e782be0cb434d83e682bf4e1c004c00902be320437481f514d2080c0fc8a7a8dd30cb41f38c810d371b8c34d466995322f3a1b1c1f90595057e00481ef065a1b941b186e70f960c5c47a8a550c1e1b3417492bb1d86494c712889d1da603940af4363801207bc372844908420ba495d889d0b4207e41b191830e2a4de21b1c2a31432057a151c1f90545057e0fc8c0f17862ab46044009865a057c1f38363082e1b8c9bc92f912960324508869b10ee00240e583571ff10d8e0af92bb03de3c9454f8363153a52344eb8943153618ce2d0920082bf0f5c443815f087a44cc19686e70cd2460c42f937905ae4b5497d92bb22b221520f8c4150e45057e0979207014e472c95d8887082e07bc196815f03e2253c54c415fa21a1a7434f812f240e472c95d83d7082e10ec91a880111f20bb42028a99082a22340af864b0dd2389466086f513521e943e88632911b1b3c52c888c8c67470c17592b10c65057ea4687c113ae057c60f4a999792138c5e3488787ae105c19682e9257604bc88692070d3a221c21e86e7230628bc88a894b267e3b04400885515324aba443d1cb03de0ba46128597179e04bc90380a725763bd44858925136a221a556c415234e1baa555d1fd26312a8e9538bc2954310b46004a8380863392092c3211d7a298c0924a7580d2506210dd41104363c120bfcec323964bc4a1b817e835b06b497c49c98d621ab45ce478f8d9a1e3a108c02704212716a07835922e1259690e93ba92bb0c3c5884631859e08ac3184857a5122a0c93191a329591fd68c293888fbb131484e47d3888e50240ef47a38642105c16394c08b371b9425b859b12b91c5622391e126260b743ee87a280131b8c22381e512964be406482c9257a0022085c40502150b7e16f87d326050f9e3e586e703de07d464086570d9a1c5217bc7f516110afe358878505ee195c36688330772215c4dd89bd138a43fc47790f512860afc4b286eb0fc60f9c4334715882e1b9495d85a116322fd44c990f50e2a2c7c271948d162a43b454f4363887e)) (q (ReplayFast.packedGroup 6 0x209486e80c1015a3a8c9298f0083eb225c39a41ef832223d418b81ef03ea303c6cd8cf70f9a363465e8fc501821ed49298ece83eb00247b081f51b3107be0c8831711ea0cb42e281ef0f9a363465e87b50f5a209481641ef83de07d644a873483df00246c941918012034c0c8899b0ac6371a0c8c0091b2633bc4838d95112a0bf44018ed2826b00246bb83e71871026603785a4802b14a4430400b84de107c64c8215055500260058009002a112c04c86e7265a4de409a80ca802b002c004841f002a06446408259068e43b417481f9066e0d141f685a1280d002e0fc82cb013200540f782ef001607d45ac42efa6f202ec97c813d01321b9c22586e3002a43b40c88425103607d41a3881d13e211b45ae8b5f0aea2d82165c20303df026400a81f903de2f8a12cd0e9190109361ff8fb68133026400a8203190210a436581cf026207e404c84290d96073c0899145040600546408a1d068a002c0c880b7068e0b2c2da41f7821204ea0b7c141068d02660fa809882bf10c4550415d88620bba04cc01501320574358841302be10948768a6519020d1c371844b0d9a27c47bf881510ca275c4a192770dd5057e00a809902ba0cb420981f921da10948748191068e1b3435892490f5a21944eb89430e29057604c815d002a07e419b881b002a0cb42018336813307e400a800b19024be4534815d0dca29ec86889d7128602642908b730d9e162c2c18bf503ee2dbc5ba816f0e95026686889d312d61b2440a86e308964f0c35880150d5204342d88539039a044c7cf8b750b720f3c1a385590d9a02620aec01503f22dea0abc99f00f100560ab819102ba005420c89030dc610fc97c93c302be149200ac15702ba0c4421f824d1b4e0052126c26f062206443728a3b12c24cb412c8343257643b41a794390b923dfc34292d90b4216ac03c93d320322e04126401582ae064416180150b4243b40fa81ef161a2fc45f392a7280e2faa0abc1570b22055c371800b0012005421f86e50836120c4f882bf0b423dfc34285ab0f9a1a2c85b4157802a07d4005800903de2c3200ac15d087e055c37192f92786005420c81910a4a240c0afc81b070500560fa815d02ae002c2d0937901764be409e80150dc610fc20d848313e20afc161881d13923dfc0af838b0b29055e196815d0dca055c20e88970c5a002c2b68259149645746f39109228a02448db92eb05ee19642d090ba85ef0bdc2d093b482af07d40ab42f7801629420abc32d02ba0bdc185800b0bf6064416185a10f1e07bc81a9175103e38944dc86eb014e264c4ca815721ea22c424e89f486172994527846d24ee101416142f7a1da002c52781ef153e0a2412c42bfa6f21b241b592f8853309bc18889b682bb057444b8da710060c520fbc6b1080905760fa815d05321b9c37182f703220b0c36690ed03ee49dc2368f7f02be1bac4c9899521ea22c4a2b8b9d102e255459a415d85321b9c19682f7083210fc9b492f902aa1b8c9e1937914ee500420383af123a057214cc29924b20bdc14c8a4f21da295c0f788c3162d0a6617b819105861b3495390ed1aba0a6449a85a11002193418586eb189a265440b83e485334a9c8768d5d03220b0c366829903de38942d086eb132e26c487685a1254e1b3420c84e30a3a0afc2cd89c085334a9c87681ef0531166e3d88bf705362f9a14ccc330532309217bc00b05ee1b8c373848303ee02444e48f7f0d9a166c209881510ca275c4a185a10dd5166e005848301221b347bf86e7168a2d545ce841104ca16842da8bf50226264c7be88fb0d921e640af42f78016496400581ef05ee2a7213cc279146d02a66e880a88b2f16ac28b435f85fa0c1c1868c3a859b4a1416681cc83bf46240e4806d03bd07861af81e082bf07d45c4815f171d16565cb857517390e2e1858959167d055e0ab8c0117f22fdc4ea851b0f620e2a2bec3db038115e643f86428a6b22c49d344058d9a1472092c3d302490d9620b83648563101415844cd8d6a14d2151c40b05450b7e16f90928907106c508447b8c961332099c40b0265005600a937888e3106c548446d936600d21a0c93519c1043e087880e835306a443d42298d8a08a216dc42512f509e6202877883d7102c79a41af89f2120a095ca27220e007a063c8450005002e0d792a70256002c06381ef1791031e0f7800b025600245df81af0836168454b80c7179e165c33440c78dca031c2bc872a8257002413c812b001607bc0f58bea825707bc0d78009130a09e400585a117d645140538bb5070e1e9c8e08de7236a04ac86d427983de002c0d7846d0012204c356948d0682275c4a1847108f620942d087b305b619e433082792172433c08987cd0a963df216dc2c31c4a1b3416d44718d5a1984238446d88f6002441281af00162fc4183881717e2106c9268bbb054209ac2368f968aa751fc8a780b106b911ee1a081af00121b94063d14522121b2c44b8ff7018e379c0da81b1236a154c975812b0a2d0d06005872b03de00242be88250b3a06bc00586e50b2a205c1a081131efa481c36484ad0b5e1f3484290c308f61ecc61243418682166a13cc279061516d635686cd0e45166e2ce878317760c1c554459786161b2434a87cb039d16562ce8bf1060e1e0c5544589822646aa2bec1af0cc215e63728a4b0d06225c2cd4523954a) (q (ReplayFast.packedGroup 6 0x88c11b8231255a0afa11bc1330582088c16d82bf05d208da16dc00905a50b0602d8133042a0b6c17782c085e3002442f8ca121ba0994696941527c234d216dc85f0b8a07a4210812f064238641e989110e3e3ea476142c1801232ec69382f104ca204c9bf421582660bbc05488fd03d102a60048da105d2349a02dc0090b8a04cc30780a910be016c11882bf087e207c111812f07ae44cc761822d05b60a740578323064a293423282c11042018c3a18e0f1772085438d4223801234645f7822318ad08c600481ed17fe4d0453f405b80121ad442f85c5088a016c86e82971a4e43b42308d3518ae0bb4234405b884a04bc19083d31eba27441cf8ffd0462016a00cc009084a006469340a9801204cc054899b1a920a6c11b40a9801204cc05482bf05a707a417482f8857f002460682151aa902a62e2813301520a5e21281e9003304bc761801907a60a5c8af40a98012364c87680a883d3002419c41d98f661ec4661415b9f92078c0aac3fb25fd04ce307813302fa00240aa81d919ea0cb40ad813326f21b8c2258403192a07a46848fc504e628a20f4c0090606216c2e288190d6a221c67f93dd1eda340c1fb83ee83b300240ad8155254e342435a8819083604cc196936919d2227c41983b10ca22aac64a41558012056c42f8133065a4da497c844b02aa057415f841b03b2227c16994690f9a101ca4b8833000507660048d63118635aa0adc13303b22784455815b03d233ac67b883308160eac010c42d061e113c493802125f107a6101813283b300240ad8133040634420adc13302b6183c0bed2f902aa112c9bc86bf0dba4dac97a8fc501461aa4405891d0919056e099815b0012102c226832d26d2080c97c8d771d3a04f4419894d123224ac94d415d80121ef20adc15b0265020e25b808282b700249b4820325f24de46d08d77027a056c4c18433063e0ec4419837b1b9a23bc4dd849c826707a4099867d1f8a029c0ec815d22ea0d1418786db078205f45de83438f6628c47ef417d87822054053830f08264a6c0be892b085622c432d93a682fb0f04209842f2536195449486b711f63cdc5e34133868a07a436d86bf03b20574099847f02fa2f6c61388c3183d05f642d86b5068649c41f9842f145627340be8bd882670f0440a836b17b63054099865b10510dae1e08815068649c4328842f13a614d45ea434583da07621a1c3c1089a0bec46c8113105e23d20f4c1d902ba0024226885f03d10cf67e290e90262044429c81610376019412e430b81ea37f2136c0090186030468141d983b2158c13681d902ba0c2c6478289188d0c2e8ba82bd19e109b60ec8563061607640ae826d178621d4603426d8d7e10948ba81cf04da3022185c1d90ac60c2a19bc26510d10c2e06081d90d7e057442f832d0db60c2c098867d22ea3f144f688f5062e0cdc949842b0a92034c3048ecb1d8e1e542698ecc866f0c5c47a885f0f9a494c76787b30f6232ca185c0c103b2057442f832d0f5a209418588f5062e2cc2185d0ed057a361c4618d8e857b1afc21281cf04db044c17d41d98012057442d81d919ea2f7c95381c30daa34242d988c50d6a0bec4e688cf02263df4364890919fd0766004815d102a217c018889d254e076461888c50ca2274c458895517710766004815d10be00c444e92a7087e03040ec82bd04da1b247be811305f6334443a8dbe85f716cc3288712857b00240ae885f00622274060843f03b20bba136c009065a057442f889d254e209420d881528d209b43e689cd13a63c04879896b25fe494c14986ab240e35bc089912c83b310dc36a81c3254e2054876826d139a274c4ec90f321fe243c4b588b10526076409e82fb08c20bb415e42fb801235bc631865112a90af600492a708362054209885b0c1e0f5415e892304c6101c19382c102260cf41e28c830ca21332160d2a7240e06f40dc80af0d3509b60048931118a1adc6da41918d663cca0aec15d058206440f68be082bb064420582c106160bec0ae83370db604cc4938929125a24ac87f916111f626c4458826d186645d433e8bcf04ca1e64612842b090230b2136c49d04da30b219bc1ed03210c2e00482f983da30e2160c191065a0b040fc800905ef07b45ef42c185820cb40fcc89503f10b06004819103da04cc49588b105822ffc24e82cb9ec230c2160c009032207b4099892d1362249c8b090ff05f210bc1b78c2b04db1b4c3eb80c50b1a1e0429987f905822df43fd826d0aee1f5439687bb00be0e643b2419183220b2c876841b280a08dc177c31508c10b2e0048191065a0b2c6d08c0f19ee1b6c06090ed11ea0c5c23f8d830cb60bbc33e80d31d950bbe3d6882516610b2e0c880091ec243b47a291091b3232ec0898651102e09663278c6e846f00249538563187234446e68d77042b03044bc41f9a28a3d848ae8de70e921b2c36d9113236a07ec4138823100e477410941ef801200c20c8c32d032207bc0fa8009254e034c2b18dbd187216ac86e88250b02270c77941f5933607d20f7c1ef181e33dc6c689c30012368435f86d30c0214cc65e895f084a45d445f81cf1b361eb4089823683df3d840548e830c76444a054c00901a61b4c6068d8b19ea36642d581c30186160428d85b30d6602a42994191832207bc19681f500121f34953856328d236f461c8d1119b2) (ReplayFast.packedGroup 6 0x1f4405f90f08043041c20583c103da04446b88c3310660082088c8170b66005418781110322300465789471aca1f346b688b30b3202b435986d30a3637946f186a2832312744f282a28223102c35f870b084a30040e781130665041e00a8d571b3612741f389bd181e23cc40d8947197a36346ca80ad0f6a0642024c03111560054083804903ea19f48ba8fc515a2029c18d81110782104c18781ed06862f1ca408ba483eb01240838031002a22ac0d183c1061e07d43d982171fbd07d640a88ab03da2f245d2865108c649c20d1c81507821afc21290ed1206073c18e811305f6272c35b81ed183d0126083881500621b6c0fc8015088222ac35f860f03462b443538701112219f4340883b0af61f4495288250b5242c4876872b093232d46c783070091068e08380310346104c00a867d22ea0c6c08881f50512319c9b98c6883eb30f4659830d2901044687483ff1f8a0444220947f067a21fc49d41a3820e205401881f90d7e20940b081a3060e3f7c14489d3116231ac18d82cd05f619447cb8331204a2164340920483d7216c20641a3902a104c65b86510e12274c4588955187905868bb90ed057a029c6c386971b1d041e08380310db607e445586bf002a183c1e08161034619f47e286fd014e15ec18d82cd061e07b45e782a117763e3c1c3865b121610ac61241a3820e00c445581f90c1e00541e08161104a068c18186bf03d630cc40b831b059a0a847cb41eb83da041a0d1c1ed179d058636d84410d7e1094137820522ee43b48ba89dd12060ca400780110456058424686a905b2128c89d91c3146e1c3c14e92c300c201b43a684951c1e06fc539868118ed041e01881f9002a041c65e86db08821afc0d181310cfa1bf418d82cd18e22dfc3a69203252251320d1c03103f2041c65e83070d7e20943d6831b059a38a4638410783f21afc21290ed22ea073c6c687ad1b36044c3598651225a22fc4de895518e102a63d98a3121de07aa024c6b503e100c600480a9002a068c9538d4118ae19443c280311a320ee44198a9511ca26f45f790f51036251c0838ca107f23522018c00918ae1e1418692a70bf632840048d410062225c6a490dd0f661ad402489a2834700240548031113a080c41b4135801235bc46287b3093502a6004813510be02a4953882521ba106c11b924d049e068c3648f7d0062044c12c82ff04123e5c22e92868347002442f90dd049e20943e6946904d6437c22e8307205904d600482370346005405481f5128e3b9400492a7026907d6004841b249a4a9c0fa8c8b19b21f34a3490dd104a0d3211bc00903460054054841b08764a9c13790ed103e206c292862d062226e41d48407063a043c4cd82370532437420987db110a0b6435486ab10ca274c487833b040e0ab490788af002248743ba423780124a9c4cd8135826a37320d1c015015208dc004885f0836068c23085fb249a0f54953860f21ba2094127826b0d92453ca3f8f7d0226048c4e386311d7a191c43f8881101609e435480610a82096410489e701ee387212cc00904b109ae004824f10be4c743e6906b1f9e0824198825985f6320a127c0090826310c668865108c61c2211bc0a9002a0f542fd92a704620c1405442318012322c66c90dd104a09aa111c009179a308c9b98c2a82ef104c22781771d5105f68ec82a282ef1a4c13f41579c2a4e0c75a40a98152217c099c89d03dd02a600480150152206c0838da126fa33649b492f910560c0c6bb813d14da0a8a054c0a9001204cc004898502fa07b4615858d059600245e6865106362ee40bb824f02ae2dfa0bec00902fa3d846cc417d801232ec40b86512212044c12c40a9801202a4099cc3903da3682054c015011e02a47b0800915020c740f68c3118460f0440b86b32212044c97b896f0fed02a67b080091b16366440b86510d66442408992f7117e26f44aa8c6e802b00542b18133002a02a4307913d19ba05f40f68bd0815300542b180150c1e05f400a913d026602a4111823103da2efc43a8be884631afc89e842522ea073c08981ed00332fac328801924e1088e0548015227a04cc1118d1f21da325c43a8d20844744f410a8c970d8e348210ac6b7227a07e435f842522ea073c3d68d23022644b44b587b113a62182054c015227a07e40998d2903da2fc202dc6510033485c2664015801204cc00c834105d23b0c88692bb1a221a74684801517be44546748a8d27f633d200ac00905d2344495d8d091026194442d910d0d56472c67f8ec3014e070c36a81ed19ea016c6748979146a4d44072897327ce43d400a405b853623f200cc05b0266006497c9379089602a410a91330bba0c5210ad2a708060bc2054c01926f24be405491cb1d86177451440a98012006422586e300b604cc9b48d1908063a746938833194243546968d4104e634d202dc0090266006410186e308964dbc6a44019801204cc02d8019015208549538d41186235bc8e580c11b6a0a4c2cc87b111ba26c44e08c82842b002410a40a9801202a49538d4105d23732054c00905a602a200cc00900b604cc00c822308364a9c6a0812f05361a3c7ae8ec319a2098c40894868447002402d8133042b0854210822303da43a4618422380124c5a10ac009106d006602d8133042a002400c92a70536350200cc2970031016e099805b0582))))) (q (q (q (ReplayFast.packedGroup 6 0x5440f90ed00060244950802f0d7e4384102804d0b5104460888c85102a3152088c813102e3162026c0030122058c008800f024212ac042835d01a60132047c12302b206ea017c0090286023c00a881f21da000c04892a1254e292c21f883d0222209486e802f028a11741304145884a0bd41ae800f075d00be0018091107a1b7c00a843f045e292c40f90ed2542109456383a9005e0ebca4f85ab028a3b44072901c828b03ec0718ef2805f00240b1802f010a06ec6ff811318f6318c62b8c8b0d6e2ff20a1c015103e43b4001809125424a9c08ec67902230024525882521ba044208ac0f501c637f2047c009002a207c876800301224a849538a4b104a437408886790242023c091801f01a607fa088c009091e16bca148793217e423c39584b909a242a4a168e6e805f12ac042802e820f3b140729000811f277421281cf03961794233404d8f9e01d2021c04d150100c681280f51cd5008677f90291d763da200ac0150d7e000c04882050022003c4ee90ed21c2005c2d483db06b9006641287ad120e0c2c7684017907a04842d44015826607bc00c8015011e000c04886df0b563d843dc801723821f0c010401780121b7c36587b9002e045c212890303de206c137886b1012209c23587510ad60acc41e85c9024250a40f680091862308c60c8db120ad008641a91c30e3a45142df80af096500660048015103630346c980c3011e362c2c081ef1a4e109400180910b56008443590e90031008600486df0d96470494b87c30f7e366441a881723863bcc38e87a10b7e52ba00cc009084a240c40486df0d961ee4413801708d60cac63782b113fe1e1416b8eec802b04cc00480190006024477c82f7001243b42d5800301223be40698019084a43a43dc81e903da308c6158c310b320314778881700290066004842521d21ee48768003012233d46938d8b1b32205c6c980c50b023be42d580d31de2005646a8ef28007006400a802107ae443434e843b2266258447e82e9254e183c00181e510aa0b5c7fe8a708007002400c913d00424a9c00a842123960ba41eb896111fa1f34a348031025e481c307817f0dea06e4341850b256200dc10d822325f63bf4001883300121e1463140318012183c6bb8dcd191636f432883b90f0a166482c905f27e6413a010c021003244f4099402185d200660188563004200648768043020e4a3401890ed002a251c01086db08fe07b45f88bbf061e2fa45f287b30b1a196c3c18a21093226b44d790f5122a1c2443184e117d6204423c81310cfa1822021c0310032005401081071a52251c5f186d521da325c36d847f1a42347418387b301861634937865b144212643e889ab238645844b1882b289e15c200cc0190086008401886bf002a183c0fc86db08921f3434581110b5227b433e81ed025622ac4ab81df035a4e5c0968c5f014e045408e8a8f1a29047635b947513aa24e47998d39023a34aa08acd2f1a360edc5454111a51a34a468f8c971a3a0c1c310401980621afc21281cf022645d400a870b004207e408881ed0031010e0218031004207e408a814300621a0400a88ab12ae04b4043857c828700c40fc802103da04ae5f88bbf17d24dcc5f341159a52347c6909373192d010e01886810d7e0054307804313d9006600c8bf080871afc21281cf22ee1b6c4818043021e3ee435491dd2385010e212890308921b6c102801122ea45dc13786810d7e010c1948385091a375a088cd29042a347a083c1f9006102fe6028c0726e62f0a024ccbd0f6a3632021c20522ee277405780110255008601085630061008602480310d7e1b6c010867d22ea3f144f680a7008602fc08383c1102a07b41878111085a0a8c0bb8ea912561adc4588bc7028610aa088c3c106862f02083c0bf004200c435f867d13da010c2bd86db00923f1405390e9081245d433e8015056e20540838aa317e6285418387b30512505418f83b110663f7c1f88267139a274c4ea88ef121e26c41bd8379182605240a2875d044a082c40641078daa03fc18f83b11066051c7bc88db041e245c061865b21ea10ac49886b71b0903fe65283070f663f7c4ea89b10ffa1e0c2158106817f00c40fc8049017e008435f867d13da010c0af8131078207b4600830f063e20cc151892711de0dec09e83db0379010e0188fc522ea19f409881f9002a183c4a38f2b15ca255c2d492b101fe010c244860908de456a05fc03103f21afc010867d13da3f148ba8131009200543078d57197a20cc05f8c0f128e3cac57289570f9a36342d492b101fe010c3da84890c1245bc00140bf87620c7c1b188da804300c40fc8049104a008405f801503da044408a881507820c3c0b0894712ae07640969123139e317c21689d5014e32ac47f8f3682c32fec5e4842d02ed045638581a282230f0420986db0d7e005454682fb24e2435408989d51056317c0e788ff2386029c21287d11e6e2f0418788f7128e32a205fc031009207e441280210f5a005405f81111812206c4a38cb70e4a361a088c4130d7e005417d87090226274c0e788b1084a12746528bf3128e041e6a693731a9d02fe05f8d5102c23de465b8531122d02fe20986db002a0bec32886b50e120f9c089811513aa2a4c62f88ff02c2029c6529415060e1ecc134826705160cc4555882b105a20c48e1820d1a9e) (ReplayFast.packedGroup 6 0x46e35f910d002d045633a86d9154d03fe36e9265239e285a06fc4490309029608a80a481af0bb41408283050a3a02063c6bf252902fe0369166813f480c948408f800602448cf81552305021e05f8c0e803700246508cd9118a334200bc00301223be404380170036000c048808f0d7e19dc2dc8fc513f6474c162408f8006024400d86770d7e438400b809f0db2031c043802f011e10ac1ed8793104a012406f830f01ad037e3c190cb20c6198c69183b11aa1035e3c1831b2051031e4ff82951405023e00d800301221afc06f8087802e027c00d8003012219dc36c86bf0dfe438401780870a1211fc27884fd0262129c3e688250eaa280c1ed82f506ba048400cc87f04ee20d200bc003012200640d6809f002e01263d681ed0043035c5f5881317e1005e04f801b0006024433b86d90d7e005c01080d30892068c2158019009206b441290e1005e03fc06383a524064a4404781ed0cc62f145fd8c33066a2faa063c003012219dc063830f02fd03fe04f801b0006024433b86d90d7e005c01080d30892068c089842b003201240d6882521c200bc07f83a524064a4404786631a46354465b8d9b063e3f7c1d884150eb103fe00180910cee031c0bf80f50f0639ba063c003012219dc22480490db20b5c1648893028e20e40bb836d01d239bc73584c71cb50086001809100360064010408fa11639aa024c16513fe20f450f40198036005c01794a30006024436c847f24a2317c08986bf25fe102404f867701a611248708131104a1f342bd80190286058c0b281a7231652bc31c8893242a031c3458049011e07b407f40198036005c01794a30006024436c847f24a2317c04f86770d7e438409888250032058c0d3918b10e2048200cc01b002e00bc00180910db211fc35f92ff07fa19dc06981bf00320f6a07fc12b01af2054503408f8f9a07b4a5d812b061e0ccc07f4019889227fc41e8af4802f000c048801b002e1b6423f87930006024400d8677002e51fc047819102c606fc1ed80030122006c33b801728fe023c0c88163037e027c36c847f035a209435f802f088a20f4322831b01ae45fc1d340178036000c04886bf21c216a40018091002e050c0b283db0006024400b814302ca058c00d86770db21afc870809f026200bc37f87cd038204b427f811b03fa0fec1ff831b0eea23d400c8dfb279e0f04345411b904a071c8e2809d0236283c22488f5062e37e460d814b022221444218233148238aa0a5d007109640ca0a1c01b0d7e000c04890e109de19dc0df8645107a0f6a06bc2cd067e23d40bf8a010221005e00d801700060244010c6bf01bd005e04f801b0006024433b86d90d7e1bfc870857b005e1f3400b8165026220940108c5f03fa035c089812d034e0fec1ff84ff1bf61a2c090882b10fe0bac8de822105da01240f683c101fe10b418f817d06f103fe2f98bc08093012407f861d03b104860908142826304c42dc898b0452139431f402180060244017801b0cee1afc00b816500421124544857d028f1afc001809121c200bc09681c7238a283a010c09f00060244017801b0cee1afc87080170042029c0b2831700324a2c1ed8c1b03da383c8dc4021843e010428991c50c6e52ba00bc01b0006024433b86bf011e43840dd81bf025a00840fe83ff002e0f6a06bc82511ea0c5c06b8df9109a029671b80dd1da1005e41e8017051e0292010c0030122006c33b81bf037604b401781c7017202741ed80030122027c00d86770db21afc37f81bb023604c441281bf005e11141a982cd06360b8447a8a010222008481988472049050e3cb922b20c6212c86c4121902225d491590cd10a24192081c9ad0695037e2d490e0813f07e400dc02f0006024400d809f02420564081800901be05c474e83db028d040e94b898b22de140c90681030285037e004814b104a437406f8fd482b3006c04f889d0243000c04891090366069423584a902b1027e0f7889d013e4424091801b08d645140178003012247bc09091c1141644e477c86df0eda1dbc8f691c30b26487c29c41218036027c7b091b51415027e00180910cf244240918f61003611ac8a286cb005e027c8e08121034e12a2090c003012219e40df85930f21027e36f81fb104e20d44038121013e14e425141ad82624a5c7e286731316068c541417f82fe1caa0d1d47f037644d405884fe83231b2429c801f049a07420a1c6c5026216e47e2867313f60b1417a81bd02c614e200dc01b0265045e0b2893c81bf04740f681428037002488480df036206d47b081170036000c0488ef9032236040f68c18832316b40a440df8006024477c80de8237220c41e947c822f000c04886792212048c7b091451df2037c0d8811b095614e408b85968237145408d851281bf00bc4c280df063606440af8f8703da04720c8c0091976349c5bf8c6e82ff40a471b84df204905de7508df309be3a7a0b0c5490959057e004930a82b3282c89c8950829325b423d8149150e1344843414989ba41fa0a3c009104a29120a2ce2b200203b47424143801232ec9728d26823b002452440e78012506c65d40df8012288c69383c518dd013606f80e701f237da017c015103e000c04892a1084a00bc137843b0bf618b413889b9015e13fc02682990dbe15e2026c015103e43b4001809125424a9c33b811c805f)) (q (ReplayFast.packedGroup 6 0x5fc0d98129040a0a8c020822908264a9c00181f900360b0c40c89d311621e141e28955224e229432581fb02860bd42a9404182ee05f4188817f025206cc15181ef08b6040c02091cb024a1f3415f92bb1d861194a1994371ffa4abc3a19315047904a60d9810300820c440d081c1025208340048223042a1ecc8a780a7026904a617692a70252076a09ac3ad04120bb45d78a2502261f342aa8f7c82534a9c0e280030586004c3d98135035a27544d887870e5619e417a8553025104d61048135175e16240e541c5814e02b48a79207051e089413b8283022628e20e0c1a10366040c18882ed038a4a9c0e081d3015a0a3c144822483a7074c0edc2310435074e0e58209025304a411241cba7da072a0e2c20d0512088a0e0c1ef08b6000c4a986c905863df40918631022d06860f781b308b6040c020831105da06843c281c104b60ee48e5910d08ca09fc14182bf0d5620440e941c1a57607048e58465025e50cc15f87cd255e508c82f41c1a576083413887b30d6a204c7f689a2836707bc22d810300820c4400981c103ce052c1e684150f6650ac0d992bb04e507060f381fe836707fc0c0807d05da093408e83c327da289470982592782453c030854f1a2e3ac20d6c21b27c608820d1c415264505fe0bf819183d2079c0d9417f82fa0c440de8177035a040c17684150f6607d495380030346079440993e3139a27544d8896702fe19e417a85530322166405689a111ee449c9b9839b0cce0fd413487d10efe1f6434c8557134e20ac0e288e883430d940d041b3802606d20d0ca6322be0c8443b87a3058e018c7074125824a457a020c041020711740f74041862201040f7845b249901060d081b306220bb400981c1054e1d5c386875100821c1c10392bb020606f40fc81ff03ce0a8c00188fd2396099c15f943703f64c542cc8245011a19e42d590948207029c21d81db0296079c106812f11fa472c1b382bf230250dc147828b262a166447d810283b74aec20a93ed0396472c3d9828b11fe275443386b504e2079c13941cb882a0afc13b828b0d6a27ca0e0c01303420c4421d82ed1d86481c8a7800906b6079c13181ff0296268412c41b3882e3f0415481ca834310ec20b8fd082fb07bc44b80130532466415090ed08b6117422a81c105260b6c0be802f22ea3b0c097829105360a9414e822d25fa40bc11e8743104105f60f3829682ef225c0f741678e1a50320aac5b327c6454c30d40a18cca204c3c280898ac22182009c43d00261b849e192a108364f0421e801302e21b840f18155131e106c04483bd039605a4950847100124f0c9a589e12802076c2d58db1147e0d2403c80a104a252941dd81b282ab10f400986e103c602241de847113c211d418885ab0202095a044c01308e24d2c21e86e127860fac95089e102aa0adc15f87cd26d6500404480f082ab059c00989e108e20fac9a5815511c604049508009057e1f342d58db11e46065473141678026278423883eb26960554471810106fa0afc3e680f18b5636c407880e91d310556064817d05260a849b98176814321dc050835082534dcc0aa4101807200dc90340f19be203c47314013887a0244001816700264be439c93fe81330d54166401382ce10f420d81010a4a09bc00980b305e217dc2e480cb0131040608081670122000c9bc92f900d20b24178817a8203059c21e841b145e0404009c1d100261a749e14101820200fc0d08129141906860d0810182ce02440018f7d02021b247fc41a18122000c01f858724ae4be20b3c16725f105b618382a282cf4de4048800302ce05b44e3800913c2181c4c18281240e172495886850f3606841e882c1104a39ac0ca8f26850305b44c186070122000c0b389c70012278420d8a2d05f60bfc17b828110ed0bfe1e886850f360b04412860d1cd63a7c07690b885ef1e6c34292570582209401c82f685f705b40b389c713c216aa17cce73033a41aa17bce6b033a416a009c1cb03a2468400942f1887a106c382843d08361a744568f7c85df0e042e594568503028495e4279857e1f3480d4147828e09841178281151a09e216dc7b102f90b66281803d26790b4e2698313228e0a1201ac113018d0026004803485970024a1442c5801222a2160c00921b90afe0049468857b00249ac42b380124bb212dc00904b50ac600491ea855b002458e42a380122d0a150c00919290a660048bde852f00245a9429380123442147c0091b790a16004866c850700246b142818012356a13fc0091aed09e60048da884ef00246da4273801230c2138c009173509ae0048d9884cf002466a4261801236aa12cc0091845093e0048bfe849b00245f7423780122de2119c0091b4108be0048d80845300246504225801234d2111c00916c908860048d40843f0024693421b8012352210bc009173d08560048b6c841b00245d1420b80122e0a102c00919b107fe0048bcc83f7002466341f9801233420fac009148d07a60048b3283cb002464341d98012315a0e0c009189506f60048c42836b00245dc41b38012318a0d6c0091915068e0048c828323002463d417f801231d20bec00919fd05de0048d0282c700245ca4159801230aa0aac0091a79052e0048c38828f00246d64143801232fa098c279238504b636d870313c61c02095cc0f024300246d081e716f6) (q (ReplayFast.packedGroup 6 0x3e4a1cfc39b05223e42093c1271f2d0e6e1cd93771c210e6e07b80790c6a3e2c282830b1f1221bc4909135264212ba1ccd15706a50e4e7858a2d1e5d0b260f9800883f707ec22681f30236002200ec2c900390e2e73790bf064242a20d9ca330366410c30c905c8367184c0d94387a7fa4ec21c2c08100fe07a21c1c1b503ce07a21c0c6bf00062514048437f86720a4410e427386fe09cc1c0811b16310e061bf81f318110dfe2b1827280b7016c384437d85221ff202bc05f0ebe03548fa80570fae0d2a04fd2030ae6027c3c59111213e41d43a390a30f663eac40a848485d3168c88941b185d204740d8862886f7204487d811086f31b64381927f09e24e721b7c5990f6227021b6c6b9237d0dae36c802b09d6025c3204367a11e432c18190a886cb403c80a830320410d8e806832320150ba608d811c82670c3417e8c46823b0274080c3d507a6005a04ec09d020202741ed410185d204ca04ec0c5037a0f5c06284a7023a0f5c06281b10836481c08092a722123df400191ab104a0b0434f869d01224bc405c8f97222e525c04e8451080d04761eb80c5035606c4081920700264a9c88491ab023a209416092b10e7a3b421b0d05b207e0c0c8244285896e0a121aec4b708f90d6e25b91b086a712dc8fb434d896e12921a5c4b724590d2625b849e868b12dc25040a989aa02a21a1c4d701510cfe26980a881030204054433d8b0a02a219dc66301510ce62cf80a8866f13440544335899e02a2199c4db01510cae32d80a88653132c0544325899202a2191c4c701510c8626280a8863b130c0544319898202a2185c4bf01510c1625e80a8860712ec05442ff897202a217dc4df01510bde26e80a8850f1364054427fa30a0a1a0fcc01303f109163f5827e830709140c141358cee04d209bc01302b903fe09b80fe82171004085420ba546082a17ac18114c10bce2268016803b0bcc00e42d98e8a0b62178ca1304a1042e1c9810a84eb028c13a42db877e0ed462741c18766070459342d3a1da0022164c8df12190b1e46b8347218a0b0a15cc1b5018a0ab4128814b0f0a0f3495d82731026199435a80890f620aa68768258854309bc20c843b080d0a6e28981d30b463ec214cc299140a2e9a14cc0c10186312203fc07f01510a4e74780a8838b05141eb81c501762b1a0e2c43f028b09440994107a48a0712026c04d020d03ae0a280eb1bdd08c60548a6107c6024c118418f8376063a148c7830151081e10381498292145c054428f81521e4c0a4428b82f20b1479e42878bfe4e241704283893202a20dec307061a06f210dc897043509b678c81951c8d03ae07c80eb1d25072e0e583cd07920ee45b441cb83962c92118c231114638ec262903683a714540e980a882ff14440bf80a884c3215c054425184a205dc0ae425183de0ba444b9240845f005c920420ba29a005a0fcc1ff257609cc0fc8299003610ec5639133036a0ea4156820b2862052a105c1f90036369a0fcc1ff056e07e4127820b1202052a105c1b505e64aec13984150d6a0ee4409942b066e23c415641f9a3660d5a0dcc0a7229e02b20cdc66b015102ee8d9801a815306e40548d7b045e046c5b786db06fe07e46c180bb112620ac1058cb1082a21d4676819b1afe27fc9048ea51afa0d84395419b815208bc0fc8d830db60dfc05d820b1962224c415811b16de197c0cd8d1d024a079c601419b9fbe20544df40bb817602a411781f91b0635ec0cd87d124de43b465840bb815235ec05d80c326f2300a105d0ed0337066c05481b9045d066e0cd88990415066e0548d790bc6360c054872b033633b43858d7b26e632c20cdc0a90e561b746968cb1033649d2105c6bf0db616a438041f986fe294a0a3c3190e160c6a054c0a90e5607e41018147024a07cc5ad8815170902a63959379028e07e40cd830f024a448410181f316b62e1459d80a91fbd07e60a3844d0235051e226872b03f2000c128801704c2472c8cf94a91452276c2268147002e07e20a3c44d0e5607e495d82e907a63be40a341f983e6082a0c7c18f0011005689e80148373004c395415f8892305a0acc8970295031640f801321da00bc001812f1d860f5c4b08091015e0ae427f835d003e06e403087930b560b2c6d880c51dd901a697c806926f103161368299018a0562073c15f01cd07d6009824c815b02b4009825883b7028c16841d383a607d40ed81f91cad0a068c2918684ff45b47c8426784ce08a20ecc1d9078e0f140f441d983b20f3411142778e8e4caa134c22305120a8a06bc0d7050d099e3d9821a84b7096c6228c7c84b71ecc3d88c3e84a33b0c00b4245832a062c78441839c0e060c706423d83e61eb2118d039208212fc71f422d8b9e0b4a110c8152059084e1b985eb1125081e3c6850f0f250816828820520d21fb48304205a0a208143f3905e840b1f8c82841f983ea130c73441f583a6076c26c84c11cb1076e26e84db0fb9074e5358fd909be132484c40978d3e025a0e5c3cb0e5107163f79243267907061d9928316b106ce30a904a82ff05fc3248a43118d0686280879282ff19240bf84d1097239620bfce51098a41da0bec8eb10e6084a0a1ceb9091e443c43e413b8d42449209ac46721c104a62dc85c10275049621081fd018e4de451692f880831e4c84c401b85da05f4188810302ee) (ReplayFast.packedGroup 6 0xd2449f9157024e3e5c421852b06ee3e62093c0bd025e017428680bf00f205ec7ca8743024e3e1c3f191ad1f363e4c38c871710d61f1ca248821138a0b0a093c0bd1f1e212c093417b9f1602f4097805d0a1a04ec7c480bf00f23e3c5c08f9302f63e5c42888430a563e1c7cc8933046a47d47bb805f069905ee02e80bd025e4d34286413b817a3e3c3b1875f0ece3e647ca8f77046a3e1c428934d1f2d04e604d923b08ea034202ec0bd1f1e04bc2848f91039a0174785812f0a123e4405e8f8f109a211c7cd8f971f3221fc1ac83991f29017609781b100ba168c00480bd03323e3a02ec1b10b56149c09785091f2213c47c5875b027224cc8fa813b02f60d3402e805f1e5e0e347bb417b817a3e3c308861306a63e6209dc12f09e23e2c05e8f8f0276183c30994a11e5d04ee09781ef0a123e442788f8b0eb613f47c480bd1f1e235c1a6804b0c1a3c2c8b882b0827304bc2848f9109fa3e2439880bd1f1e0d7418985c50b9a3c2c7cb8359116d04be05e8f8f025e3e2c18c8079064648447c8412f896202f47c7876d0eee3e444238f98817f02f47c7832b0cbe02fc7c88f9b0316211c4298f991f0e04bc0d8887f0012168c1d7412f8c1e02f405f8f8f1f22211c7cc88531f0e062c32f832b0ca20d141388009090e1b040978f2f0c263e2c3bb84f1072904be031839102f646842de40bf817a3e3c32f832b017e04e427b8f8b0c223e643b580031f3621fc09d40bf817a3e3c195860f017e0e9c0978f2f0c263e2c27b82531c2104be3b580bd1f1e04bc70881ab1f0e21448d68f96817f02f47c7860f073e02f47c7832b0cbe00242d180790c1e080479786131f1613dc05f8e10840302f47c7832b0cbe00242d186bb0c1e08047cb88511f0e0e4491e817884031dac2d180bd100a1d0c1008a7d0a3e2c8c9a792e08273062c05e8f8f0cbe0cac328860f027209c400484870d820e9c3b5829b1e5e0ea47c3885116d63e5a14dc18b017a3e3c1958e110c260a6c7c543a9a3520e44a308602874f02f47c7860f073f3e647e186111e5e48e47c541398316384430781388317384405e8f8f0cbe0cac328860f1f22211c42688531f323e5c7c3891f1eee2804028834500122cbc0c584871f110e6e9c98a00868b02f47c783451e5e184c7c587771f22183c4268f9b10a63e5c43f8f87232a3e541e98399a9121f847c943459f2202f47c783450eee3e2c02b8e11036207321a2c60f068904ee05e8f8f0c263cbc307813b068b3e4405e8f8f109a214c7cb91a91f0d04ee0048f95017a140c28480790aca058c09d934f228104e602b8f8b068a04e47c4434580ae3e2c05e8f8f01520a6e27783a684a7015c7c584ef00f202fe3b680e11d5e4ce405f8f930fc63e52097c057096a3e2a02bc0bd1f1e0c9403b80bd1f1e0e647c4839f00ae04bc3098f2f06e627f4500412f80ae0e7c1cc8f89092e01dc05e8f8f025e0a6c7c881d3140221342d1837304a63e5a14dc39900f70e6c7c4405787323e2405e8f8f00ae3e5c1d384fb109a3e4202bc3991f1201ec05e8057073e01dc9c281be80f702f4a338057873e0e647c48053092e01dc0c080bd074e13ec7c8807b0eb60ea414d8f0b004a020c45c91f5069a0d143078f872352247c3b88f7700ae3e521d4c3a707323e2427d8f91017a3ab47c7434587520e647c4849700ee02f47c784fb1f2201ec42685a313d23e5a03dc0bd1f1e3e4403d81cd90a63e1a03dc0bd1f1e04bc3098f2f0c1e0e7c1cc8f89034e0e447c880bd1f1e21347cb874f048a17f4a0f8487039a3e6c440807b0bd904be0c0805307323e241cf83ab1f2e02f47c783450ba23c2c07b80e901ba01e473f8eaf0a9251cc062812f002d0d1605e8f8f050a21344be8f9123ea13ec1a2858d00f10eae05e8f8f0e9e09142e2828512fa47d41a6875b0ebe3e449a68f94848b20141229158873f0e647c480bd1f1e3e644238f91073713ec1d34399892e060405e8f8f07323e6430887a91282212c7cd89811f0e235c14286450b9e069c785439983020e4e05e849700ee11e4289876b1f1e2dac3c68f970b9a4aac49b8981050a214430786131f0e4bec1a9c3911e5d0916128882683cb1d0c05e8f8f0f1a2dac38c8f990c221ea44a08981050a17148da82511041049e5b58f98817b0e6c7c8839f017a141c27684f91c223e2c7c480530e6200a40f2812703021a0415d88bb22ae0d4c29385aa824f0e6c7c8839f017a141c70884f91f1213b47c5805303ca049c0c5c0290e620aec00488bb0a4e0e62093c39f017a141c70880e901ba06540c58e7f07263aba06ac5a3001102f61d581e5073e035433a80bd09ea3e2c2808f890d0201e41cd8f91048a1fb47cd8f9300f228f42f58e7f1eee3adc4658999024d03561d680d51f160e6c7c8807907623e6431780bf22d90ec61cd8f9100f2210412287ed22c50eb61cf80d51f1613d41d840d581aa07961cd87851f21035603c83ad1f120e6c24b817f076602f47c881e5076a39fc75b8933048a03542f58f770fca232c4198f98876b0ecc1d6839b092e05fc05e81e5000628f21d9c3ad0736125c0bf8f8900f20ecc0728eae87670e7c33c860f07363e443ad8a3d1cfe3adc897893300be47d47bb83490bd615947ca43b19c2201e40708eae875f45b403c43ad873e14041d5ce11074f03dc03c43a58fda)))) (q (q (ReplayFast.packedGroup 6 0x2f643988a1112502de2108e18815b07fc05b80ad03dd02de0f781ff0372006c17681ff04ca07e41268411051a23fc4ea815903f209347ef81fe815b1ecc0ac409f83fe0c1c0bb814b0f6608840ff817702961ecc208881110c6275447f80ad014e3e3404f40ada29e07fc18381ef04b202b43da8e8b013e34b40ac409f803607fc19681b5250a02da020c203041900d605e8009055a257401a8291067201043e8809f1e8a2c7a04fc7fb135a43d4588927104e60b4c5848fdf25762c32020c035013e01042ef4035813e02f44ae82ad0db600241748b1f006a0fc458882ad00124a4c139927113aa23fc16980d9131a2c2201ac0bd1622002415682e9163e103c36d834705a64a4c58482730ec2016c01a8b0c813f027c2c68b16813f027c3c28b06813f002405e82ad013e0ba458f8b110db603ec00480bd055a0ba458f8b11043a1ecc1698b0881f726b487a9271252609ca04fc0bd12ba0d1c1488339021601043e887fb01f62c5a020c449017a0ce4148834706560ab436d80090a4e2acc8e1889510562c7c58b88a10da60a0c02086f9213a0b4c04f8155161101061488040824f1ecc584410b817a2c441a38b0b162e0ce487287d701f726ac8b08292817b158c00ec16305a60a8c0bb820d017a03bc0bb82d3003a4be4162820d05461ecc10a8217060e0a2c3a08167107e3d02077c177041a0b4c1518163017a0d5c1698177041a09a40f440e7860e4b0205ec875003500762b1821702c6039c009813d00120ab405e801d052d02f60778897001243b44b282b70036042c10682ad018605e421c800905460c1c3d9926f1d9e1f44468854b0f3e0b9c53a82e50f920ffc05e925d071a4fa2077c13d055a030c4b2858d01de0a5c00d810b1d920a840b640ef855a002400ec01d21da0a8a073c1ef01ce116400440e78656004c073828303920cf44b28899055a16b456e40e78506072485385630d11038e13784410baa29ba06ac311087609bc20c853b2872528c88282ab069e23b2065c36506c60c1419f9012817b07a411180090546086405bc3010412008a03dc145002d01e6a37944080770c3c1838b388017002c01d82b3088623d201dc15d0e160142005c0b700f6002c01d85a300f100ee0058ee701cd002e03d80bd0566039c137800b01aa4902005c0bd0566039c137807b05da002c1ec93af0075002e03d800b147a03ba01dc07b017a039c15983d92482111c99680ca801701ec05e80e705660bb4005898704ad002e13782bd000e0014a51800b0076109415540bd81c6014405e84490bb609bc03d80b705da4ec41c393d3130e28f49d082df0076183401e93b7055e0f6499c824b025e0dec1b6807b024e0f6441280fb20a504be05e805104de0bb403d8449070e510c36d93b923c502f603d80e30c564de405e807b07c2072c07d8ed681c701ec07140ef839603ba071c1cb07c203ba05bc0e3025e02dc077807b07c102de099807b016e01e600481e700a201e43858024826702dc2d340ef81ea03ec71f40b780f60f84028812f01c602dc07a80ef1bd9002e075800b07b104be03d81ca824f0704393830905b5038e03d8092804b0c3c01240d585da1f4a05fc0bf1dc23ba41828ef6817f02fc76f833f1dd502fe18183231dc502f614c8309120d01ee02e811b01c603d402e82ed00f64a9c20d862907021afc89e8003024600bc44d80bd0db20d7c412843b08be06c40d38dfd13d64bfc16e81151cee1e4c3f48e6e817b0c34088407b80f619e4001407b80f6017602e803e8007000c048407b807e0bb403d81b71bb101ee07d80f50f260a4473086f91ce101e6187813280bb03140de4057861e1eb2028c30d060e0c3c61e404f8b5205fa01fc01702360512012c30d1759008e05e8f8f00ba384401182fb06660c940548f9100f23e2c7c4876d2521008e012805d1c2202f47c7819f0045009602e8e11017a3e3c027805100a63cbc7bb8f8b004a3e1c2298f91108e049a012c05d1c2201447bb80531f161dec0278f2f017a3e3c428884b1f2e46bc7cc402380ba38440118f9100f6008c7c880bd1f1e00947cc88431f2e1d0c02e8479040e00fc05e8f8f004a3e644218f9700463e4402e8e1109de07947c5403f80463e4401f8f8b09de01e402e80f71c2100fe05e8f8f004a3e644218f9700463e4405f805d1c22015c00485a300f24d347ca8565022a2e4a012c02500463e444fe8f8b00ba38441c98f88804b008c7c880bf00ba384405e8f8f09d23e240128f972556173449b8981050900960118b6b1f21008e02e80bd1f1e1df442988471f0e3e6406a839b017a3e3c4268f97108e3e644298f8701aa054c7978f9b017e0174708802509ca3e2409d82bb1e1622ec1ac9157291247947c985c50046209473f886d007e0b1c06e84ab02723aba012c0bd1f1e21347cb88471f32214c7c388050efa02fc02e8e1102924d243a78f0b004a020c45e8981050a17141228a7d1041035605e8f8f108e3e644268f970efa02fc02e8e111f16144c0e9805701aa0eaa093c4b51f31017609781270a063e4402e8079017a3e3c8b68f9b108e21fc7cc4127817e017403c812f017a3e3c7c4812709ee3e447cd8853109a211c7c38f971f32054c797813b1e160d64a4483a48277062411641279f1202fc02e8079025e02f47c78f8b0a1a04ec0bd8f950aca) (q (ReplayFast.packedGroup 6 0x109435f81d1003a0bd401783e3147a0b5c0368023008219ec37c85f90461010606590c880472acc009400d8026109435f81d1015e09bc220802f05c60b8400687a10746038c43f888905a21bfa00ec5630025005e40a856123e1004e0f78013002e010400e889704190076011841310b6004c0208163026e0ab406181c30b1a005c00e881500a20a8c183926f1fbe000c3e889cd13a627544ff890f1192085460980fd063e10d413e40518082004c1694041802e010400d84608083017400b8023065a07bc00d8003112e4a9c1608825087e38dc04e8ac6802f0104011832d0026005c11b402380a2008c42f8041043e004c11180c504ce08a402e801b00064a9c0d689d511fe01a41a0843b158e047416088251c6d01a60628229082a34b47c693e10449008e02081ef00d2010400982510466008c10640698436087a020c1ef089a2274009806b10be0104034406b84a20bca034c44d0129004e0c081e700d602b4009801b029601a4064824d0706104c18682890f0a07fc89382a880d3079c0358013015a052c0f7806911ae0604162824f0cbe20cc1dd8051049a083c20988150d1a17d2034c1e700d601e403481e700f201ac0c081ef03ea225c0a5841300fa093c4ff87d107060c3414488f7055207fa03ec07903ce01ac0f78897029607d40c982730d8a296c28c92df014e0bbc12c90ed0a8a027a03cc01300d706040ae92408037158c00d4031834a01e200dc051015a004c05140038ac6006c001801d00fa064200dc01b006201ac33c8563002602b4325805103b20e0c03e820d044609c435a8785027501ae018856300a202b41c2808100ba031405d8111104a02d2018c01b0ac64a9c3388384804703140e2401b8036158c03b8023018203ba011c07d0302158c0c8401b8ac601dc0568013004600c42d580c500ba36c40f782bf0f9a09e422e80f10036148c777403180ee002403f85ab006201ac90e80d302ea18b4188852501aa095c91d84ab13dd01ae03b80dd0206035a018c5ab0176002403b8257286e48ec07f4023804601ac1ef90ed0ac602ec018406b8ac60142018c43f158d008e8a780b10836254c8d590ed0d92158c03b80ad254e472c02e812309fe271c0df80990582209405d80231e7e0294018802700d601b46ff8fdd029e405a07fc07701bb067c6fc40d7833e03740ce8ed88197067c85e40c180060f549ae40a3817643b405140ad912e158c0f7409f83ea02b404f401b8036030405640b58f260a4481440a380360adc18a80c500120bb41c181e70f0a09640fa94950295023e13581e702362dd2010c0210b5a02d2010c389016a028c0b288ab0db219dc37b80cb036227dc4b894b707421704047820b02c216a43c98539290a0a4406b83670042214427340d786c23d2476d81d70041032e33b8165020206fa05ac389016a19dc08080d7026e025406280bb0195035e05a8677026e025405a86770f2619cc051811722fe225c1d082cb05820e2a066d04505b240da065c43903622b1a05aca0302ca02d40d889f6816b05948bf883d07460f5412e813503760a3c0238fe302862272051cfe301460e8408588248147028c0648fe30169032609b8357012902d61c4882510da1f1400b40a3826e025400d82b708ed028628590548137112c178409580a208ba047c89b023500be89e802e80f70a0c84e40578be2089a028c051038a031403d405180a24aec1288015070600240f3825904e6015c0a54069857207e202bc6b70f620f340504051802a472c87692410176108436481d1014e00548e59241252a43b495d8251037a07e40f3820d054609c43d984150d6a219c4ea88ff131a3e34131925b246a10ec1a84015826e005400980512396005a028c0150d9201440e7895303fa02c46f44051802a05b487686dd0d92004c1fd83ff24ce10a421093c303c6014405a85390332071c04a89a502d204342a1806907b209fc0bf81cb0f2631cc453808f0076015c136408fa00203dc71540518dba0fec0f184210852499c00a90ed0d92004c89a810501fe01442d18069011e001c24980c90146026c0c488f5233a059c78680ca811f108400983e30026002c009801502da0fec1ff926708421b740f180510b464f0c068828104261e4c0c5823f019901462108015226a0fec36e81e3020a03fc214926707fe05b487686c9002605ec0b88176802b004c0288137002a1afc0474051826e049402840698026051a028c145026e1afc16686dd0012004c0b6815b04064de4225831b0f9a0f8c17a92ff042601440e380d700d223d40ac4069802604e435f937925fe071c10187cd00d2112c36e8009019209d4086824301fe209411e813280a30c6c028815282b71afc36e815a83331afc36e80b50a72150404a810502d2163c815419787c604ba0c5cfff1c560ca4801418983fa0fec36e86bf1586317c50b81db2239032e0ef80ca81ff46942f780fe82f7156c2ac851f0c164d140bf831b0fe905de1ec8173294905b60b68063056a262462f416d8dba3f240f1806107f64f020acc24104b640120a9c153033a065c70041539c56065478741459c0a04da04dc0a30136157209ec33b04e504ee40a8a5c827307ec65941338a5e0be2097c133025e0cdc19a8e42826740e471f8343209904be71d82f72075042e44a838881f715fc7998af90ff9) (ReplayFast.packedGroup 6 0x46249528011247d019603c882f2642154405c40638a7e1c8202cc07900b1010e0348043215641f41a18e5c8087010c18283291ca5016604f9222808739c41859090807b026404a80cf01d500de7a982ff1ebd00ce31281968063010c8079021015238ca015c0a500f2022a010c0b1016a16e42d4853d01c5006635a88608003006400080fc803300ac01881b10102018ca428067010a01948cf802100321e4c05f8f57213a075c09e40198efa02fc00c8033067e3d440698fea80673d547f7803d03ae091c5d54019a06e0cfc8214001800200e401b80b2800300ac0d880810c1e060404684f10a1201640d280ad003241dc84e8f1d0b9e00cc142897f22ae466c1ad873f012e3eb4248832d000100660c0860f010206c401581a5015a00644299074803306043078081036200ac0d280ad09fe023401888531e3603347f7824701b2189c7d580811092213c85290a721461d4400c40d980661cc4473919706b6176442490a3214a429c9d2887f213e1f8485040cd810206940c0860f036200ac056885306e6517a056d037208641141168f12812f025c83b873b2151025e398872f20f50166040808d020e13c4322887f015a00fa00cd3a5003100f61b88f54806302940408079016216e44fc89fb28ee00c4046402b814a020401e80b113f200aa01ec03d012e1d4c02c80ee812f0b64052810f007a06c403b80971f5a3e740668021021a4e0c046815709fe07840328f311ef6034e0eb8247244d03360528081021e0b6404b8fad1f56034c4ef884d1f5d025e0528081021e11e40d880972086033406c80d313be213482440d988f2020408781b1019a410c01e9383050e3b54820816101b23a4204bc2d9014a043c01e8117012e00840869383011a13fc0f08eeb00ca3d5c0eb922f1fe1025e08b811505b20294040810f0362021427e80d3020a025c4ef81a502ca1e941b490a91e3a04447f8411790a6045616c8081021e00f484e81171e360694a5a809709fa443c08a4117814a020408782d9213a00f40d881131c2e034c4ef8115909e428a088c3310472434a087c03d00ce13ac046410d800e003c046404980922412085c5990b1a3612064c497019102862dc947680270284009410786f2004a082c36b0025040e08a80128203244c00940ff950a004a07eca09002503c60be801281df041c0094097812e004a063c0c7002503ae096801281bf037c00940e38e6e004a06eca5f0025035e3ff801281ab3d1400940d3954e004a067c6fb0025032e794801281930dd400940c5a0aa004a02ac0550025016602c8012818307f400940bb84be004a05ac617002502ce62f801281631fbc00940afa526004a056d1d50025029636c801281471bbc009409f8dda004a04ec66f0025026633e8012812b19ec00940818cee004a03ec675002501e635c801280eb225400940739132004a038c5a3002501be381801280d71bfc00940698df2004a02ec6f30025014635f8012809f1af400940498d76004a021c043201a0d0c718404385f60cfc71640418db6004a017c15f0025009e00986bb0ed23afc87187de803f1aa416881f6801b004c35f8425039e004c00f842504de003422088ad14f1003600f800d262a1c64021401fa1da004c017805d11a60074006822b02e60f64032806f00e6007c1a384250e160024020867b004d01061a380490365007e00984250d7e073c009800d005e01a4002807300de234c094866f296d0036009802f05a6004c017800d003a0f740b9801f00a2109438586db1206010408781791c5e492c8bd404d8f623012024cfb91205009e03f804c803f004c21286bf003e0744057802f21da00240e78051009e003400e826f0e1609ec15b817307ba01241a38179009a01fc33d850511a6033c629829d004d013670481f302810126009802f001a00741ee817321da0024028804f0e1619bc33a882500fe0124723401f8026109435f81cf002600bc006801d07ba05cc00f80510e1601ac33d88d301d648ec026406b802600bc006801d07ba05cc00f8051084a09bc87681dd0f2604ba00fc013005e007c3c9867b00ba234c034c013084a09bc35f844903a222b42e4401f80260074017800d02e60f6402884250d7e007c33d921b025d007e009801d005e00340b983d900a2013c212826f04f60adc013829f053a505c469946d008a007c10282d51159009e4128e0f02223e9472390631fce009c4b4855e80a3004c01784250d7e0144049867b116e073a028c013001a00bc212805100d24f040308067002600bc00e800d07b2004c00e8347005e109456886db120604c40b9887f036501a6009800d00a200bc35f86d900ba00e409486410c86153492185d680bb004c2128c6080a3004c01784250e161afc70f920a809f004c21287fe801b004c21286bf001a073a011c51304c10036009800d016645da006d0ed002600bc004801d07c6109438586bf03a202bc006829d004625dc082925702d628b4038804f00a20e5c540404f802619ec2fc8793009d0146009826f08820bac2e284250d7e0744057801d005e002417a83e313da18f402886f1079e035c7098e211c7a3924720818d1c7501460c280128047004c00e82f5005e0f8c22084250d7e0e8c1ce832701c628fc0118a3700a2024c43f888924fd0146009804100ea19ec47540238026))) (q (ReplayFast.packedGroup 6 0x30405380c70226004c002801504e6199400581f3025600445f98bc310261ad41f483bb0f66022402d801f8522040c04840138842030405380b704c60046002801504e6002c0f9812b1786204ca0a400b8016108c03a809b0196037406b8011061e00ca008c00503022fcc5e983bb05fa00c2005c0d5009e06048a29109002251b497881090f72128c01e4007800a002c0124005803a00fc00981d503ce07b416980090076035401b8007020600b44d690f500420012003c03f003a079c0f682d31672004c061800901aa048493787d110ea2d1c017882b08920244003801f004600a40154007882a004c36b81c303d615a400340218042009a021c9b100460dfa009c03f03aa079c00e8048800301d406e8000801f01d4009879d001d010604a80c480731ecc2c6883d13fe1f4407381f113561a4434686b522c215bc0648272800b2dec0028b3903462dd2000c17902de000201bc00503da0232019c429089a00fc065807501ae03741e580308037010421385b9013a013c03a801b00261c640d4888a8063379c8a2910928f245cc804402d867a0df2015c04105221e4c19580bd00f500a6020809505221e4c05e8283067a00cc2a39098804f00ac0184023808202ba00fc1ed011d006e03a814c802702743614011807e51aa007c075027d001e3288154800b2dec3d98b38800702740c0807f03360a4401587931cd100060008f6b000a3d7c0428002800300147af800300e200fc0008f590652022c706400180023d9401f80051ebe000c038800f052a019c2a68fbb1ee2001c02a8063012d00060028f5f000601c419f832305f63d4c7ac8e0d22320004239400380263dac0018f650022008c784801f1c1a004c7b580031eca00147af801b09fa3d4c4298f4f03620024189893323ea13c47ac875b0cbe211c1a68f7500be08d479d4023803600147af801f1c1a13c40018f6500263dac01c803f0012197c42980911e9e0d64039401f800601dc0c780131ed600147af8077001e000c0118f651f6200464268f72800700147af801b00263dac01f8095013e017428380091c1a060c0ce8f4f00063ce41aa804528da026400f4003807e00240028f5f0036141c0c18e0d00223d4c04a80131ed60954013946d000647cc13d93011cfa45140168536800700fc00480051ebe006c2838183012a009ca368e0d00263dac03e8091032a13b47ac80111ea637546e988e111ce47d48cb923323ca115c28d86d301ea03a40f980030d6614b47a18e7d0f5a200c9804027803600147af85071c1a004c7b5825500fa024401f8009033a3d3c0c184ed1eb200447a98dd51ba60cb41ac80811ee62384473884123ea465c91991e508ae146c36985c72252174c9c8401b800a16a47af4013800a3d7c0368e0d000a3d7c2d485051eca067c0028f5f09f63d4c2828f6509de007400d80130ed62dac7b992ab0b9a24dc428898100d21e347a782850e8e183c79c883f04760e3c79d401380263d6200dc0051ebe13ec7a9802909de3d6402985051eca047c0418f7311722dac8fa87a91ee9004e7ba864501260d1a002c0131ea6006c01380051eb20c641908f6503423832002c0270036004c7a9857b231a4d7c00280cf1d0d009e00d80131ea63dac17b831d050e38347ac8f65258e05447b988411ee9006e0098f530af6004403740138026006c23c857b066e00dc0558e0c8027004c706801b008613cc7ac80471ee2019423c857b0096159c75580271e861fc45c08f6e804f0b5c013404b808e3dc402980650a4e006c23c857b004e037c0258f3908ae24cc8fa834b01c21d9c07c8eab1e760b3c7a1404b84ee006a023c0650a4e006c2b2875f22fa03e4076893f1e8639f48ab82a708ae3ce2021c0c500c9004e0328013003701942bd804308f2006c73e855b020203b407980db0d4a14847068f431d5603fc91b84f500c2034479c8f59059e061c79d401b9ed61fb43f987e71ede3d0c7b882a5003651440728eaa8023140427c8f5f01ee3832007ce0d001e0bec1a18f651ea6011c008818300b1003e02884ed001e0294035400f81423dd43bb8e0d09ca3d4c2768f6500e217fc8b58f3b001e012c124884d02323dcc784880500ae026401e404789da011c1a18f52814313bc7b584ed108e3d9204cc63d22d23dc404bc7e11edd024e30c86111ec902360938b1e806700cc011803f0125022e0388092810b01c43c94033807e00ca040c733042101ce09494b480db14242d4403f803a00fa034c711285d00ae04e802a80631e4c018406580ca00740854065889a00fc1644049865e2dca021cf5f066a3daa01bc0371eb100c604e8149004616e403c80a50d5214842a0804300da256c05d809d029201c4011917f016a43b406083fb07fe21fc175831711ea00c2021c09d04860282019c0330d0d00f602086a8806700f404c809501260214021809d012a00cc03980f0806702541488085007a026404992bb07c61894019806920cd010e021817e807b025401e80690bf2026404987930092002419c806505223982032c79305220202024c03d0146179c2fc80490916019201ec03d013e151c04a85a8810b02543c94081832a3c82023c05d013e170c02385f90a9214f40d786a90e220214084808109190216023810922390166004809901022b02008c05d013e14f402c86a90c46) (q (ReplayFast.packedGroup 3 0x1ecc01c8b0f085a0edc227865d125a010c1394003800200fc06a80088003007400a8001000e002c03a804100050006003800b00f200042dc803d0036003a000c1f3000e10a40c08000800700140f9800700164aec5f183c70522000c214818101ba1e4c1ee816f02f23d22003c00b000e008c002800703e6303c005819b05224aec8768be323922f0a003c007000a002c0f98087180e00146078c050d6e01344618bd3001a4b3c0538a1b01f5002e0f9800500220054139800b181e30140268813003227544d8836f175900460028011002a09cc332800b03e604ac8768be31786194c3d983c7003e005a008d0ed0842) (ReplayFast.packedGroup 1 0xa8001003a0014001803f1621000e000803f001243b40008005007e002401a8b1700062c7c207830f1612)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36815 : (runProg 6 (evenMask 217) (s36815,get4 s36815 0) p36815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h60 h64 h78 h80 h84 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s36815 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u49 Z2895 49),Z7635,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4100,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1489 93),Z5256,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2182,Z6752,Z2182,Z2182⟩⟩,⟨⟨(R u8 Z160 8),(R u127 Z3243 127),Z7742,(R u8 Z160 8)⟩,⟨Z1107,Z4435,Z1107,Z1107⟩,⟨Z1735,(R (R Z5392 u84 84) u103 103),Z1735,Z1735⟩,⟨Z2286,Z6948,Z2286,Z2286⟩⟩,⟨⟨(R u1 Z408 1),Z3533,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u56 Z1214 56),Z4687,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1859,Z5557,Z1859,Z1859⟩,⟨(R Z2485 u80 80),Z7164,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z565,Z3729,Z565,Z565⟩,⟨Z1388,Z5015,Z1388,Z1388⟩,⟨(R u8 Z2034 8),Z5712,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7496,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩⟩,⟨⟨⟨Z35,(R Z2993 u124 124),Z7667,Z35⟩,⟨Z936,Z4216,Z936,Z936⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5279,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2213,Z6807,Z2213,Z2213⟩⟩,⟨⟨(R u65 Z232 65),Z3319,Z7778,(R u65 Z232 65)⟩,⟨Z1135,Z4514,Z1135,Z1135⟩,⟨Z1787,Z5438,Z1787,Z1787⟩,⟨(R u109 Z2315 109),Z7024,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z485 u14 14),Z3589,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u93 Z1281 93),(R Z4938 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z1906 109),(R Z5600 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2516 113),Z7266,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u16 Z584 16),Z3767,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1409,Z5045,Z1409,Z1409⟩,⟨(R u56 (R u8 Z2050 8) 56),Z5745,(R u56 (R u8 Z2050 8) 56),(R u56 (R u8 Z2050 8) 56)⟩,⟨(R u113 Z2719 113),Z7516,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u60 Z3054 60),Z7697,(R u65 Z67 65)⟩,⟨Z995,(R Z4262 u84 84),Z995,Z995⟩,⟨(R u93 Z1590 93),(R Z5321 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2237,Z6832,Z2237,Z2237⟩⟩,⟨⟨(R u8 Z308 8),Z3359,Z7808,(R u8 Z308 8)⟩,⟨Z1171,(R Z4559 u103 103),Z1171,Z1171⟩,⟨Z1823,Z5471,Z1823,Z1823⟩,⟨(R u109 Z2360 109),Z7093,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z519,Z3647,Z519,Z519⟩,⟨Z1333,Z4960,Z1333,Z1333⟩,⟨Z1954,Z5633,Z1954,Z1954⟩,⟨(R u113 Z2549 113),Z7341,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z617 u80 80),Z3861,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1426 60),Z5210,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2122 109),(R Z5821 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2777,Z7546,Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3179 u64 64),Z7719,(R u65 Z115 65)⟩,⟨Z1015,(R Z4339 u103 103),Z1015,Z1015⟩,⟨(R Z1655 u80 80),(R Z5357 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u60 Z2254 60),Z6857,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨(R u8 Z360 8),Z3488,(R Z7848 u64 64),(R u8 Z360 8)⟩,⟨Z1195,Z4604,Z1195,Z1195⟩,⟨Z1839,Z5516,Z1839,Z1839⟩,⟨(R u109 Z2421 109),Z7130,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z546,Z3683,Z546,Z546⟩,⟨Z1353,Z4984,Z1353,Z1353⟩,⟨Z1978,Z5674,Z1978,Z1978⟩,⟨(R u49 Z2588 49),Z7377,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4056,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5233,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2160,Z6601,Z2160,Z2160⟩,⟨(R u56 Z2841 56),Z7580,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u113 Z2928 113),(R Z7642 u64 64),(R u65 Z21 65)⟩,⟨Z894,(R Z4190 u84 84),Z894,Z894⟩,⟨Z1500,Z5261,Z1500,Z1500⟩,⟨Z2186,Z6768,Z2186,Z2186⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R u127 Z3254 127),Z7749,(R (R Z188 u72 72) u84 84)⟩,⟨Z1117,Z4447,Z1117,Z1117⟩,⟨Z1753,(R Z5406 u84 84),Z1753,Z1753⟩,⟨(R Z2293 u124 124),Z6976,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3543,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u8 Z1218 8),Z4922,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1863,Z5567,Z1863,Z1863⟩,⟨(R u49 Z2497 49),(R Z7187 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z569,Z3738,Z569,Z569⟩,⟨Z1392,Z5022,Z1392,Z1392⟩,⟨(R u56 Z2038 56),Z5719,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u60 Z2648 60),Z7502,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2998 u124 124),Z7675,(R u1 Z39 1)⟩,⟨Z962,(R Z4223 u103 103),Z962,Z962⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5286 u103 103),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2220,Z6815,Z2220,Z2220⟩⟩,⟨⟨(R u8 Z251 8),Z3326,Z7784,(R u8 Z251 8)⟩,⟨Z1140,Z4519,Z1140,Z1140⟩,⟨Z1799,Z5445,Z1799,Z1799⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7054,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨(R u78 Z491 78),Z3615,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1293 93),(R Z4942 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1930,Z5606,Z1930,Z1930⟩,⟨(R u113 Z2521 113),Z7276,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z595,Z3823,Z595,Z595⟩,⟨Z1413,(R Z5195 u84 84),Z1413,Z1413⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5769,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2737 56),Z7531,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u60 Z3061 60),Z7702,(R u65 Z71 65)⟩,⟨Z999,(R Z4294 u84 84),Z999,Z999⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5332 u84 84) u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2241,Z6837,Z2241,Z2241⟩⟩,⟨⟨Z340,Z3395,(R Z7816 u64 64),Z340⟩,⟨Z1177,Z4571,Z1177,Z1177⟩,⟨Z1827,Z5479,Z1827,Z1827⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7110,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z532,Z3653,Z532,Z532⟩,⟨Z1341,Z4969,Z1341,Z1341⟩,⟨Z1963,Z5645,Z1963,Z1963⟩,⟨(R u113 Z2553 113),Z7347,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z715 78),Z3866,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u60 Z1431 60),Z5215,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2145,Z5838,Z2145,Z2145⟩,⟨(R Z2782 u120 120),Z7553,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3183,Z7723,(R u65 Z125 65)⟩,⟨(R u29 Z1051 29),Z4364,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5365 u84 84) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u60 Z2261 60),Z6863,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3496,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1199,(R Z4625 u103 103),Z1199,Z1199⟩,⟨Z1847,Z5527,Z1847,Z1847⟩,⟨(R u16 Z2453 16),Z7138,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z551,Z3708,Z551,Z551⟩,⟨Z1357,Z4991,Z1357,Z1357⟩,⟨Z1989,(R Z5681 u103 103),Z1989,Z1989⟩,⟨(R u113 Z2602 113),Z7385,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z783 16),Z4071,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1470 29),(R Z5239 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2165,Z6683,Z2165,Z2165⟩,⟨(R u56 Z2847 56),Z7586,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2946,Z7647,(R u65 Z25 65)⟩,⟨Z907,Z4203,Z907,Z907⟩,⟨(R u29 Z1505 29),Z5268,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2197,Z6794,Z2197,Z2197⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R u127 (R Z3261 u125 125) 127),(R Z7758 u64 64),(R (R Z192 u72 72) u84 84)⟩,⟨Z1122,Z4463,Z1122,Z1122⟩,⟨Z1761,(R Z5423 u103 103),Z1761,Z1761⟩,⟨(R u45 Z2299 45),Z6983,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z455 u77 77),Z3568,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1229,Z4926,Z1229,Z1229⟩,⟨Z1867,Z5579,Z1867,Z1867⟩,⟨(R u113 Z2508 113),Z7233,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z573,Z3758,Z573,Z573⟩,⟨Z1396,(R Z5029 u103 103),Z1396,Z1396⟩,⟨(R u56 Z2042 56),(R Z5726 u103 103),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7506,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u60 Z3007 60),(R Z7681 u64 64),(R u1 Z43 1)⟩,⟨(R Z985 u84 84),Z4232,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1556 29),Z5293,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2224,Z6822,Z2224,Z2224⟩⟩,⟨⟨(R u78 Z282 78),Z3333,(R Z7795 u64 64),(R u78 Z282 78)⟩,⟨Z1145,Z4531,Z1145,Z1145⟩,⟨(R Z1814 u103 103),Z5454,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u45 Z2332 45),Z7084,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u78 Z498 78),Z3620,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1321,(R Z4946 u84 84),Z1321,Z1321⟩,⟨Z1945,Z5618,Z1945,Z1945⟩,⟨(R u49 Z2525 49),Z7311,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z605,Z3829,Z605,Z605⟩,⟨(R u60 Z1417 60),(R Z5199 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2083,(R Z5791 u103 103),Z2083,Z2083⟩,⟨(R u56 Z2748 56),Z7537,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u60 Z3068 60),Z7708,(R u1 Z91 1)⟩,⟨Z1003,Z4319,Z1003,Z1003⟩,⟨Z1637,(R Z5341 u84 84),Z1637,Z1637⟩,⟨(R u60 Z2245 60),Z6842,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3418,Z7825,(R (R Z349 u72 72) u103 103)⟩,⟨Z1181,Z4584,Z1181,Z1181⟩,⟨Z1831,Z5489,Z1831,Z1831⟩,⟨(R u45 Z2386 45),Z7115,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z537,Z3671,Z537,Z537⟩,⟨Z1345,Z4973,Z1345,Z1345⟩,⟨Z1968,Z5656,Z1968,Z1968⟩,⟨(R u113 Z2557 113),Z7353,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z3875,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1440,Z5222,Z1440,Z1440⟩,⟨Z2152,Z6139,Z2152,Z2152⟩,⟨Z2787,Z7559,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3198,(R Z7731 u64 64),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),Z4403,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5371 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2270,(R Z6873 u64 64),Z2270,Z2270⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3505,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u8 Z1204 8),Z4651,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1851,Z5535,Z1851,Z1851⟩,⟨Z2469,Z7148,Z2469,Z2469⟩⟩,⟨⟨Z557,Z3716,Z557,Z557⟩,⟨Z1368,Z5003,Z1368,Z1368⟩,⟨Z1999,Z5691,Z1999,Z1999⟩,⟨(R u113 Z2612 113),(R Z7394 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z787 16),Z4080,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1474 29),Z5245,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2172,Z6726,Z2172,Z2172⟩,⟨(R u56 Z2856 56),Z7599,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z2965,Z7660,(R u65 Z29 65)⟩,⟨(R Z931 u84 84),Z4211,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1528 93),Z5272,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2209,Z6800,Z2209,Z2209⟩⟩,⟨⟨Z218,(R u127 Z3300 127),Z7770,Z218⟩,⟨Z1131,Z4474,Z1131,Z1131⟩,⟨Z1770,Z5433,Z1770,Z1770⟩,⟨(R u45 Z2306 45),Z7011,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z480 u14 14),Z3575,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z4930,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1871,Z5593,Z1871,Z1871⟩,⟨(R u113 Z2512 113),Z7245,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u16 Z578 16),Z3762,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1404,Z5036,Z1404,Z1404⟩,⟨(R u56 (R u8 Z2046 8) 56),Z5733,(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,⟨(R u49 Z2682 49),Z7510,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3042 127),Z7689,(R u65 Z63 65)⟩,⟨Z991,Z4246,Z991,Z991⟩,⟨(R u93 Z1580 93),Z5305,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2231,(R Z6828 u64 64),Z2231,Z2231⟩⟩,⟨⟨(R Z296 u72 72),Z3351,Z7800,(R Z296 u72 72)⟩,⟨Z1155,Z4546,Z1155,Z1155⟩,⟨Z1819,Z5458,Z1819,Z1819⟩,⟨(R u109 Z2356 109),Z7088,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u78 Z504 78),Z3639,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1328,Z4955,Z1328,Z1328⟩,⟨Z1949,(R Z5625 u103 103),Z1949,Z1949⟩,⟨(R u49 Z2529 49),(R Z7319 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z612 u80 80),Z3833,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1422 60),(R Z5203 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2110 109),Z5802,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2754,Z7542,Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R u60 Z3078 60) u64 64),Z7713,(R u1 Z101 1)⟩,⟨Z1007,Z4331,Z1007,Z1007⟩,⟨Z1645,(R Z5350 u84 84),Z1645,Z1645⟩,⟨Z2249,Z6850,Z2249,Z2249⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3460,Z7840,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1186,Z4596,Z1186,Z1186⟩,⟨Z1835,Z5501,Z1835,Z1835⟩,⟨(R u109 Z2409 109),Z7121,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z542,Z3677,Z542,Z542⟩,⟨Z1349,Z4980,Z1349,Z1349⟩,⟨Z1972,(R Z5664 u103 103),Z1972,Z1972⟩,⟨(R u49 Z2576 49),(R Z7369 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z750,Z3879,Z750,Z750⟩,⟨(R Z1460 u84 84),(R Z5227 u103 103),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2156,Z6371,Z2156,Z2156⟩,⟨(R Z2813 u63 63),Z7572,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),(R Z3207 u125 125),Z7736,(R u8 Z147 8)⟩,⟨Z1091,Z4426,Z1091,Z1091⟩,⟨Z1712,(R Z5384 u84 84),Z1712,Z1712⟩,⟨Z2277,Z6887,Z2277,Z2277⟩⟩,⟨⟨(R u8 Z372 8),Z3527,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u8 Z1209 8),Z4666,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1855,Z5545,Z1855,Z1855⟩,⟨Z2478,Z7153,Z2478,Z2478⟩⟩,⟨⟨Z561,Z3722,Z561,Z561⟩,⟨Z1382,Z5007,Z1382,Z1382⟩,⟨Z2003,Z5708,Z2003,Z2003⟩,⟨(R u113 Z2616 113),Z7490,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4087,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1483 29),(R Z5250 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2177,Z6741,Z2177,Z2177⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7622 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z2916,Z7637,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4103,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1490 93),Z5258,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2183,Z6753,Z2183,Z2183⟩⟩,⟨⟨Z165,(R u127 Z3244 127),Z7743,Z165⟩,⟨Z1108,(R Z4439 u103 103),Z1108,Z1108⟩,⟨Z1736,(R Z5398 u84 84),Z1736,Z1736⟩,⟨(R Z2289 u124 124),Z6951,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z3534,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u8 Z1215 8),Z4703,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1860,(R Z5561 u103 103),Z1860,Z1860⟩,⟨(R Z2486 u80 80),Z7165,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u16 Z566 16),Z3733,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1389,Z5016,Z1389,Z1389⟩,⟨Z2035,Z5715,Z2035,Z2035⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7498,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z2994 u124 124),Z7668,(R u1 Z36 1)⟩,⟨Z941,Z4218,Z941,Z941⟩,⟨(R u93 Z1533 93),Z5280,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2217,Z6810,Z2217,Z2217⟩⟩,⟨⟨(R u65 Z233 65),Z3320,Z7779,(R u65 Z233 65)⟩,⟨Z1136,Z4515,Z1136,Z1136⟩,⟨Z1788,Z5441,Z1788,Z1788⟩,⟨(R u109 Z2318 109),Z7028,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u78 Z486 78),Z3596,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u93 Z1286 93),(R Z4939 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z1917 109),Z5601,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2517 113),Z7267,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z585,Z3773,Z585,Z585⟩,⟨Z1410,Z5049,Z1410,Z1410⟩,⟨Z2067,Z5756,Z2067,Z2067⟩,⟨(R u113 Z2720 113),Z7517,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u60 Z3055 60),Z7698,(R u65 Z68 65)⟩,⟨Z996,(R Z4266 u84 84),Z996,Z996⟩,⟨(R u93 Z1591 93),(R Z5322 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2238,Z6833,Z2238,Z2238⟩⟩,⟨⟨(R u8 Z309 8),Z3361,Z7809,(R u8 Z309 8)⟩,⟨Z1172,(R Z4560 u103 103),Z1172,Z1172⟩,⟨Z1824,Z5474,Z1824,Z1824⟩,⟨(R u109 Z2361 109),(R Z7094 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z522,Z3649,Z522,Z522⟩,⟨Z1335,Z4961,Z1335,Z1335⟩,⟨Z1957,Z5636,Z1957,Z1957⟩,⟨(R u113 Z2550 113),(R Z7342 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3862,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1427,Z5211,Z1427,Z1427⟩,⟨Z2133,(R Z5823 u103 103),Z2133,Z2133⟩,⟨Z2778,Z7550,Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3180 u64 64),Z7720,(R u65 Z116 65)⟩,⟨Z1042,Z4351,Z1042,Z1042⟩,⟨(R Z1656 u80 80),(R Z5358 u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u60 Z2256 60),Z6858,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3489,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1196,Z4615,Z1196,Z1196⟩,⟨Z1840,Z5519,Z1840,Z1840⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7131,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z547,Z3684,Z547,Z547⟩,⟨Z1354,Z4985,Z1354,Z1354⟩,⟨Z1982,Z5675,Z1982,Z1982⟩,⟨(R u49 Z2589 49),Z7380,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4058 u84 84),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5236,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2161,Z6677,Z2161,Z2161⟩,⟨(R u56 Z2843 56),Z7582,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u113 Z2933 113),Z7643,(R u65 Z22 65)⟩,⟨Z900,Z4195,Z900,Z900⟩,⟨(R u29 Z1501 29),Z5262,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2187,Z6772,Z2187,Z2187⟩⟩,⟨⟨(R Z189 u72 72),(R u127 (R Z3258 u125 125) 127),Z7751,(R Z189 u72 72)⟩,⟨Z1118,Z4451,Z1118,Z1118⟩,⟨Z1756,(R Z5410 u84 84),Z1756,Z1756⟩,⟨(R Z2294 u124 124),Z6977,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3563,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u56 Z1219 56),Z4923,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1864,Z5570,Z1864,Z1864⟩,⟨(R u49 Z2505 49),Z7203,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 Z570 16),Z3739,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1393,Z5023,Z1393,Z1393⟩,⟨(R u8 Z2039 8),Z5720,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7503,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2999,(R Z7677 u64 64),(R u1 Z40 1)⟩,⟨Z979,Z4227,Z979,Z979⟩,⟨Z1553,(R Z5287 u103 103),Z1553,Z1553⟩,⟨Z2221,Z6818,Z2221,Z2221⟩⟩,⟨⟨Z257,Z3327,(R Z7786 u64 64),Z257⟩,⟨Z1142,(R Z4522 u103 103),Z1142,Z1142⟩,⟨Z1800,Z5447,Z1800,Z1800⟩,⟨Z2329,(R Z7067 u64 64),Z2329,Z2329⟩⟩,⟨⟨(R u78 Z492 78),Z3616,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1304,(R Z4943 u84 84),Z1304,Z1304⟩,⟨Z1936,(R Z5609 u103 103),Z1936,Z1936⟩,⟨Z2522,Z7285,Z2522,Z2522⟩⟩,⟨⟨Z599,Z3826,Z599,Z599⟩,⟨Z1414,(R Z5196 u84 84),Z1414,Z1414⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5774,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2744,Z7532,Z2744,Z2744⟩⟩⟩,⟨⟨⟨Z88,(R u60 Z3062 60),Z7703,Z88⟩,⟨Z1000,(R Z4295 u84 84),Z1000,Z1000⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5335 u84 84),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2242,Z6839,Z2242,Z2242⟩⟩,⟨⟨Z343,Z3412,Z7820,Z343⟩,⟨Z1178,Z4572,Z1178,Z1178⟩,⟨Z1828,(R Z5482 u103 103),Z1828,Z1828⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7111,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨Z533,Z3654,Z533,Z533⟩,⟨Z1342,Z4970,Z1342,Z1342⟩,⟨Z1964,Z5653,Z1964,Z1964⟩,⟨(R u113 Z2554 113),Z7350,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z3868,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u60 Z1432 60),Z5216,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2146,Z5841,Z2146,Z2146⟩,⟨(R Z2783 u120 120),Z7554,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3195,Z7724,(R u65 Z126 65)⟩,⟨(R u29 Z1056 29),Z4378,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5366 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u60 Z2262 60),Z6866,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R u8 Z365 8),Z3498,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1200,(R Z4627 u103 103),Z1200,Z1200⟩,⟨Z1848,Z5530,Z1848,Z1848⟩,⟨(R Z2456 u64 64),Z7139,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z554,Z3710,Z554,Z554⟩,⟨Z1358,Z4992,Z1358,Z1358⟩,⟨Z1994,(R Z5682 u103 103),Z1994,Z1994⟩,⟨(R u113 Z2603 113),(R Z7387 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z784 16),Z4075,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1471 29),Z5240,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2166,Z6719,Z2166,Z2166⟩,⟨(R u56 Z2850 56),Z7588,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u60 Z2958 60),Z7653,(R u65 Z26 65)⟩,⟨Z908,Z4204,Z908,Z908⟩,⟨(R u29 Z1507 29),(R Z5269 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2198,Z6795,Z2198,Z2198⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R u127 (R Z3263 u125 125) 127),Z7761,(R (R Z193 u72 72) u84 84)⟩,⟨Z1124,Z4469,Z1124,Z1124⟩,⟨Z1762,Z5425,Z1762,Z1762⟩,⟨(R u45 Z2301 45),Z6984,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z459,Z3570,Z459,Z459⟩,⟨(R (R Z1248 u72 72) u84 84),Z4927,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1868,Z5587,Z1868,Z1868⟩,⟨(R u113 Z2509 113),Z7239,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z574,Z3759,Z574,Z574⟩,⟨Z1400,(R Z5030 u103 103),Z1400,Z1400⟩,⟨(R u8 Z2043 8),(R Z5727 u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z7507,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u60 Z3009 60),Z7685,(R u1 Z44 1)⟩,⟨(R Z986 u84 84),Z4234,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1564 29),Z5296,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2225,Z6823,Z2225,Z2225⟩⟩,⟨⟨(R u78 Z290 78),Z3335,(R Z7796 u64 64),(R u78 Z290 78)⟩,⟨Z1146,Z4534,Z1146,Z1146⟩,⟨Z1815,Z5455,Z1815,Z1815⟩,⟨(R u45 Z2334 45),Z7085,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z499,Z3632,Z499,Z499⟩,⟨Z1322,(R Z4947 u84 84),Z1322,Z1322⟩,⟨Z1946,Z5619,Z1946,Z1946⟩,⟨(R u49 Z2526 49),Z7312,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z606,Z3830,Z606,Z606⟩,⟨Z1418,(R (R Z5200 u84 84) u103 103),Z1418,Z1418⟩,⟨(R u45 Z2084 45),Z5796,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2749 56),Z7539,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u60 Z3072 60),Z7709,(R u1 Z92 1)⟩,⟨Z1004,Z4326,Z1004,Z1004⟩,⟨Z1639,(R Z5342 u84 84),Z1639,Z1639⟩,⟨Z2246,(R Z6847 u64 64),Z2246,Z2246⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3422,(R Z7826 u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨Z1182,(R Z4591 u103 103),Z1182,Z1182⟩,⟨Z1832,Z5492,Z1832,Z1832⟩,⟨(R u45 Z2393 45),(R Z7117 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z538,Z3672,Z538,Z538⟩,⟨Z1346,Z4974,Z1346,Z1346⟩,⟨Z1969,Z5657,Z1969,Z1969⟩,⟨(R u113 Z2558 113),(R Z7361 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z3876,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1442,Z5224,Z1442,Z1442⟩,⟨Z2153,(R Z6289 u64 64),Z2153,Z2153⟩,⟨(R u56 Z2791 56),(R Z7560 u64 64),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3202,Z7733,(R u65 Z130 65)⟩,⟨(R u93 Z1082 93),Z4404,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5374 u84 84) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2272,Z6875,Z2272,Z2272⟩⟩,⟨⟨(R u8 Z369 8),Z3506,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u56 Z1205 56),Z4655,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1852,Z5536,Z1852,Z1852⟩,⟨Z2472,Z7149,Z2472,Z2472⟩⟩,⟨⟨Z558,Z3718,Z558,Z558⟩,⟨Z1369,(R Z5004 u103 103),Z1369,Z1369⟩,⟨Z2000,Z5693,Z2000,Z2000⟩,⟨(R u113 Z2613 113),(R Z7396 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4082,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1475 29),Z5247,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2174,Z6728,Z2174,Z2174⟩,⟨(R u56 Z2859 56),Z7606,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z2978,Z7662,(R u65 Z30 65)⟩,⟨(R Z932 u84 84),Z4212,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5275,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨Z2210,Z6801,Z2210,Z2210⟩⟩,⟨⟨(R u65 Z221 65),Z3306,Z7771,(R u65 Z221 65)⟩,⟨Z1132,(R Z4483 u103 103),Z1132,Z1132⟩,⟨Z1782,Z5434,Z1782,Z1782⟩,⟨(R u45 Z2312 45),Z7013,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z481 u14 14),Z3578,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z4931,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u45 Z1873 45),Z5596,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2513 113),Z7258,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z580,Z3763,Z580,Z580⟩,⟨Z1406,Z5037,Z1406,Z1406⟩,⟨(R u56 Z2047 56),Z5736,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2708 113),(R Z7511 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3043 127),Z7691,(R u65 Z64 65)⟩,⟨Z992,Z4247,Z992,Z992⟩,⟨(R u93 Z1581 93),(R Z5313 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2232,Z6829,Z2232,Z2232⟩⟩,⟨⟨Z300,Z3352,(R Z7802 u64 64),Z300⟩,⟨Z1167,Z4547,Z1167,Z1167⟩,⟨Z1820,Z5459,Z1820,Z1820⟩,⟨(R u109 Z2357 109),Z7089,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z509,Z3641,Z509,Z509⟩,⟨Z1329,Z4956,Z1329,Z1329⟩,⟨Z1950,(R Z5626 u103 103),Z1950,Z1950⟩,⟨(R u49 Z2530 49),(R Z7331 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z613 u80 80),Z3858,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1423 60),(R Z5206 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2115 109),Z5805,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2759,Z7543,Z2759,Z2759⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u45 (R u29 Z3115 29) 45),Z7715,(R u1 Z102 1)⟩,⟨Z1008,Z4332,Z1008,Z1008⟩,⟨Z1647,(R Z5352 u84 84),Z1647,Z1647⟩,⟨(R u60 Z2250 60),Z6853,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R u8 Z357 8),Z3463,Z7844,(R u8 Z357 8)⟩,⟨Z1187,Z4599,Z1187,Z1187⟩,⟨Z1836,Z5509,Z1836,Z1836⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7122,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z543,Z3679,Z543,Z543⟩,⟨Z1350,Z4981,Z1350,Z1350⟩,⟨Z1973,Z5667,Z1973,Z1973⟩,⟨(R u49 Z2578 49),Z7371,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z767,Z3881,Z767,Z767⟩,⟨(R (R Z1461 u84 84) u124 124),Z5228,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2157,Z6473,Z2157,Z2157⟩,⟨(R u127 Z2828 127),Z7573,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u8 Z153 8),(R Z3208 u125 125),Z7738,(R u8 Z153 8)⟩,⟨Z1095,Z4427,Z1095,Z1095⟩,⟨Z1723,(R Z5385 u84 84),Z1723,Z1723⟩,⟨Z2279,Z6896,Z2279,Z2279⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3528,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u56 Z1210 56),Z4667,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1856,(R Z5551 u103 103),Z1856,Z1856⟩,⟨Z2482,(R Z7157 u64 64),Z2482,Z2482⟩⟩,⟨⟨Z562,Z3724,Z562,Z562⟩,⟨Z1383,Z5010,Z1383,Z1383⟩,⟨Z2030,(R Z5709 u103 103),Z2030,Z2030⟩,⟨(R u113 Z2617 113),Z7492,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4091 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1484 93),Z5251,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2178,Z6743,Z2178,Z2178⟩,⟨(R (R u56 Z2865 56) u64 64),Z7625,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2921 113),Z7638,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4104,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1493 93),Z5259,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2184,Z6757,Z2184,Z2184⟩⟩,⟨⟨Z176,(R u127 Z3245 127),Z7745,Z176⟩,⟨Z1111,Z4442,Z1111,Z1111⟩,⟨Z1737,(R Z5401 u84 84),Z1737,Z1737⟩,⟨(R Z2291 u124 124),Z6971,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3536,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 Z1216 56),Z4704,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1861,(R Z5564 u103 103),Z1861,Z1861⟩,⟨(R Z2487 u80 80),(R Z7171 u64 64),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z567,Z3735,Z567,Z567⟩,⟨Z1390,Z5019,Z1390,Z1390⟩,⟨(R u56 Z2036 56),(R Z5717 u103 103),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7500 u64 64),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2995 u124 124),Z7670,(R u1 Z37 1)⟩,⟨Z959,Z4219,Z959,Z959⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5283,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2218,Z6812,Z2218,Z2218⟩⟩,⟨⟨(R Z244 u77 77),Z3323,Z7780,(R Z244 u77 77)⟩,⟨Z1137,Z4516,Z1137,Z1137⟩,⟨Z1789,Z5443,Z1789,Z1789⟩,⟨(R u109 Z2319 109),Z7029,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z488,Z3613,Z488,Z488⟩,⟨(R u93 Z1287 93),(R Z4940 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1920 u103 103),Z5602,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2518 113),(R Z7271 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z593,Z3817,Z593,Z593⟩,⟨Z1411,(R Z5193 u84 84),Z1411,Z1411⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5762 u103 103),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2731 u125 125),Z7519,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u60 Z3056 60),Z7699,(R u65 Z69 65)⟩,⟨Z997,(R Z4270 u84 84),Z997,Z997⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5325 u84 84),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2239,Z6834,Z2239,Z2239⟩⟩,⟨⟨(R u8 Z310 8),Z3363,Z7810,(R u8 Z310 8)⟩,⟨Z1173,Z4563,Z1173,Z1173⟩,⟨Z1825,Z5475,Z1825,Z1825⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7107,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z528,Z3651,Z528,Z528⟩,⟨Z1336,Z4964,Z1336,Z1336⟩,⟨Z1960,Z5638,Z1960,Z1960⟩,⟨(R u113 Z2551 113),Z7344,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3863,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u60 Z1428 60),Z5212,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2136,(R Z5826 u103 103),Z2136,Z2136⟩,⟨Z2780,(R Z7551 u64 64),Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3181 u64 64),Z7721,(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),Z4352,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1657 u80 80),(R Z5363 u84 84),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u60 Z2258 60),Z6860,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3493,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1197,Z4616,Z1197,Z1197⟩,⟨Z1845,Z5522,Z1845,Z1845⟩,⟨Z2435,Z7132,Z2435,Z2435⟩⟩,⟨⟨Z548,Z3688,Z548,Z548⟩,⟨Z1355,Z4986,Z1355,Z1355⟩,⟨Z1983,Z5678,Z1983,Z1983⟩,⟨(R u49 Z2590 49),(R Z7382 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4060 u84 84),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1468 29),Z5237,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2162,Z6679,Z2162,Z2162⟩,⟨(R u56 Z2844 56),Z7583,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u113 Z2934 113),Z7645,(R u65 Z23 65)⟩,⟨Z901,Z4196,Z901,Z901⟩,⟨(R u29 Z1502 29),Z5263,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2188,(R Z6778 u64 64),Z2188,Z2188⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R u127 (R Z3259 u125 125) 127),Z7752,(R (R Z190 u72 72) u84 84)⟩,⟨Z1119,Z4452,Z1119,Z1119⟩,⟨Z1759,Z5418,Z1759,Z1759⟩,⟨(R u45 Z2297 45),Z6979,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3564,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z4924,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z1865,Z5572,Z1865,Z1865⟩,⟨(R u113 Z2506 113),Z7207,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u16 Z571 16),Z3741,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1394,Z5024,Z1394,Z1394⟩,⟨(R u56 (R u8 Z2040 8) 56),Z5723,(R u56 (R u8 Z2040 8) 56),(R u56 (R u8 Z2040 8) 56)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7504,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u60 Z3002 60),Z7679,(R u1 Z41 1)⟩,⟨(R Z983 u84 84),Z4228,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1554 29),(R Z5290 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2222,Z6819,Z2222,Z2222⟩⟩,⟨⟨(R u8 Z263 8),Z3328,Z7788,(R u8 Z263 8)⟩,⟨Z1143,(R Z4523 u103 103),Z1143,Z1143⟩,⟨(R Z1812 u103 103),Z5448,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u45 Z2330 45),Z7082,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u78 Z496 78),Z3617,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1307,(R (R Z4944 u84 84) u103 103),Z1307,Z1307⟩,⟨Z1937,Z5612,Z1937,Z1937⟩,⟨(R u49 Z2523 49),(R Z7291 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z600,Z3827,Z600,Z600⟩,⟨Z1415,(R Z5197 u84 84),Z1415,Z1415⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5781,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2746 56),Z7533,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u60 Z3066 60),Z7706,(R u1 Z89 1)⟩,⟨Z1001,(R Z4296 u84 84),Z1001,Z1001⟩,⟨Z1606,(R Z5338 u84 84),Z1606,Z1606⟩,⟨Z2243,Z6840,Z2243,Z2243⟩⟩,⟨⟨(R Z347 u72 72),Z3413,Z7821,(R Z347 u72 72)⟩,⟨Z1179,Z4582,Z1179,Z1179⟩,⟨Z1829,(R Z5483 u103 103),Z1829,Z1829⟩,⟨(R u45 Z2383 45),Z7112,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z534,Z3656,Z534,Z534⟩,⟨Z1343,(R Z4971 u103 103),Z1343,Z1343⟩,⟨Z1965,Z5654,Z1965,Z1965⟩,⟨(R u113 Z2555 113),Z7351,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z3873,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u60 Z1433 60),Z5217,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2150,Z5845,Z2150,Z2150⟩,⟨(R Z2784 u120 120),(R Z7556 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3196,Z7725,(R u65 Z127 65)⟩,⟨(R u29 Z1057 29),Z4379,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5367 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2264,Z6869,Z2264,Z2264⟩⟩,⟨⟨(R u8 Z366 8),Z3500,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1201,(R Z4631 u103 103),Z1201,Z1201⟩,⟨Z1849,Z5532,Z1849,Z1849⟩,⟨Z2466,Z7146,Z2466,Z2466⟩⟩,⟨⟨Z555,Z3712,Z555,Z555⟩,⟨Z1359,Z4997,Z1359,Z1359⟩,⟨Z1996,(R Z5685 u103 103),Z1996,Z1996⟩,⟨(R u113 Z2604 113),Z7390,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4078,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1472 29),Z5241,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2170,Z6720,Z2170,Z2170⟩,⟨(R u56 Z2852 56),Z7597,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u60 Z2959 60),Z7654,(R u65 Z27 65)⟩,⟨Z926,Z4209,Z926,Z926⟩,⟨(R u29 Z1509 29),Z5270,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2199,Z6797,Z2199,Z2199⟩⟩,⟨⟨Z194,(R u127 Z3293 127),(R Z7762 u64 64),Z194⟩,⟨Z1125,Z4470,Z1125,Z1125⟩,⟨Z1763,Z5426,Z1763,Z1763⟩,⟨(R u45 Z2302 45),Z6987,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z469,Z3572,Z469,Z469⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z4928,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1869,Z5589,Z1869,Z1869⟩,⟨(R u113 Z2510 113),Z7241,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3760,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1401,(R Z5031 u103 103),Z1401,Z1401⟩,⟨(R u56 Z2044 56),(R Z5730 u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7508,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3037 127),(R Z7686 u64 64),(R u1 Z45 1)⟩,⟨Z988,Z4235,Z988,Z988⟩,⟨(R u29 Z1565 29),Z5298,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2229,Z6824,Z2229,Z2229⟩⟩,⟨⟨(R u78 Z291 78),Z3339,Z7797,(R u78 Z291 78)⟩,⟨Z1147,Z4535,Z1147,Z1147⟩,⟨(R Z1817 u103 103),(R Z5456 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u45 Z2335 45),Z7086,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u78 Z502 78),Z3633,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1323,(R Z4950 u84 84),Z1323,Z1323⟩,⟨Z1947,Z5620,Z1947,Z1947⟩,⟨(R u49 Z2527 49),Z7313,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z607,Z3831,Z607,Z607⟩,⟨Z1419,(R Z5201 u84 84),Z1419,Z1419⟩,⟨(R u45 Z2095 45),Z5797,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u56 Z2750 56),Z7540,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R u60 Z3075 60) u64 64),(R Z7711 u64 64),(R u1 Z99 1)⟩,⟨Z1005,Z4327,Z1005,Z1005⟩,⟨Z1641,(R Z5345 u84 84),Z1641,Z1641⟩,⟨Z2247,Z6848,Z2247,Z2247⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3424,Z7830,(R (R Z351 u72 72) u103 103)⟩,⟨Z1183,(R Z4592 u103 103),Z1183,Z1183⟩,⟨Z1833,Z5494,Z1833,Z1833⟩,⟨(R u45 Z2395 45),Z7119,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z539,Z3674,Z539,Z539⟩,⟨Z1347,Z4977,Z1347,Z1347⟩,⟨Z1970,Z5658,Z1970,Z1970⟩,⟨Z2574,Z7363,Z2574,Z2574⟩⟩,⟨⟨Z724,Z3877,Z724,Z724⟩,⟨Z1445,Z5225,Z1445,Z1445⟩,⟨Z2154,(R Z6291 u64 64),Z2154,Z2154⟩,⟨(R u56 Z2794 56),(R Z7565 u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩⟩,⟨⟨⟨Z139,(R Z3205 u125 125),Z7734,Z139⟩,⟨(R u93 Z1083 93),Z4415,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5377 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2273,Z6876,Z2273,Z2273⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3509,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u8 Z1207 8),Z4656,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1853,Z5537,Z1853,Z1853⟩,⟨Z2473,(R Z7151 u64 64),Z2473,Z2473⟩⟩,⟨⟨Z559,Z3719,Z559,Z559⟩,⟨Z1370,Z5005,Z1370,Z1370⟩,⟨Z2001,Z5696,Z2001,Z2001⟩,⟨(R u113 Z2614 113),(R Z7397 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4083,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1477 29),Z5248,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2175,(R Z6730 u64 64),Z2175,Z2175⟩,⟨(R (R u56 Z2861 56) u64 64),Z7618,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2989,Z7664,(R u65 Z32 65)⟩,⟨(R Z933 u84 84),Z4214,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1530 93),(R Z5277 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2211,Z6803,Z2211,Z2211⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3316 u120 120) u124 124),Z7776,(R u65 Z226 65)⟩,⟨Z1133,Z4495,Z1133,Z1133⟩,⟨Z1783,Z5436,Z1783,Z1783⟩,⟨(R u109 Z2313 109),(R Z7015 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z482 u14 14),Z3579,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1254,Z4932,Z1254,Z1254⟩,⟨(R u45 Z1886 45),Z5598,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2514 113),Z7259,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3764,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1407,Z5040,Z1407,Z1407⟩,⟨(R u8 Z2048 8),Z5738,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u113 Z2713 113),Z7513,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3044 127),Z7692,(R u65 Z65 65)⟩,⟨Z993,Z4248,Z993,Z993⟩,⟨(R u93 Z1582 93),(R Z5316 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2235,Z6830,Z2235,Z2235⟩⟩,⟨⟨(R u8 Z302 8),Z3355,Z7803,(R u8 Z302 8)⟩,⟨Z1169,Z4555,Z1169,Z1169⟩,⟨Z1821,Z5462,Z1821,Z1821⟩,⟨(R u109 Z2358 109),Z7091,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z512,Z3642,Z512,Z512⟩,⟨Z1330,Z4957,Z1330,Z1330⟩,⟨Z1951,(R Z5627 u103 103),Z1951,Z1951⟩,⟨(R u49 Z2531 49),Z7338,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z614 u80 80),Z3859,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1424,Z5208,Z1424,Z1424⟩,⟨(R u109 Z2116 109),Z5809,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2768,Z7544,Z2768,Z2768⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u45 (R u29 Z3124 29) 45),Z7716,(R u1 Z103 1)⟩,⟨Z1009,Z4335,Z1009,Z1009⟩,⟨Z1650,(R Z5353 u84 84),Z1650,Z1650⟩,⟨Z2251,(R Z6855 u64 64),Z2251,Z2251⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3464,Z7846,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1190,Z4602,Z1190,Z1190⟩,⟨Z1837,Z5510,Z1837,Z1837⟩,⟨(R u109 Z2412 109),Z7125,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z544,Z3680,Z544,Z544⟩,⟨Z1351,Z4982,Z1351,Z1351⟩,⟨Z1975,Z5670,Z1975,Z1975⟩,⟨(R u49 Z2579 49),Z7372,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z768,Z4054,Z768,Z768⟩,⟨(R Z1462 u124 124),Z5229,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2158,Z6475,Z2158,Z2158⟩,⟨(R u127 Z2831 127),Z7575,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z3209 u125 125),(R Z7740 u64 64),(R u8 Z158 8)⟩,⟨Z1101,Z4430,Z1101,Z1101⟩,⟨Z1733,(R Z5388 u84 84),Z1733,Z1733⟩,⟨Z2281,(R Z6931 u64 64),Z2281,Z2281⟩⟩,⟨⟨(R u8 Z376 8),Z3530,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z4675,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z1857,Z5553,Z1857,Z1857⟩,⟨(R Z2483 u80 80),Z7158,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z563,Z3725,Z563,Z563⟩,⟨Z1384,(R Z5013 u103 103),Z1384,Z1384⟩,⟨Z2032,Z5710,Z2032,Z2032⟩,⟨Z2628,Z7493,Z2628,Z2628⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4095,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1485 93),Z5252,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2179,Z6745,Z2179,Z2179⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7631 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2927 113),Z7640,(R u65 Z20 65)⟩,⟨Z883,Z4115,Z883,Z883⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5260 u103 103),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨Z2185,(R Z6763 u64 64),Z2185,Z2185⟩⟩,⟨⟨Z182,(R u127 Z3246 127),Z7748,Z182⟩,⟨Z1114,Z4443,Z1114,Z1114⟩,⟨Z1749,(R Z5403 u84 84),Z1749,Z1749⟩,⟨(R Z2292 u124 124),Z6974,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3542,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R Z4921 u84 84),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z1862,Z5566,Z1862,Z1862⟩,⟨(R u49 Z2490 49),Z7181,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z568,Z3737,Z568,Z568⟩,⟨Z1391,(R Z5021 u103 103),Z1391,Z1391⟩,⟨(R u8 Z2037 8),Z5718,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u56 Z2647 56),Z7501,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z2996 u124 124),(R Z7672 u64 64),(R u1 Z38 1)⟩,⟨Z960,Z4220,Z960,Z960⟩,⟨(R u93 Z1535 93),(R Z5285 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2219,Z6813,Z2219,Z2219⟩⟩,⟨⟨Z247,Z3325,(R Z7781 u64 64),Z247⟩,⟨Z1138,Z4518,Z1138,Z1138⟩,⟨Z1791,Z5444,Z1791,Z1791⟩,⟨(R u109 Z2322 109),Z7039,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z489,Z3614,Z489,Z489⟩,⟨(R u93 Z1292 93),(R Z4941 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1924,Z5603,Z1924,Z1924⟩,⟨(R u113 Z2519 113),Z7275,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z594,Z3820,Z594,Z594⟩,⟨Z1412,(R Z5194 u84 84),Z1412,Z1412⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5763 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2734,Z7523,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u60 Z3060 60),Z7700,(R u65 Z70 65)⟩,⟨Z998,(R Z4293 u84 84),Z998,Z998⟩,⟨(R u93 Z1593 93),(R Z5329 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2240,Z6836,Z2240,Z2240⟩⟩,⟨⟨Z320,Z3393,(R Z7811 u64 64),Z320⟩,⟨Z1175,Z4564,Z1175,Z1175⟩,⟨Z1826,Z5476,Z1826,Z1826⟩,⟨(R u109 Z2363 109),Z7108,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z531,Z3652,Z531,Z531⟩,⟨Z1337,Z4968,Z1337,Z1337⟩,⟨Z1961,Z5641,Z1961,Z1961⟩,⟨(R u113 Z2552 113),Z7346,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z714 78),Z3864,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u60 Z1429 60),Z5213,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2144,(R Z5830 u103 103),Z2144,Z2144⟩,⟨(R Z2781 u120 120),Z7552,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3182 u64 64),(R Z7722 u64 64),(R u65 Z118 65)⟩,⟨(R u29 Z1050 29),Z4363,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1658 u80 80),(R Z5364 u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u60 Z2259 60),(R Z6862 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R u8 Z363 8),Z3495,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1198,(R Z4623 u103 103),Z1198,Z1198⟩,⟨Z1846,Z5526,Z1846,Z1846⟩,⟨(R u16 Z2442 16),Z7137,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z550,Z3707,Z550,Z550⟩,⟨Z1356,Z4989,Z1356,Z1356⟩,⟨Z1984,(R Z5680 u103 103),Z1984,Z1984⟩,⟨(R u49 Z2591 49),Z7383,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4063,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1469 29),Z5238,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2164,Z6681,Z2164,Z2164⟩,⟨(R u56 Z2846 56),Z7585,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u113 Z2939 113),Z7646,(R u65 Z24 65)⟩,⟨Z906,Z4199,Z906,Z906⟩,⟨(R u29 Z1504 29),Z5266,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2189,Z6793,Z2189,Z2189⟩⟩,⟨⟨(R Z191 u84 84),(R u127 (R Z3260 u125 125) 127),Z7756,(R Z191 u84 84)⟩,⟨Z1121,Z4462,Z1121,Z1121⟩,⟨Z1760,Z5420,Z1760,Z1760⟩,⟨(R u45 Z2298 45),(R Z6981 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z452 65),Z3566,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z4925,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z1866,Z5575,Z1866,Z1866⟩,⟨(R u113 Z2507 113),Z7227,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u16 Z572 16),Z3756,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1395,Z5027,Z1395,Z1395⟩,⟨Z2041,(R Z5725 u103 103),Z2041,Z2041⟩,⟨(R (R Z2677 u84 84) u120 120),Z7505,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u60 Z3003 60),Z7680,(R u1 Z42 1)⟩,⟨(R Z984 u84 84),Z4231,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1555 29),Z5292,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2223,Z6821,Z2223,Z2223⟩⟩,⟨⟨(R u78 Z281 78),Z3331,Z7789,(R u78 Z281 78)⟩,⟨Z1144,Z4527,Z1144,Z1144⟩,⟨(R Z1813 u103 103),Z5452,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u45 Z2331 45),Z7083,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u78 Z497 78),Z3619,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1315,(R Z4945 u84 84),Z1315,Z1315⟩,⟨Z1943,Z5615,Z1943,Z1943⟩,⟨(R u49 Z2524 49),Z7308,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z601,Z3828,Z601,Z601⟩,⟨Z1416,(R Z5198 u84 84),Z1416,Z1416⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5789 u103 103),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u56 Z2747 56),Z7536,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u60 Z3067 60),Z7707,(R u1 Z90 1)⟩,⟨Z1002,(R Z4306 u84 84),Z1002,Z1002⟩,⟨(R Z1628 u64 64),(R Z5340 u84 84),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2244,Z6841,Z2244,Z2244⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3417,Z7824,(R (R Z348 u72 72) u103 103)⟩,⟨Z1180,Z4583,Z1180,Z1180⟩,⟨Z1830,Z5488,Z1830,Z1830⟩,⟨(R u45 Z2384 45),Z7113,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z536,Z3660,Z536,Z536⟩,⟨Z1344,Z4972,Z1344,Z1344⟩,⟨Z1966,(R Z5655 u103 103),Z1966,Z1966⟩,⟨(R u113 Z2556 113),(R Z7352 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z3874,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1434,Z5220,Z1434,Z1434⟩,⟨Z2151,Z5855,Z2151,Z2151⟩,⟨(R Z2786 u120 120),Z7558,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3197,Z7730,(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),(R Z4391 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5368 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2269,Z6871,Z2269,Z2269⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3503,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1203,(R Z4643 u103 103),Z1203,Z1203⟩,⟨Z1850,(R Z5534 u103 103),Z1850,Z1850⟩,⟨Z2467,Z7147,Z2467,Z2467⟩⟩,⟨⟨Z556,Z3715,Z556,Z556⟩,⟨Z1360,Z5002,Z1360,Z1360⟩,⟨Z1998,Z5688,Z1998,Z1998⟩,⟨(R u113 Z2605 113),(R Z7391 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4079,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1473 29),Z5242,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2171,Z6723,Z2171,Z2171⟩,⟨(R u56 Z2853 56),Z7598,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u60 Z2962 60),Z7657,(R u65 Z28 65)⟩,⟨(R Z930 u84 84),Z4210,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1527 93),Z5271,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2207,Z6798,Z2207,Z2207⟩⟩,⟨⟨(R u1 Z195 1),(R u127 Z3294 127),Z7769,(R u1 Z195 1)⟩,⟨Z1127,Z4471,Z1127,Z1127⟩,⟨Z1765,Z5432,Z1765,Z1765⟩,⟨(R u45 Z2303 45),Z6989,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z475,Z3574,Z475,Z475⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4929 u103 103),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1870,(R Z5590 u103 103),Z1870,Z1870⟩,⟨(R u113 Z2511 113),Z7243,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3761,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1402,(R Z5034 u103 103),Z1402,Z1402⟩,⟨(R u8 Z2045 8),Z5732,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2681,Z7509,Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3038 127),Z7688,(R u65 Z62 65)⟩,⟨Z990,Z4236,Z990,Z990⟩,⟨(R u29 Z1567 29),Z5301,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2230,Z6826,Z2230,Z2230⟩⟩,⟨⟨(R u78 Z293 78),Z3341,Z7798,(R u78 Z293 78)⟩,⟨Z1148,Z4536,Z1148,Z1148⟩,⟨Z1818,Z5457,Z1818,Z1818⟩,⟨(R u45 Z2337 45),Z7087,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u78 Z503 78),Z3637,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1327,Z4953,Z1327,Z1327⟩,⟨Z1948,Z5623,Z1948,Z1948⟩,⟨(R u49 Z2528 49),Z7318,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z611,Z3832,Z611,Z611⟩,⟨(R u60 Z1420 60),(R Z5202 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2096 45),Z5800,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2753,Z7541,Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R u60 Z3077 60) u64 64),Z7712,(R u1 Z100 1)⟩,⟨Z1006,Z4330,Z1006,Z1006⟩,⟨Z1643,(R Z5347 u84 84),Z1643,Z1643⟩,⟨(R u60 Z2248 60),Z6849,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u8 Z354 8),Z3427,Z7835,(R u8 Z354 8)⟩,⟨Z1184,Z4595,Z1184,Z1184⟩,⟨Z1834,Z5497,Z1834,Z1834⟩,⟨(R u45 Z2397 45),Z7120,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z541,Z3675,Z541,Z541⟩,⟨Z1348,Z4979,Z1348,Z1348⟩,⟨Z1971,Z5661,Z1971,Z1971⟩,⟨Z2575,Z7364,Z2575,Z2575⟩⟩,⟨⟨(R u16 Z729 16),Z3878,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1451,Z5226,Z1451,Z1451⟩,⟨Z2155,Z6369,Z2155,Z2155⟩,⟨(R u56 Z2797 56),Z7567,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨Z141,(R Z3206 u125 125),Z7735,Z141⟩,⟨(R u93 Z1088 93),Z4422,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5380 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2275,Z6878,Z2275,Z2275⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3512,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u56 Z1208 56),Z4665,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1854,Z5540,Z1854,Z1854⟩,⟨Z2475,Z7152,Z2475,Z2475⟩⟩,⟨⟨Z560,Z3721,Z560,Z560⟩,⟨Z1380,Z5006,Z1380,Z1380⟩,⟨Z2002,Z5700,Z2002,Z2002⟩,⟨(R u113 Z2615 113),Z7489,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u16 Z796 16),Z4084,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1480 29),Z5249,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2176,Z6737,Z2176,Z2176⟩,⟨(R (R u56 Z2862 56) u64 64),Z7620,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z2991,(R Z7666 u64 64),(R u65 Z34 65)⟩,⟨Z934,Z4215,Z934,Z934⟩,⟨(R u93 Z1531 93),Z5278,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2212,Z6806,Z2212,Z2212⟩⟩,⟨⟨(R u65 Z227 65),Z3317,Z7777,(R u65 Z227 65)⟩,⟨Z1134,Z4496,Z1134,Z1134⟩,⟨Z1786,Z5437,Z1786,Z1786⟩,⟨(R u109 Z2314 109),Z7019,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z483,Z3586,Z483,Z483⟩,⟨(R u29 Z1255 29),Z4935,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z1905 109),Z5599,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2515 113),Z7265,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u16 Z583 16),Z3765,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1408,Z5042,Z1408,Z1408⟩,⟨(R u56 (R u8 Z2049 8) 56),Z5741,(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,⟨(R u113 Z2714 113),Z7514,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3049 u124 124),Z7694,(R u65 Z66 65)⟩,⟨Z994,(R Z4254 u84 84),Z994,Z994⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5318 u84 84),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2236,Z6831,Z2236,Z2236⟩⟩,⟨⟨(R u8 Z305 8),Z3357,Z7805,(R u8 Z305 8)⟩,⟨Z1170,Z4556,Z1170,Z1170⟩,⟨Z1822,Z5468,Z1822,Z1822⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7092,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z518,Z3644,Z518,Z518⟩,⟨Z1331,Z4959,Z1331,Z1331⟩,⟨Z1953,Z5632,Z1953,Z1953⟩,⟨(R u49 Z2532 49),Z7340,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z616 u80 80),Z3860,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1425,Z5209,Z1425,Z1425⟩,⟨(R u109 Z2121 109),(R Z5818 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2769,(R Z7545 u64 64),Z2769,Z2769⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3158,Z7718,(R u1 Z104 1)⟩,⟨Z1013,Z4336,Z1013,Z1013⟩,⟨(R Z1653 u80 80),(R (R Z5355 u84 84) u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u60 Z2252 60),Z6856,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R u8 Z359 8),Z3465,(R Z7847 u64 64),(R u8 Z359 8)⟩,⟨Z1193,Z4603,Z1193,Z1193⟩,⟨Z1838,Z5515,Z1838,Z1838⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7128,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z545,Z3682,Z545,Z545⟩,⟨Z1352,(R Z4983 u103 103),Z1352,Z1352⟩,⟨Z1976,Z5673,Z1976,Z1976⟩,⟨(R u49 Z2587 49),(R Z7376 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4055,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5230,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2159,Z6589,Z2159,Z2159⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7577 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R u127 Z3242 127),Z7741,(R u8 Z159 8)⟩,⟨Z1102,Z4431,Z1102,Z1102⟩,⟨Z1734,(R (R Z5391 u84 84) u103 103),Z1734,Z1734⟩,⟨Z2283,Z6947,Z2283,Z2283⟩⟩,⟨⟨Z406,Z3531,Z406,Z406⟩,⟨(R u8 Z1213 8),Z4676,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1858,Z5554,Z1858,Z1858⟩,⟨(R Z2484 u80 80),Z7160,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z564,Z3726,Z564,Z564⟩,⟨Z1385,Z5014,Z1385,Z1385⟩,⟨(R u56 Z2033 56),Z5711,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7495,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4099,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1486 93),Z5253,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2180,Z6748,Z2180,Z2180⟩,⟨Z2893,Z7634,Z2893,Z2893⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36815 ok36815)
