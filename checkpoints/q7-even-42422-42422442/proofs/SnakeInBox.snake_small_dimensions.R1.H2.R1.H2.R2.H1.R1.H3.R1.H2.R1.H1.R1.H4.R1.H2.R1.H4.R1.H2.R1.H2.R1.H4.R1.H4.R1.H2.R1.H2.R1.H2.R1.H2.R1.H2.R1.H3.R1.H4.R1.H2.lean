import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s31180 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1143997876692082712) (lf 57349) (lf 57349)) (node (lf 15637733513) (lf 7084324429206577840156) (lf 15637733513) (lf 15637733513)) (node (lf 57729259970569) (lf 1130512367516958732) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986896951) (lf 7969876222341210996748) (lf 7986896951) (lf 7986896951))) (node (node (lf 1188989884648439812) (lf 783720897659125804) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 62125695688749) (lf 94563100622878) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571270) (lf 140754334023716) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099197104318) (lf 747680004737122326) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10537312403) (lf 10939531340) (lf 10537312403) (lf 10537312403)) (node (lf 9076626847213796245654) (lf 7084360466799689891884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 843877) (lf 1130531063107223622) (lf 843877) (lf 843877)) (node (lf 3309873) (lf 8707745999584586399782) (lf 3309873) (lf 3309873))) (node (node (lf 221195) (lf 783709903146827800) (lf 221195) (lf 221195)) (node (lf 16980091053) (lf 105558217130048) (lf 16980091053) (lf 16980091053)) (node (lf 7584161865) (lf 738665108900970504) (lf 7584161865) (lf 7584161865)) (node (lf 3309933) (lf 9076689904751377694788) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1335443) (lf 85767007789084) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 9297942725255005323292) (lf 15772000427) (lf 15772000427)) (node (lf 1663119) (lf 972862741193359374) (lf 1663119) (lf 1663119)) (node (lf 9372058511608756486326) (lf 8781325797102559870990) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1155085) (lf 1135001675037114412) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 819754091852234782) (lf 1482805) (lf 1482805)) (node (lf 14564376728) (lf 107762541953072) (lf 14564376728) (lf 14564376728)) (node (lf 3449251) (lf 8707836062781040951318) (lf 3449251) (lf 3449251))) (node (node (lf 30238650327059) (lf 138546787385411) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288719513) (lf 94565516771372) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925283) (lf 140751984877656) (lf 1925283) (lf 1925283)) (node (lf 3408193) (lf 1098979471933243440) (lf 3408193) (lf 3408193))) (node (node (lf 6509813789) (lf 7896026202248525037592) (lf 6509813789) (lf 6509813789)) (node (lf 12819292335) (lf 138546787385416) (lf 12819292335) (lf 12819292335)) (node (lf 139104127639725) (lf 972852292208689160) (lf 139104127639725) (lf 139104127639725)) (node (lf 3506553) (lf 9076770970644182138950) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000375941) (lf 107213926793246) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 864776895194464284) (lf 130303739125925) (lf 130303739125925)) (node (lf 16443482329) (lf 1130512368053829652) (lf 16443482329) (lf 16443482329)) (node (lf 1040507) (lf 8781532962685419290638) (lf 1040507) (lf 1040507))) (node (node (lf 1215988393071165446) (lf 819754099167117364) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 103916265447589) (lf 105557948629022) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810587) (lf 17181925424) (lf 1810587) (lf 1810587)) (node (lf 3326223) (lf 1071946878650023972) (lf 3326223) (lf 3326223))) (node (node (lf 1677910037) (lf 702645109854011416) (lf 1677910037) (lf 1677910037)) (node (lf 1548459) (lf 95663954657326) (lf 1548459) (lf 1548459)) (node (lf 15638241477) (lf 140754334613612) (lf 15638241477) (lf 15638241477)) (node (lf 3424585) (lf 140750776483888) (lf 3424585) (lf 3424585))) (node (node (lf 55528894341157) (lf 1134990677303164952) (lf 55528894341157) (lf 55528894341157)) (node (lf 140750441906360) (lf 1130485978969063432) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040943791) (lf 9002893888271801679880) (lf 16040943791) (lf 16040943791)) (node (lf 3506559) (lf 1153055660595642472) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4764917767) (lf 117653516083230) (lf 4764917767) (lf 4764917767)) (node (lf 61026184060943) (lf 1134992876326453276) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426780905495) (lf 1044920335768289302) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345131228) (lf 738671705970737172) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10134659219) (lf 107215269232704) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 138546787221534) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389369885) (lf 972885277557686299) (lf 8389369885) (lf 8389369885)) (node (lf 3162407) (lf 9076689887159191650340) (lf 3162407) (lf 3162407))) (node (node (lf 5973155865) (lf 1134990677302820888) (lf 5973155865) (lf 5973155865)) (node (lf 4362575901) (lf 98963563479092) (lf 4362575901) (lf 4362575901)) (node (lf 7986798663) (lf 8781289765007005958152) (lf 7986798663) (lf 7986798663)) (node (lf 3408225) (lf 1153029269094957112) (lf 3408225) (lf 3408225))) (node (node (lf 10847144912193109418018) (lf 9372080980121890029592) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1630279) (lf 1062934733338279944) (lf 1630279) (lf 1630279)) (node (lf 16577896691) (lf 9003074032256896827400) (lf 16577896691) (lf 16577896691)) (lf 864780748853870616)))) (node (node (node (node (lf 1106053) (lf 774708756574732316) (lf 1106053) (lf 1106053)) (node (lf 15637880969) (lf 774704904257503260) (lf 15637880969) (lf 15637880969)) (node (lf 5167996939) (lf 1062934733606715404) (lf 5167996939) (lf 5167996939)) (node (lf 69826975260727) (lf 8560262104693537964044) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10268778631) (lf 819749701120606252) (lf 10268778631) (lf 10268778631)) (node (lf 1369155862660497452) (lf 1135001672419213342) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 9076798002144061472918) (lf 891803996086911014) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304291885248) (lf 882787994900496406) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 99516071190661) (lf 138546787221571) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558581) (lf 810742497369554988) (lf 35737953558581) (lf 35737953558581)) (node (lf 106994141370981130044981282) (lf 1130534361642156102) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 7969885243834116915238) (lf 3359031) (lf 3359031))) (node (node (lf 1286173) (lf 9297942723055982067736) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 1144019866924679232) (lf 4362592303) (lf 4362592303)) (node (lf 109412288176133265261412394) (lf 8707601867903835865096) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3342703) (lf 9076770969544670511172) (lf 3342703) (lf 3342703)))) (node (node (node (lf 872488965) (lf 85768349966364) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 810733699934355484) (lf 1417261) (lf 1417261)) (node (lf 1958111) (lf 1071941932995690510) (lf 1958111) (lf 1958111)) (node (lf 7986815065) (lf 7969732108252646506510) (lf 7986815065) (lf 7986815065))) (node (node (lf 9887652997285959254020) (lf 810743601377476654) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 64324987412517) (lf 98962489376798) (lf 64324987412517) (lf 64324987412517)) (node (lf 761883) (lf 118757658394672) (lf 761883) (lf 761883)) (node (lf 3178761) (lf 8707908120375079010326) (lf 3178761) (lf 3178761))) (node (node (lf 100615582834835) (lf 138549404860528) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 1135001672419639340) (lf 12416622745) (lf 12416622745)) (node (lf 1876069) (lf 1071984265065775208) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 972885277557686320) (lf 3522881) (lf 3522881))) (node (node (lf 4362313753) (lf 9371765728147973521432) (lf 4362313753) (lf 4362313753)) (node (lf 4362592305) (lf 138546787385420) (lf 4362592305) (lf 4362592305)) (node (lf 130307833233580) (lf 1098953083654111240) (lf 130307833233580) (lf 130307833233580)) (node (lf 3375485) (lf 9076843028238220197958) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221666949) (lf 98966985670686) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 864776897878818844) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443449493) (lf 1062934734143586324) (lf 16443449493) (lf 16443449493)) (node (lf 2056435) (lf 8707754993589701623822) (lf 2056435) (lf 2056435))) (node (node (lf 11745222795) (lf 107214464090164) (lf 11745222795) (lf 11745222795)) (node (lf 134702859460773) (lf 105560632983582) (lf 134702859460773) (lf 134702859460773)) (node (lf 1826971) (lf 1130512370469748792) (lf 1826971) (lf 1826971)) (node (lf 3375389) (lf 7969822192339821985828) (lf 3375389) (lf 3375389))) (node (node (lf 1677910025) (lf 9297861658262689251352) (lf 1677910025) (lf 1677910025)) (node (lf 1564843) (lf 963865984212058158) (lf 1564843) (lf 1564843)) (node (lf 15906676901) (lf 140754334679156) (lf 15906676901) (lf 15906676901)) (node (lf 3490125) (lf 140751984590896) (lf 3490125) (lf 3490125))) (node (node (lf 88255274414894044026257412) (lf 83570400526360) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 1130494775062216712) (lf 680003) (lf 680003)) (node (lf 17114718383) (lf 8560181037701221892104) (lf 17114718383) (lf 17114718383)) (node (lf 89620398456856) (lf 1153055660864077932) (lf 89620398456856) (lf 89620398456856)))) (node (node (node (lf 11208302727) (lf 13087014942) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 9298122869240100470812) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038389123694614) (lf 140747555692566) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089087) (lf 140747420860436) (lf 2089087) (lf 2089087))) (node (node (lf 1220629) (lf 105559559266368) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 1135024762163740702) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 1044942876092203076) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 1153051257985663012) (lf 3309863) (lf 3309863))) (node (node (lf 119307280507017) (lf 6715389545532692463640) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107765) (lf 864791190456238134) (lf 8389107765) (lf 8389107765)) (node (lf 16577798375) (lf 6051198663690790535176) (lf 16577798375) (lf 16577798375)) (node (lf 3514795) (lf 8707836081472738623544) (lf 3514795) (lf 3514795))) (node (node (lf 11745419399) (lf 819740897712521244) (lf 11745419399) (lf 11745419399)) (node (lf 12027736550504384708614) (lf 1130537656016338952) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9224480056519836713138) (lf 9076870015751124008968) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 83567716098072)))) (node (node (node (node (lf 1597573) (lf 810737553593761820) (lf 1597573) (lf 1597573)) (node (lf 127555698213000) (lf 6641611578635998052380) (lf 127555698213000) (lf 127555698213000)) (node (lf 12249124504285601153092) (lf 140754333827084) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 140204310323415) (lf 1153051256375050252) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1122437) (lf 94568939356204) (lf 1122437) (lf 1122437)) (node (lf 3691421747) (lf 864786790262095902) (lf 3691421747) (lf 3691421747)) (node (lf 6510288983) (lf 1130531060959739942) (lf 6510288983) (lf 6510288983)) (node (lf 17249042624) (lf 1098960780235505686) (lf 17249042624) (lf 17249042624))) (node (node (lf 10537312389) (lf 117660831187030) (lf 10537312389) (lf 10537312389)) (node (lf 3825655833) (lf 819749695282135084) (lf 3825655833) (lf 3825655833)) (node (lf 1876163) (lf 1130538759688732742) (lf 1876163) (lf 1876163)) (node (lf 3522871) (lf 9076861025044543668262) (lf 3522871) (lf 3522871))) (node (node (lf 990878240020267148) (lf 810731500911099928) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309023) (lf 9298122889031309770816) (lf 4228309023) (lf 4228309023)) (node (lf 16040943787) (lf 747672308155727880) (lf 16040943787) (lf 16040943787)) (node (lf 3457393) (lf 8781713136357328388164) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483134469) (lf 1134996726765027356) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416805) (lf 9371756723147742019612) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071978770662473870) (lf 140754333843470) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7852597305) (lf 8707610878401625505806) (lf 7852597305) (lf 7852597305))) (node (node (lf 95118293049483) (lf 95662612439086) (lf 95118293049483) (lf 95118293049483)) (node (lf 93089501971846011145191444) (lf 864791188308672542) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 680011) (lf 129749620228123) (lf 680011) (lf 680011)) (node (lf 3326217) (lf 7231871364596804927524) (lf 3326217) (lf 3326217))) (node (node (lf 118209782161559) (lf 1144052856904466556) (lf 118209782161559) (lf 118209782161559)) (node (lf 499763) (lf 810743596881182766) (lf 499763) (lf 499763)) (node (lf 7047258149) (lf 1130538761970434152) (lf 7047258149) (lf 7047258149)) (node (lf 3260741) (lf 1107993268392067120) (lf 3260741) (lf 3260741))) (node (node (lf 303139) (lf 864774697781821464) (lf 303139) (lf 303139)) (node (lf 11806208975238779568176) (lf 138546787516512) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1957999) (lf 7305739390291907379208) (lf 1957999) (lf 1957999)) (node (lf 3473789) (lf 1153051260267364422) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1006706695) (lf 105564055535646) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763674252) (lf 963856087936204828) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1098999269854691476) (lf 140754333892628) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 14020088513050675347548) (lf 8707836058382994440206) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1433743) (lf 100066497462326) (lf 1433743) (lf 1433743)) (node (lf 9002857885867424759956) (lf 117653516124190) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1663131) (lf 1062950677531951160) (lf 1663131) (lf 1663131)) (node (lf 3440927) (lf 7969876235535350530084) (lf 3440927) (lf 3440927))) (node (node (lf 48929945346057) (lf 810731499300306968) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466523) (lf 819754094670823476) (lf 1466523) (lf 1466523)) (node (lf 1892455) (lf 5534662808028219293704) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 1108015258624950320) (lf 3490135) (lf 3490135))) (node (node (lf 12148056197) (lf 963853890657894424) (lf 12148056197) (lf 12148056197)) (node (lf 1728707) (lf 882790748243132424) (lf 1728707) (lf 1728707)) (node (lf 62129856913457) (lf 9076689871766028861448) (lf 62129856913457) (lf 62129856913457)) (lf 774702703288090648))) (node (node (node (lf 13355835527) (lf 138549404860446) (lf 13355835527) (lf 13355835527)) (node (lf 131404458746023) (lf 1144000075715575836) (lf 131404458746023) (lf 131404458746023)) (node (lf 122610110881943) (lf 828752501791981604) (lf 122610110881943) (lf 122610110881943)) (node (lf 14093884496544365527102) (lf 8707908119275567382548) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 29139004497941) (lf 1135014321366990912) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 139646433230878) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523604055) (lf 1130534361507938372) (lf 8523604055) (lf 8523604055)) (node (lf 3440941) (lf 891803990382477350) (lf 3440941) (lf 3440941))) (node (node (lf 972861642219094152) (lf 7895981166252251250712) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559221) (lf 100062001168438) (lf 12953559221) (lf 12953559221)) (node (lf 16040911047) (lf 7969660047360073564168) (lf 16040911047) (lf 16040911047)) (node (lf 3309923) (lf 1153052358839484472) (lf 3309923) (lf 3309923))) (node (node (lf 15503515783) (lf 963856087935860764) (lf 15503515783) (lf 15503515783)) (node (lf 48933166964805) (lf 698139315498287116) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564533) (lf 9002749775282748817420) (lf 7852564533) (lf 7852564533)) (lf 89620398997528)))) (node (node (node (node (lf 1597575) (lf 864780749122306076) (lf 1597575) (lf 1597575)) (node (lf 3154468875) (lf 783712102170083356) (lf 3154468875) (lf 3154468875)) (node (lf 100344827939107644646129676) (lf 747682759824424974) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1144050111280365750) (lf 675618012652552206) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 11476770955) (lf 94564442988588) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 95663954444318) (lf 12282388627) (lf 12282388627)) (node (lf 6510288969) (lf 1130537658029604902) (lf 6510288969) (lf 6510288969)) (node (lf 3219847) (lf 8707745990788493377558) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 10939662432) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 864785692898099244) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892547) (lf 1062968269717995608) (lf 1892547) (lf 1892547)) (node (lf 3473723) (lf 1153055656166457382) (lf 3473723) (lf 3473723))) (node (node (lf 2080563215) (lf 9371756720948718764056) (lf 2080563215) (lf 2080563215)) (node (lf 8523341855) (lf 6443073608) (lf 8523341855) (lf 8523341855)) (node (lf 68727060930605) (lf 9002758780282980319240) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375481) (lf 9003083072441500418116) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630814725) (lf 1144000075715338268) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238059478307651596) (lf 819740900531290140) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309215443) (lf 85222083657748) (lf 16309215443) (lf 16309215443)) (node (lf 1693418338862694456) (lf 1153022669206519822) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 95118293049477) (lf 95668451278894) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025196665124454420) (lf 100062001020958) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1827037) (lf 134150821412912) (lf 1827037) (lf 1827037)) (node (lf 3293453) (lf 891802890870849572) (lf 3293453) (lf 3293453))) (node (node (lf 963870386017198226) (lf 6641530511643681980440) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 417835) (lf 9371765740242601426990) (lf 417835) (lf 417835)) (node (lf 7852564517) (lf 1108015261108060268) (lf 7852564517) (lf 7852564517)) (node (lf 3211591) (lf 1062958370958917680) (lf 3211591) (lf 3211591))) (node (node (lf 1400995) (lf 83567984574488) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 698134917183275016) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 69826438291503) (lf 7969876220142187741192) (lf 69826438291503) (lf 69826438291503)) (node (lf 3383707) (lf 1153051261475323992) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543626759) (lf 4832387102) (lf 1543626759) (lf 1543626759)) (node (lf 26941189349415) (lf 1144000075715379228) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 882790749182656534) (lf 1761367) (lf 1761367)) (node (lf 114852565098911132447113276) (lf 9076861011850404134926) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1171593) (lf 1135007172595253302) (lf 1171593) (lf 1171593)) (node (lf 1499191) (lf 139646433034270) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 1130538758749208632) (lf 8389402717) (lf 8389402717)) (node (lf 3227941) (lf 7969885242734605287460) (lf 3227941) (lf 3227941))) (node (node (lf 31337759285257) (lf 83567984230424) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150015983770) (lf 98962489540660) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047274535) (lf 7231763262812585050120) (lf 7047274535) (lf 7047274535)) (node (lf 3440987) (lf 1108019656671526960) (lf 3440987) (lf 3440987))) (node (node (lf 1368103) (lf 1134990677303361560) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 972862740790706184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1657386792662171696) (lf 8781623031379431981064) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 810737553325326360))) (node (node (node (lf 7305658333200028598407) (lf 139646432993310) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664260750) (lf 810742494416699422) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164807) (lf 972867689868099620) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304358887647) (lf 1153055654958497812) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 86321931657363) (lf 13087014984) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968320663) (lf 6641611587432091074604) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587351) (lf 140754334285892) (lf 17114587351) (lf 17114587351)) (node (lf 3457327) (lf 140748628820006) (lf 3457327) (lf 3457327))) (node (node (lf 1269787) (lf 9371720692151699734552) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 963870382258569270) (lf 12685058221) (lf 12685058221)) (node (lf 15503777959) (lf 8707538817509052563464) (lf 15503777959) (lf 15503777959)) (node (lf 3309929) (lf 7969885260326791331908) (lf 3309929) (lf 3309929))) (node (node (lf 11208532105) (lf 1144000075715035164) (lf 11208532105) (lf 11208532105)) (node (lf 48933166964745) (lf 85221546786828) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104664461493) (lf 1098955282677366796) (lf 139104664461493) (lf 139104664461493)) (lf 1134996726496591896))))) (node (node (node (node (node (lf 90117) (lf 89620666892316) (lf 90117) (lf 90117)) (node (lf 12416491657) (lf 774704902646890524) (lf 12416491657) (lf 12416491657)) (node (lf 57730333745161) (lf 972862741059141644) (lf 57730333745161) (lf 57730333745161)) (node (lf 8523800663) (lf 8707745985290935238668) (lf 8523800663) (lf 8523800663))) (node (node (lf 9740205143286557491204) (lf 878297596391964716) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 62126769446959) (lf 963864884028997662) (lf 62126769446959) (lf 62126769446959)) (node (lf 8191327264458147414166) (lf 91269867372582) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9408965512754617893054) (lf 7231871356900223533078) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 86321931657349) (lf 6443073603) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 810742495758942252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876645) (lf 1062958374113345606) (lf 876645) (lf 876645)) (node (lf 3375413) (lf 8781532975879558823974) (lf 3375413) (lf 3375413))) (node (node (lf 1286299) (lf 7895990173451506008088) (lf 1286299) (lf 1286299)) (node (lf 16980091037) (lf 963875879145504832) (lf 16980091037) (lf 16980091037)) (node (lf 13282160193960349040712) (lf 7231862342004387381256) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162479) (lf 1153030369411907652) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1597587) (lf 107212853313564) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 9371729701549977747484) (lf 11745452171) (lf 11745452171)) (node (lf 1827015) (lf 1044920335231418382) (lf 1827015) (lf 1827015)) (node (lf 7986913385) (lf 6125057700878335901710) (lf 7986913385) (lf 7986913385))) (node (node (lf 42333143932939) (lf 1135014320024813612) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339638579237) (lf 864790088797028382) (lf 31339638579237) (lf 31339638579237)) (node (lf 778333) (lf 138001863180336) (lf 778333) (lf 778333)) (node (lf 3482023) (lf 8781623039076013375510) (lf 3482023) (lf 3482023))) (node (node (lf 47832447049751) (lf 138551552344160) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639129) (lf 94564443062316) (lf 12416639129) (lf 12416639129)) (node (lf 1990851) (lf 140754334449752) (lf 1990851) (lf 1990851)) (node (lf 3440961) (lf 1107986671322202160) (lf 3440961) (lf 3440961))) (node (node (lf 4362330137) (lf 819738701508034584) (lf 4362330137) (lf 4362330137)) (node (lf 17114325175) (lf 139646433230920) (lf 17114325175) (lf 17114325175)) (node (lf 139104127590573) (lf 1044909887320358920) (lf 139104127590573) (lf 139104127590573)) (node (lf 3539321) (lf 1153040265150922822) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074117765) (lf 95668450738206) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 864776895462899740) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832836757) (lf 1130522263658627092) (lf 14832836757) (lf 14832836757)) (node (lf 1007723) (lf 9002893891570336563214) (lf 1007723) (lf 1007723))) (node (node (lf 1215997189164187654) (lf 864790088998453300) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 101716973625493) (lf 105558217064478) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827027) (lf 882806692436803640) (lf 1827027) (lf 1827027)) (node (lf 3277077) (lf 1098968476816900132) (lf 3277077) (lf 3277077))) (node (node (lf 13745439023113) (lf 7895909108658213191704) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 95665028399150) (lf 1548443) (lf 1548443)) (node (lf 15638241445) (lf 1130537662861443182) (lf 15638241445) (lf 15638241445)) (node (lf 3375437) (lf 1044953867785797680) (lf 3375437) (lf 3375437))) (node (node (lf 10773132750418740527108) (lf 1143997876692123672) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 565315) (lf 738675560167014408) (lf 565315) (lf 565315)) (node (lf 17114718439) (lf 9076680864566774104072) (lf 17114718439) (lf 17114718439)) (node (lf 3539327) (lf 9076870070726705397868) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4765048839) (lf 117660831105054) (lf 4765048839) (lf 4765048839)) (node (lf 25841409253391) (lf 1144000075715411996) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215151174) (lf 1130531059885998102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445872513900345000124) (lf 8707601874500905631764) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12013707411) (lf 963875879145463872) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 139646433067038) (lf 65424633159703) (lf 65424633159703)) (node (lf 2072797) (lf 972885282054144068) (lf 2072797) (lf 2072797)) (node (lf 3211559) (lf 8781623046772594769956) (lf 3211559) (lf 3211559))) (node (node (lf 48932092846089) (lf 1143997876691779608) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389140541) (lf 1135006070466150452) (lf 8389140541) (lf 8389140541)) (node (lf 7986798631) (lf 9002650693891923230728) (lf 7986798631) (lf 7986798631)) (node (lf 3440993) (lf 7969885253729721565240) (lf 3440993) (lf 3440993))) (node (node (lf 10847144907794593103878) (lf 774704900767727644) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027664485213765386246) (lf 1071941932593037320) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443662515) (lf 9076861008551869251592) (lf 16443662515) (lf 16443662515)) (lf 864774695835664408)))) (node (node (node (node (lf 1138821) (lf 878296495806578716) (lf 1138821) (lf 1138821)) (node (lf 101166211170440) (lf 774704905331245084) (lf 101166211170440) (lf 101166211170440)) (node (lf 1925323) (lf 1071941932861472780) (lf 1925323) (lf 1925323)) (node (lf 69826975031351) (lf 8707908114877520871436) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1122439) (lf 864785690951942188) (lf 1122439) (lf 1122439)) (node (lf 1369155863667154990) (lf 1144008871808172062) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 9076798001593970114710) (lf 1130512369261789222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304291885248) (lf 891795194289455126) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 10268876933) (lf 138551552344140) (lf 10268876933) (lf 10268876933)) (node (lf 31339772813337) (lf 810742498443296812) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892581) (lf 1098987171132375110) (lf 1892581) (lf 1892581)) (node (lf 3408183) (lf 8707755006783841157158) (lf 3408183) (lf 3408183))) (node (node (lf 1946329101) (lf 9371729699350954491928) (lf 1946329101) (lf 1946329101)) (node (lf 4362592287) (lf 105559559340096) (lf 4362592287) (lf 4362592287)) (node (lf 16040960235) (lf 8781388844198808289288) (lf 16040960235) (lf 16040960235)) (node (lf 3375473) (lf 8707908145663846449220) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1409359877) (lf 107212853477404) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 810733701276532764) (lf 26941055131685) (lf 26941055131685)) (node (lf 1958031) (lf 1130534357884059662) (lf 1958031) (lf 1958031)) (node (lf 7986815033) (lf 8781388847497343172622) (lf 7986815033) (lf 7986815033))) (node (node (lf 9887797121270128132100) (lf 819750800632234030) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638464533) (lf 98963563118622) (lf 31339638464533) (lf 31339638464533)) (node (lf 778315) (lf 138003205521456) (lf 778315) (lf 778315)) (node (lf 3211529) (lf 1153049058022850582) (lf 3211529) (lf 3211529))) (node (node (lf 118207768879251) (lf 138551552344176) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526425) (lf 1144008871808598060) (lf 12953526425) (lf 12953526425)) (node (lf 7315726437) (lf 1130534363923857512) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 1044942872669356080) (lf 3547567) (lf 3547567))) (node (node (lf 6509797401) (lf 864774696171208728) (lf 6509797401) (lf 6509797401)) (node (lf 4362575929) (lf 139646433230924) (lf 4362575929) (lf 4362575929)) (node (lf 138554371817644) (lf 1107960283043069960) (lf 138554371817644) (lf 138554371817644)) (node (lf 3391869) (lf 8781713137456840015942) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221798021) (lf 98960543219742) (lf 13221798021) (lf 13221798021)) (node (lf 846771849111306380) (lf 9298023790048298139676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16443285653) (lf 1071941933398343700) (lf 16443285653) (lf 16443285653)) (node (lf 2056427) (lf 9076689875064563744782) (lf 2056427) (lf 2056427))) (node (node (lf 1171595) (lf 98966986162228) (lf 1171595) (lf 1171595)) (node (lf 134702322458773) (lf 1135012667535654942) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728715) (lf 1130522266074546232) (lf 1728715) (lf 1728715)) (node (lf 3391773) (lf 8707691955289546227748) (lf 3391773) (lf 3391773))) (node (node (lf 3825410071) (lf 9371648634557661675544) (lf 3825410071) (lf 3825410071)) (node (lf 1564827) (lf 95665028595758) (lf 1564827) (lf 1564827)) (node (lf 16443547845) (lf 140754334695542) (lf 16443547845) (lf 16443547845)) (node (lf 3359063) (lf 1062977062656868400) (lf 3359063) (lf 3359063))) (node (node (lf 12148121765) (lf 1134990677303197720) (lf 12148121765) (lf 12148121765)) (node (lf 1614019) (lf 85221278351368) (lf 1614019) (lf 1614019)) (node (lf 1144045712696983726) (lf 8707754990291166740488) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 83567380250648) (lf 9076897093423981297774) (lf 83567380250648) (lf 83567380250648)))) (node (node (node (lf 13355786375) (lf 10939662366) (lf 13355786375) (lf 13355786375)) (node (lf 91276186993368266130636814) (lf 9371909845535072895004) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311441748167) (lf 140754333909014) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544902529118) (lf 8707691946493453205524) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15944596496403) (lf 107215269396544) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104703966975552176150) (lf 1144031961552699422) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510338135) (lf 1130531062973005892) (lf 6510338135) (lf 6510338135)) (node (lf 3326247) (lf 1153052357497307172) (lf 3326247) (lf 3326247))) (node (node (lf 119309428007063) (lf 7084324427007554584600) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094009373) (lf 864791191529979958) (lf 4094009373) (lf 4094009373)) (node (lf 15638257863) (lf 6124985639985762959368) (lf 15638257863) (lf 15638257863)) (node (lf 3539297) (lf 8707908139066776682552) (lf 3539297) (lf 3539297))) (node (node (lf 15503581351) (lf 864776894657314844) (lf 15503581351) (lf 15503581351)) (node (lf 15503909063) (lf 1130538755527983112) (lf 15503909063) (lf 15503909063)) (node (lf 2007157) (lf 738667307924226060) (lf 2007157) (lf 2007157)) (lf 83567984533528)))) (node (node (node (node (lf 1138823) (lf 810733699330375708) (lf 1138823) (lf 1138823)) (node (lf 127555698196616) (lf 6715398554930970476572) (lf 127555698196616) (lf 127555698196616)) (node (lf 12249052438445024641036) (lf 698139315632504846) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 140204310323383) (lf 1153055654421626892) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10268778629) (lf 107213927055404) (lf 10268778629) (lf 10268778629)) (node (lf 12282405043) (lf 95662343831582) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348761) (lf 1062940781927301158) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 1107967979624464406) (lf 3162371) (lf 3162371))) (node (node (lf 12147990677) (lf 117655261069379) (lf 12147990677) (lf 12147990677)) (node (lf 4362543157) (lf 819749696624312364) (lf 4362543157) (lf 4362543157)) (node (lf 1876131) (lf 140754334302278) (lf 1876131) (lf 1876131)) (node (lf 3359035) (lf 1153051258119880742) (lf 3359035) (lf 3359035))) (node (node (lf 990895282651873428) (lf 810731502253277208) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341879) (lf 105560633245760) (lf 8523341879) (lf 8523341879)) (node (lf 9224444023324234301610) (lf 7231871349203642138632) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3482023) (lf 9003074065242245660740) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 1134992876326379548) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416781) (lf 7084369465202851627036) (lf 59926672416781) (lf 59926672416781)) (node (lf 1761491) (lf 698140415546802196) (lf 1761491) (lf 1761491)) (node (lf 7047159865) (lf 1153012773601722382) (lf 7047159865) (lf 7047159865))) (node (node (lf 10537246853) (lf 107214061273134) (lf 10537246853) (lf 10537246853)) (node (lf 93091568025198314593337380) (lf 100060390408222) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1007699) (lf 129752774836272) (lf 1007699) (lf 1007699)) (node (lf 3178765) (lf 7305658340891777351716) (lf 3178765) (lf 3178765))) (node (node (lf 118209782145159) (lf 702645106767003672) (lf 118209782145159) (lf 118209782145159)) (node (lf 516147) (lf 819750794793762862) (lf 516147) (lf 516147)) (node (lf 7315693637) (lf 140754334580840) (lf 7315693637) (lf 7315693637)) (node (lf 3293509) (lf 140750642249776) (lf 3293509) (lf 3293509))) (node (node (lf 319523) (lf 864774698855563288) (lf 319523) (lf 319523)) (node (lf 141300197744825) (lf 139646433362016) (lf 141300197744825) (lf 141300197744825)) (node (lf 69826572574827) (lf 8707691939896383438856) (lf 69826572574827) (lf 69826572574827)) (node (lf 3506557) (lf 1153056757825585222) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1543577607) (lf 105557613084702) (lf 1543577607) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 85768350007324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098997070428668052) (lf 738675561106538518) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 14020088513050675347516) (lf 8781623034677966864398) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11745222791) (lf 100066497658934) (lf 11745222791) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 6443040798) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956932425629850) (lf 1130533261190987832) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490079) (lf 8707745998485074772004) (lf 3490079) (lf 3490079))) (node (node (lf 1677893641) (lf 819738698689265688) (lf 1677893641) (lf 1677893641)) (node (lf 2056371) (lf 864790089602433076) (lf 2056371) (lf 2056371)) (node (lf 7449944167) (lf 6051171642093026263048) (lf 7449944167) (lf 7449944167)) (node (lf 3539287) (lf 140753326932016) (lf 3539287) (lf 3539287))) (node (node (lf 15369412773) (lf 9298122867041077215256) (lf 15369412773) (lf 15369412773)) (node (lf 1613893) (lf 1130511267736879112) (lf 1613893) (lf 1613893)) (node (lf 62129722695729) (lf 1153030365385375752) (lf 62129722695729) (lf 62129722695729)) (lf 878296495538143256))) (node (node (node (lf 11208417415) (lf 138546787147806) (lf 11208417415) (lf 11208417415)) (node (lf 855780147877691534) (lf 1134992876326748188) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415303) (lf 882795697320525860) (lf 135804250415303) (lf 135804250415303)) (node (lf 115457101795695841518534718) (lf 9003074038853966594068) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 29138736029701) (lf 13086851144) (lf 29138736029701) (lf 29138736029701)) (node (lf 135802102669463) (lf 138546787516446) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376054815) (lf 1098986071620747332) (lf 6376054815) (lf 6376054815)) (node (lf 3457325) (lf 972868784883105830) (lf 3457325) (lf 3457325))) (node (node (lf 972878684850667668) (lf 774702705234247704) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559213) (lf 100063074910262) (lf 12953559213) (lf 12953559213)) (node (lf 16040911015) (lf 8707529810309797806088) (lf 16040911015) (lf 16040911015)) (node (lf 3342691) (lf 9076897063737167347768) (lf 3342691) (lf 3342691))) (node (node (lf 100617059360903) (lf 85768349663260) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 698140415009931276) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980549875) (lf 828739301008605196) (lf 16980549875) (lf 16980549875)) (lf 83569326710808)))) (node (node (node (node (lf 1204363) (lf 864776894858919964) (lf 1204363) (lf 1204363)) (node (lf 7181033515) (lf 7895990175650529263644) (lf 7181033515) (lf 7181033515)) (node (lf 12249124504285601103884) (lf 85221681004558) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1144050111280234678) (lf 7231799294908138962958) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 13624254603) (lf 107213927219244) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 95665028186142) (lf 16308953267) (lf 16308953267)) (node (lf 6510288921) (lf 140754334040102) (lf 6510288921) (lf 6510288921)) (node (lf 3293443) (lf 9076680872263355498518) (lf 3293443) (lf 3293443))) (node (node (lf 30238650343447) (lf 7516979267) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639157) (lf 9298023798844391161900) (lf 12416639157) (lf 12416639157)) (node (lf 1892515) (lf 1130533263338471512) (lf 1892515) (lf 1892515)) (node (lf 3522875) (lf 972878680487821360) (lf 3522875) (lf 3522875))) (node (node (lf 86441664369572064459407374) (lf 7084369463003828371480) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 138546787221576) (lf 12953575607) (lf 12953575607)) (node (lf 62129722466349) (lf 828737101985349640) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408249) (lf 1153052359644790852) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000343173) (lf 1144021518205829148) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238057828838834188) (lf 819740901605031964) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134419) (lf 882790749048438804) (lf 14430134419) (lf 14430134419)) (node (lf 1693418338057388088) (lf 7305793436785970806798) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 774704907278172292) (lf 107214061568046) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593222676) (lf 100063074762782) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1810643) (lf 135247849455643) (lf 1810643) (lf 1810643)) (node (lf 3162383) (lf 972867685371478052) (lf 3162383) (lf 3162383))) (node (node (lf 963870386017198214) (lf 6715317487938654404632) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 94905178124558540946620442) (lf 864786790799114286) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6778560549) (lf 1130538762238869612) (lf 6778560549) (lf 6778560549)) (node (lf 3227975) (lf 1071965570347876400) (lf 3227975) (lf 3227975))) (node (node (lf 1466531) (lf 963853888912949272) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 698136016694919176) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13503521126143666995246) (lf 8560172030501967134728) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3408255) (lf 9003074085033454960744) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2617368583) (lf 10939367454) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060971) (lf 963856087936237596) (lf 61026184060971) (lf 61026184060971)) (node (lf 65426915254343) (lf 1130511268676403222) (lf 65426915254343) (lf 65426915254343)) (node (lf 141304224719085) (lf 1153051256509267982) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1155209) (lf 1144014371850010678) (lf 1155209) (lf 1155209)) (node (lf 31339772796967) (lf 117653516156958) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321693) (lf 140754334187576) (lf 6510321693) (lf 6510321693)) (node (lf 3260709) (lf 8707755005684329529380) (lf 3260709) (lf 3260709))) (node (node (lf 48929945329673) (lf 963853888912605208) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548349) (lf 98963563282484) (lf 1548349) (lf 1548349)) (node (lf 7986864231) (lf 7305550239107557474312) (lf 7986864231) (lf 7986864231)) (node (lf 3490139) (lf 140753863868464) (lf 3490139) (lf 3490139))) (node (node (lf 30239724199943) (lf 1143997876692320280) (lf 30239724199943) (lf 30239724199943)) (node (lf 11953940559313576148996) (lf 1130522262853320712) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1657386792662138928) (lf 8707908112678497615880) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 810731500307120152))) (node (node (node (lf 1122313) (lf 139651063988254) (lf 1122313) (lf 1122313)) (node (lf 1071961176664227982) (lf 819749693805658142) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211661586583) (lf 1044925283906158628) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099734106334) (lf 738672805482364950) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99516071190675) (lf 13087146056) (lf 99516071190675) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 7084333445201925619756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2089183) (lf 972886381565771846) (lf 2089183) (lf 2089183)) (node (lf 3178801) (lf 1153022670817132582) (lf 3178801) (lf 3178801))) (node (node (lf 237595) (lf 6641611576436974796824) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 100063075106870) (lf 12685058205) (lf 12685058205)) (node (lf 9076870068535266164902) (lf 8781325793804024987656) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342697) (lf 8560181070686570725444) (lf 3342697) (lf 3342697))) (node (node (lf 15637733541) (lf 6420241642551826022428) (lf 15637733541) (lf 15637733541)) (node (lf 57729259986953) (lf 828747552983023628) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980549813) (lf 140746883989516) (lf 16980549813) (lf 16980549813)) (lf 1134990677303123992))))) (node (node (node (node (node (lf 90119) (lf 85766403506204) (lf 90119) (lf 90119)) (node (lf 15637880997) (lf 774704902915325980) (lf 15637880997) (lf 15637880997)) (node (lf 12101532535098123534404) (lf 1130522263121756172) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 8523800631) (lf 7969885229540465754124) (lf 8523800631) (lf 8523800631))) (node (node (lf 1188989885655097350) (lf 810742501865848876) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 62126769446957) (lf 94564442800158) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061571222) (lf 882796796832153638) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304359002305) (lf 8781397859094644441110) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 99516339658901) (lf 13087014988) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 810742496027377708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 827459) (lf 1130533262130511942) (lf 827459) (lf 827459)) (node (lf 3391797) (lf 9076680881059448520742) (lf 3391797) (lf 3391797))) (node (node (lf 1269907) (lf 783709904489005080) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 105559559307328) (lf 1564735) (lf 1564735)) (node (lf 15638249700) (lf 7305649318299359805448) (lf 15638249700) (lf 15638249700)) (node (lf 3244399) (lf 8560262135479863541828) (lf 3244399) (lf 3244399)))) (node (node (node (lf 7158066364012550996100) (lf 963856087936163868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 7084360458003596869660) (lf 15772016811) (lf 15772016811)) (node (lf 1958087) (lf 1130531059349127182) (lf 1958087) (lf 1958087)) (node (lf 7986913369) (lf 7231862345302922264590) (lf 7986913369) (lf 7986913369))) (node (node (lf 42334217674757) (lf 1144008874291871788) (lf 42334217674757) (lf 42334217674757)) (node (lf 64325255864371) (lf 98960878764062) (lf 64325255864371) (lf 64325255864371)) (node (lf 761939) (lf 108862053597232) (lf 761939) (lf 761939)) (node (lf 3514795) (lf 9076770944255903072278) (lf 3514795) (lf 3514795))) (node (node (lf 84023517438318590189256710) (lf 139646433230915) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526453) (lf 963864884700430380) (lf 12953526453) (lf 12953526453)) (node (lf 1990819) (lf 1062977065811017832) (lf 1990819) (lf 1990819)) (node (lf 3473729) (lf 140749836845104) (lf 3473729) (lf 3473729))) (node (node (lf 6509813785) (lf 819738702581776408) (lf 6509813785) (lf 6509813785)) (node (lf 17114325167) (lf 139646433361992) (lf 17114325167) (lf 17114325167)) (node (lf 138554371817700) (lf 1062924286098276360) (lf 138554371817700) (lf 138554371817700)) (node (lf 3187075) (lf 8707908146763358076998) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 95662008287262) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 7896071240443822080028) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443449541) (lf 1044920335634071572) (lf 16443449541) (lf 16443449541)) (node (lf 2072827) (lf 1153029266276384782) (lf 2072827) (lf 2072827))) (node (node (lf 1215997190170861578) (lf 98966986031156) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 134702591025317) (lf 963875879145439262) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827019) (lf 1130511270958104632) (lf 1827019) (lf 1827019)) (node (lf 3162391) (lf 1107975676205858852) (lf 3162391) (lf 3162391))) (node (node (lf 31337759301653) (lf 702645111196188696) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056381) (lf 95663954690094) (lf 2056381) (lf 2056381)) (node (lf 16443613413) (lf 140754334629998) (lf 16443613413) (lf 16443613413)) (node (lf 3391821) (lf 1071975465952673840) (lf 3391821) (lf 3391821))) (node (node (lf 10773348923200854310916) (lf 963853888912982040) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 581699) (lf 1130493675550572552) (lf 581699) (lf 581699)) (node (lf 140203773452463) (lf 1153029265873731592) (lf 140203773452463) (lf 140203773452463)) (node (lf 702645109250031640) (lf 1153052362329145452) (lf 702645109250031640) (lf 702645109250031640)))) (node (node (node (lf 9597689991) (lf 10939531294) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810471) (lf 963856088607408156) (lf 61026049810471) (lf 61026049810471)) (node (lf 103366625961301253300994070) (lf 1062934734277804054) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9445872513899808129212) (lf 1153011674492731412) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14161191059) (lf 105559559241763) (lf 14161191059) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 117654187327518) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810589) (lf 972885279906660420) (lf 1810589) (lf 1810589)) (node (lf 3227943) (lf 9003074047650059616292) (lf 3227943) (lf 3227943))) (node (node (lf 101715094462613) (lf 6420241640352802766872) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094074925) (lf 1144013269855109172) (lf 4094074925) (lf 4094074925)) (node (lf 6912794663) (lf 9076437670186895654920) (lf 6912794663) (lf 6912794663)) (node (lf 3473761) (lf 1153030368606601272) (lf 3473761) (lf 3473761))) (node (node (lf 10847144912192639614982) (lf 783712100156686364) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736542807803314182) (lf 1130534357481406472) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577880275) (lf 1153051256106614792) (lf 16577880275) (lf 16577880275)) (lf 878307490654584856)))) (node (node (node (node (lf 1204357) (lf 783715955829489692) (lf 1204357) (lf 1204357)) (node (lf 127555698213028) (lf 9297933718055750565916) (lf 127555698213028) (lf 127555698213028)) (node (lf 1663115) (lf 1098963530625744908) (lf 1663115) (lf 1663115)) (node (lf 140204310421719) (lf 9076842996352382992396) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10268778631) (lf 878307491996762156) (lf 10268778631) (lf 10268778631)) (node (lf 1369155863667154988) (lf 810743593928343582) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1777753) (lf 1130522264866586662) (lf 1777753) (lf 1777753)) (node (lf 141304291885248) (lf 972859988790083606) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 12147957909) (lf 139651063988300) (lf 12147957909) (lf 12147957909)) (node (lf 3825655861) (lf 9371756731943835041836) (lf 3825655861) (lf 3825655861)) (node (lf 1925349) (lf 1130537660177088582) (lf 1925349) (lf 1925349)) (node (lf 3424567) (lf 8781623047872106397734) (lf 3424567) (lf 3424567))) (node (node (lf 85837127663780156267462668) (lf 7084360455804573614104) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523358271) (lf 1135012667535753280) (lf 8523358271) (lf 8523358271)) (node (lf 15906726059) (lf 9002749773083725561864) (lf 15906726059) (lf 15906726059)) (node (lf 3408241) (lf 8781695121958818873412) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2483101701) (lf 89620667564060) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 810733702350274588) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040681671) (lf 1098963530759962638) (lf 16040681671) (lf 16040681671)) (node (lf 7986683961) (lf 7231871352502177021966) (lf 7986683961) (lf 7986683961))) (node (node (lf 10537246859) (lf 107214061240366) (lf 10537246859) (lf 10537246859)) (node (lf 64325255864357) (lf 1135006070465789982) (lf 64325255864357) (lf 64325255864357)) (node (lf 1007711) (lf 127553751547952) (lf 1007711) (lf 1007711)) (node (lf 3227913) (lf 9076861016248450646038) (lf 3227913) (lf 3227913))) (node (node (lf 100615582834823) (lf 139648916504688) (lf 100615582834823) (lf 100615582834823)) (node (lf 864792845495992472) (lf 7084360467899201519662) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 7852597349) (lf 1099005862830047336) (lf 7852597349) (lf 7852597349)) (node (lf 3178821) (lf 1062957271447273520) (lf 3178821) (lf 3178821))) (node (node (lf 6510092317) (lf 864774696439644184) (lf 6510092317) (lf 6510092317)) (node (lf 4362575921) (lf 117655261151318) (lf 4362575921) (lf 4362575921)) (node (lf 1135037413930598572) (lf 140746615554056) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3416479) (lf 9003074066341757288518) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7231862348606289805445) (lf 100066497314846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062952877763674276) (lf 9371810766343270563868) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1098999269854691524) (lf 1130537656821645332) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2072701) (lf 1153030365788028942) (lf 2072701) (lf 2072701))) (node (node (lf 11745222791) (lf 1135006073083625524) (lf 11745222791) (lf 11745222791)) (node (lf 6936804533563976614036) (lf 1144019866924613662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056403) (lf 1044936279022436408) (lf 2056403) (lf 2056403)) (node (lf 3490077) (lf 1153022670682914852) (lf 3490077) (lf 3490077))) (node (node (lf 5972893719) (lf 774702701744472088) (lf 5972893719) (lf 5972893719)) (node (lf 2056383) (lf 1135002771931267118) (lf 2056383) (lf 2056383)) (node (lf 16443547813) (lf 630578717843881992) (lf 16443547813) (lf 16443547813)) (node (lf 3408215) (lf 140753058463792) (lf 3408215) (lf 3408215))) (node (node (lf 11611185285) (lf 1143997876692156440) (lf 11611185285) (lf 11611185285)) (node (lf 1630403) (lf 137997836484616) (lf 1630403) (lf 1630403)) (node (lf 62129856946281) (lf 8781541966586139164680) (lf 62129856946281) (lf 62129856946281)) (node (lf 107212584501272) (lf 1153056760509939822) (lf 107212584501272) (lf 107212584501272)))) (node (node (node (lf 10134610055) (lf 7516741662) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122169894) (lf 85769423945756) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311441748119) (lf 747687708499165220) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884496544902529086) (lf 8781478922788425629716) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 29138736029715) (lf 107215269527616) (lf 29138736029715) (lf 29138736029715)) (node (lf 93696104730989123407757334) (lf 7516979230) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8523620447) (lf 1062957274601717828) (lf 8523620447) (lf 8523620447)) (node (lf 3375405) (lf 1153055656032239652) (lf 3375405) (lf 3375405))) (node (node (lf 119309428007061) (lf 774702703623634968) (lf 119309428007061) (lf 119309428007061)) (node (lf 8389107757) (lf 9298023804341949300790) (lf 8389107757) (lf 8389107757)) (node (lf 15638257831) (lf 7231790284410349322248) (lf 15638257831) (lf 15638257831)) (node (lf 3162467) (lf 9076861034940148318264) (lf 3162467) (lf 3162467))) (node (node (lf 12282290311) (lf 85766739050524) (lf 12282290311) (lf 12282290311)) (node (lf 14430036103) (lf 140754333794312) (lf 14430036103) (lf 14430036103)) (node (lf 7852679221) (lf 6789140486433576091660) (lf 7852679221) (lf 7852679221)) (lf 107212584878104)))) (node (node (node (node (lf 1204359) (lf 819744752848519196) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 7084333436405832597532) (lf 1400875) (lf 1400875)) (node (lf 12249124496039062568972) (lf 698140415144149006) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140204310192311) (lf 7231790287708884205582) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1253513) (lf 963864884029186092) (lf 1253513) (lf 1253513)) (node (lf 12148170899) (lf 95662612267038) (lf 12148170899) (lf 12148170899)) (node (lf 5973401673) (lf 1071947981182058534) (lf 5973401673) (lf 5973401673)) (node (lf 3187075) (lf 7969822184643240591382) (lf 3187075) (lf 3187075))) (node (node (lf 12147925125) (lf 1135024762163740739) (lf 12147925125) (lf 12147925125)) (node (lf 3825639449) (lf 864785691287486508) (lf 3825639449) (lf 3825639449)) (node (lf 1925351) (lf 1044953871208480856) (lf 1925351) (lf 1925351)) (node (lf 3391803) (lf 1153052357631524902) (lf 3391803) (lf 3391803))) (node (node (lf 990895282651873420) (lf 810731503327019032) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228243487) (lf 1135012667535917120) (lf 4228243487) (lf 4228243487)) (node (lf 1941613) (lf 7305658325498614562824) (lf 1941613) (lf 1941613)) (node (lf 3506545) (lf 9076861041537218084932) (lf 3506545) (lf 3506545)))) (node (node (node (lf 2483200005) (lf 1135014318951071772) (lf 2483200005) (lf 2483200005)) (node (lf 59926403915789) (lf 819740898920677404) (lf 59926403915789) (lf 59926403915789)) (node (lf 1990867) (lf 1130485979774369812) (lf 1990867) (lf 1990867)) (node (lf 1693418338862825560) (lf 972855590743572494) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 11610988677) (lf 95663954616366) (lf 11610988677) (lf 11610988677)) (node (lf 93091568025198314593337364) (lf 100060658843678) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 614427) (lf 129750627352624) (lf 614427) (lf 614427)) (node (lf 3195149) (lf 828752495148138532) (lf 3195149) (lf 3195149))) (node (node (lf 819738705199775878) (lf 6346382606463792283672) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 516139) (lf 7896026214343152943150) (lf 516139) (lf 516139)) (node (lf 7315693605) (lf 1071986464089030764) (lf 7315693605) (lf 7315693605)) (node (lf 3342661) (lf 972886377069330480) (lf 3342661) (lf 3342661))) (node (node (lf 1351843) (lf 9298023787849274884120) (lf 1351843) (lf 1351843)) (node (lf 141300197728441) (lf 1144052852273938528) (lf 141300197728441) (lf 141300197728441)) (node (lf 69826572574823) (lf 1153022668803866632) (lf 69826572574823) (lf 69826572574823)) (node (lf 3539325) (lf 8707908156658962727000) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2617319431) (lf 107215269134366) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763625100) (lf 85769423749148) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098999269451923604) (lf 85222217875478) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 14020088513050675216444) (lf 8707908115977032499214) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 9597722761) (lf 100062001127478) (lf 9597722761) (lf 9597722761)) (node (lf 9002857884217955877012) (lf 7516782622) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810525) (lf 1071957876786708536) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 8781532974780047196196) (lf 3178789) (lf 3178789))) (node (node (lf 3825410069) (lf 864774695634059288) (lf 3825410069) (lf 3825410069)) (node (lf 1400987) (lf 864790090944610356) (lf 1400987) (lf 1400987)) (node (lf 7986815079) (lf 6124958618387998687240) (lf 7986815079) (lf 7986815079)) (node (lf 3359067) (lf 1108016358136594480) (lf 3359067) (lf 3359067))) (node (node (lf 125906229502117) (lf 9371909843336049639448) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530505183301) (lf 891797947497889800) (lf 55530505183301) (lf 55530505183301)) (node (lf 1657386792662171752) (lf 8560262102494514708488) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 783715955561054232))) (node (node (node (lf 13355901063) (lf 138551552344094) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260774) (lf 1144000075715706908) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441649815) (lf 891802896575283236) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358953199) (lf 9076861015148939018260) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10182728842672787832836) (lf 10939531336) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968418983) (lf 139646433361950) (lf 135801968418983) (lf 135801968418983)) (node (lf 8523603999) (lf 1130537660042870852) (lf 8523603999) (lf 8523603999)) (node (lf 3506477) (lf 1098969576328527910) (lf 3506477) (lf 3506477))) (node (node (lf 972878684850667656) (lf 774702706307989528) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559197) (lf 1144014369366540342) (lf 12953559197) (lf 12953559197)) (node (lf 16577781959) (lf 8781316786604770230280) (lf 16577781959) (lf 16577781959)) (node (lf 3178857) (lf 1153055657374416952) (lf 3178857) (lf 3178857))) (node (node (lf 8486322024707295297670) (lf 85769423405084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 738675560435449868) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104664576181) (lf 891789696731316236) (lf 139104664576181) (lf 139104664576181)) (lf 107212585041944)))) (node (node (node (node (lf 1335435) (lf 878307490923020316) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 783712103512260636) (lf 11745468587) (lf 11745468587)) (node (lf 1663175) (lf 882790748645785614) (lf 1663175) (lf 1663175)) (node (lf 1112522164304265398) (lf 7305586271203111387150) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13624500363) (lf 94568939651116) (lf 13624500363) (lf 13624500363)) (node (lf 16308920467) (lf 1135002771930857502) (lf 16308920467) (lf 16308920467)) (node (lf 5973286937) (lf 101165472088112) (lf 5973286937) (lf 5973286937)) (node (lf 3350935) (lf 7969885235038023893014) (lf 3350935) (lf 3350935))) (node (node (lf 47830836387863) (lf 13087146080) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107974297) (lf 94563100852268) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990891) (lf 1130534362850115672) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 1062950674377408560) (lf 3350935) (lf 3350935))) (node (node (lf 2080612377) (lf 819738699897421848) (lf 2080612377) (lf 2080612377)) (node (lf 12953575599) (lf 117654187327560) (lf 12953575599) (lf 12953575599)) (node (lf 68726792233005) (lf 882780298319101960) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424633) (lf 8560262136579375169606) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074084997) (lf 94568939094046) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307602444) (lf 9297978754052024352796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564352149) (lf 1130511268542185492) (lf 14564352149) (lf 14564352149)) (node (lf 1693417238545760312) (lf 7969876223440722624526) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1171471) (lf 1135002774548742190) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 1135007169977434142) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810635) (lf 135250333057072) (lf 1810635) (lf 1810635)) (node (lf 3244303) (lf 1044925280483147812) (lf 3244303) (lf 3244303))) (node (node (lf 963870385950048390) (lf 7084252369413516525592) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564861) (lf 864786792409727022) (lf 1564861) (lf 1564861)) (node (lf 15906709733) (lf 140753326931995) (lf 15906709733) (lf 15906709733)) (node (lf 3293511) (lf 1098987168514752560) (lf 3293511) (lf 3293511))) (node (node (lf 1351717) (lf 83569326751768) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 698139315229851656) (lf 140750441922748) (lf 140750441922748)) (node (lf 17114718443) (lf 8707745983091911983112) (lf 17114718443) (lf 17114718443)) (node (lf 3441023) (lf 9076861061328427384936) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4764852231) (lf 5100822558) (lf 4764852231) (lf 4764852231)) (node (lf 26941189316623) (lf 85768350040092) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106488855) (lf 891797948437413910) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304224719069) (lf 1153052356020912142) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 9530605704) (lf 107215269199936) (lf 9530605704) (lf 9530605704)) (node (lf 31339772698647) (lf 6443073566) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369933) (lf 891820488761327684) (lf 8389369933) (lf 8389369933)) (node (lf 3309861) (lf 8781541981979301953572) (lf 3309861) (lf 3309861))) (node (node (lf 3825410057) (lf 83569326407704) (lf 3825410057) (lf 3825410057)) (node (lf 4362575925) (lf 98962489573428) (lf 4362575925) (lf 4362575925)) (node (lf 7449927751) (lf 7969633025762309292040) (lf 7449927751) (lf 7449927751)) (node (lf 3318163) (lf 140753998102576) (lf 3318163) (lf 3318163))) (node (node (lf 56628540203047) (lf 1134990677303492632) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940561512599404548) (lf 1044920334828765192) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1657386792527921200) (lf 8781695088973470040072) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 819744752580083736))) (node (node (node (lf 40133852209159) (lf 783720896249823267) (lf 40133852209159) (lf 40133852209159)) (node (lf 8781505959233624260750) (lf 864785690750451742) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653068487) (lf 1062939682415673380) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445881521099734106302) (lf 7231862349700968775702) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10268876947) (lf 139648916504648) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 783720899605282860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338137) (lf 1130522267014070342) (lf 6510338137) (lf 6510338137)) (node (lf 3211569) (lf 7305793449980110340134) (lf 3211569) (lf 3211569))) (node (node (lf 253979) (lf 7084333434206809341976) (lf 253979) (lf 253979)) (node (lf 16980091061) (lf 1135007169977778230) (lf 16980091061) (lf 16980091061)) (node (lf 1908841) (lf 9076473698983914684424) (lf 1908841) (lf 1908841)) (node (lf 3457387) (lf 8707755023276515573828) (lf 3457387) (lf 3457387))) (node (node (lf 12416508041) (lf 6641602571436743295004) (lf 12416508041) (lf 12416508041)) (node (lf 57730333745221) (lf 882790748511567884) (lf 57730333745221) (lf 57730333745221)) (node (lf 1135041812513980596) (lf 8707691942095406694412) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 1135014318682636312))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212852936732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637717129) (lf 7895981168451274506268) (lf 15637717129) (lf 15637717129)) (node (lf 1663051) (lf 1044920335097200652) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 8707754992490189996044) (lf 7986667575) (lf 7986667575))) (node (node (lf 1188989885655097348) (lf 810742495423397932) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1369129474381430828) (lf 94565516541982) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 9076770979996205891734) (lf 1130511269750145062) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249059068) (lf 828744798566744086) (lf 17249059068) (lf 17249059068))) (node (node (lf 10537345173) (lf 13087146060) (lf 10537345173) (lf 10537345173)) (node (lf 1515577) (lf 7896017206044386557996) (lf 1515577) (lf 1515577)) (node (lf 843843) (lf 1071965573368102982) (lf 843843) (lf 843843)) (node (lf 3424565) (lf 1153029267886997542) (lf 3424565) (lf 3424565))) (node (node (lf 1269899) (lf 783709905562746904) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 1135012667535720512) (lf 4362592311) (lf 4362592311)) (node (lf 7449976939) (lf 7969732104954111623176) (lf 7449976939) (lf 7449976939)) (node (lf 3285391) (lf 8707836088069808390212) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 89620667432988) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 810733699665920028) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630351) (lf 1062934733740933134) (lf 1630351) (lf 1630351)) (node (lf 7986913337) (lf 7305649321597894688782) (lf 7986913337) (lf 7986913337))) (node (node (lf 42334217805837) (lf 1144021519279570988) (lf 42334217805837) (lf 42334217805837)) (node (lf 29140480991253) (lf 98961147199518) (lf 29140480991253) (lf 29140480991253)) (node (lf 761931) (lf 138001997414448) (lf 761931) (lf 761931)) (node (lf 3547567) (lf 1153040261929697302) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546404981246148614) (lf 139651063988320) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288703129) (lf 94565516967980) (lf 106115288703129) (lf 106115288703129)) (node (lf 8929278100447367282850) (lf 1130533264412213352) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506497) (lf 891820483057057840) (lf 3506497) (lf 3506497))) (node (node (lf 6510092319) (lf 9297978751853001097240) (lf 6510092319) (lf 6510092319)) (node (lf 1581121) (lf 7516979276) (lf 1581121) (lf 1581121)) (node (lf 1135037413930598572) (lf 1071931485487235080) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3219847) (lf 8781695123058330501190) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 107214061027358) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884133) (lf 864776896805077020) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564237461) (lf 1130531059751780372) (lf 14564237461) (lf 14564237461)) (node (lf 2089211) (lf 7969885230639977381902) (lf 2089211) (lf 2089211))) (node (node (lf 1215997190170861574) (lf 98962489499700) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 134702591025301) (lf 105559559241758) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056415) (lf 891813891691561016) (lf 2056415) (lf 2056415)) (node (lf 3277079) (lf 140748494602276) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346069) (lf 702645112269930520) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564851) (lf 95665028431918) (lf 1564851) (lf 1564851)) (node (lf 15906676933) (lf 1130538762775740532) (lf 15906676933) (lf 15906676933)) (node (lf 3457357) (lf 1108004263508508720) (lf 3457357) (lf 3457357))) (node (node (lf 10773348927598900822020) (lf 83569326784536) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 614467) (lf 747682759421771784) (lf 614467) (lf 614467)) (node (lf 16040911023) (lf 7969885227341442498568) (lf 16040911023) (lf 16040911023)) (node (lf 878287699444989976) (lf 9076897092324469669996) (lf 878287699444989976) (lf 878287699444989976)))) (node (node (node (lf 10134560903) (lf 6442999838) (lf 10134560903) (lf 10134560903)) (node (lf 34637770711055) (lf 963856089681149980) (lf 34637770711055) (lf 34637770711055)) (node (lf 103367511432038939215151126) (lf 1130537656955863062) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9335178535360133824700) (lf 882786895388868628) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7748434236364146507923) (lf 105564055797824) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 117655261069342) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353181) (lf 1130522266879852612) (lf 16980353181) (lf 16980353181)) (node (lf 3260711) (lf 9076861023945032040484) (lf 3260711) (lf 3260711))) (node (node (lf 101715094462601) (lf 6641602569237720039448) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074909) (lf 864791188845625398) (lf 4094074909) (lf 4094074909)) (node (lf 16040927463) (lf 5534689829625983565832) (lf 16040927463) (lf 16040927463)) (node (lf 3490145) (lf 8560262128882793775160) (lf 3490145) (lf 3490145))) (node (node (lf 12282355879) (lf 810733698323562524) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821732469624815622) (lf 1098963530357309448) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577880243) (lf 9003083039456151584776) (lf 16577880243) (lf 16577880243)) (lf 89620398800920)))) (node (node (node (node (lf 1335429) (lf 878297595318222876) (lf 1335429) (lf 1335429)) (node (lf 127554490237064) (lf 9371720694350722990108) (lf 127554490237064) (lf 127554490237064)) (node (lf 59928551661581) (lf 1107970729880502284) (lf 59928551661581) (lf 59928551661581)) (node (lf 140204310421687) (lf 9076861010750892507148) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10268778629) (lf 107213927022636) (lf 10268778629) (lf 10268778629)) (node (lf 1466419) (lf 819750793317302302) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1044926383417786406) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249059008) (lf 1071939182068629526) (lf 17249059008) (lf 17249059008))) (node (node (lf 99516339626117) (lf 117654187327555) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543159) (lf 7084369473998944649260) (lf 4362543159) (lf 4362543159)) (node (lf 1990885) (lf 1107994370387132486) (lf 1990885) (lf 1990885)) (node (lf 3506487) (lf 8781713119864653971494) (lf 3506487) (lf 3506487))) (node (node (lf 846763051944411276) (lf 810731500642664472) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309039) (lf 963875879816708160) (lf 4228309039) (lf 4228309039)) (node (lf 16040943819) (lf 1153011673687425032) (lf 16040943819) (lf 16040943819)) (node (lf 3441009) (lf 9076843027138708570180) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4630585349) (lf 107212853608476) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 9297969746852769595420) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040648847) (lf 1130537656418992142) (lf 16040648847) (lf 16040648847)) (node (lf 7852597337) (lf 7969741115451901263886) (lf 7852597337) (lf 7852597337))) (node (node (lf 11610988683) (lf 95662612267043) (lf 11610988683) (lf 11610988683)) (node (lf 64324987297813) (lf 1144013269854748702) (lf 64324987297813) (lf 64324987297813)) (node (lf 778267) (lf 138004279394352) (lf 778267) (lf 778267)) (node (lf 3293449) (lf 1153051257046138902) (lf 3293449) (lf 3293449))) (node (node (lf 118207768879239) (lf 1144052854756982908) (lf 118207768879239) (lf 118207768879239)) (node (lf 516157) (lf 810743595539005486) (lf 516157) (lf 516157)) (node (lf 7047258181) (lf 1108013062084804712) (lf 7047258181) (lf 7047258181)) (node (lf 3195205) (lf 1098986069003108400) (lf 3195205) (lf 3195205))) (node (node (lf 6510092313) (lf 7896071238244798824472) (lf 6510092313) (lf 6510092313)) (node (lf 4362543153) (lf 1144031961552781398) (lf 4362543153) (lf 4362543153)) (node (lf 138554371768492) (lf 7231952413996934955016) (lf 138554371768492) (lf 138554371768492)) (node (lf 3441021) (lf 9076861042636729712710) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1105927) (lf 100060054863902) (lf 1105927) (lf 1105927)) (node (lf 1062944631225090188) (lf 85767007830044) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990910679371776148) (lf 1130538756333289492) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 68727329366109) (lf 8560262105793049591822) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1171591) (lf 1144013272338382900) (lf 1171591) (lf 1171591)) (node (lf 9002857885867424759972) (lf 5100863518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728667) (lf 1130531062167699512) (lf 1728667) (lf 1728667)) (node (lf 3359007) (lf 7305793448880598712356) (lf 3359007) (lf 3359007))) (node (node (lf 31337759301641) (lf 783709901133430808) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466539) (lf 1144009971320225838) (lf 1466539) (lf 1466539)) (node (lf 15369543845) (lf 5460875831733246869512) (lf 15369543845) (lf 15369543845)) (node (lf 3424599) (lf 1099008059235991600) (lf 3424599) (lf 3424599))) (node (node (lf 15369347237) (lf 963853889584152600) (lf 15369347237) (lf 15369347237)) (node (lf 1663171) (lf 828747552714588168) (lf 1663171) (lf 1663171)) (node (lf 62129856946225) (lf 9002902895471056437256) (lf 62129856946225) (lf 62129856946225)) (lf 774708756306296856))) (node (node (node (lf 11208351879) (lf 13087146014) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 1134992876326617116) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122610110881991) (lf 90170355744804) (lf 122610110881991) (lf 122610110881991)) (node (lf 14093884496544902398014) (lf 8707754996888236507156) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 29139004465171) (lf 1135012667535679552) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107859607) (lf 138546787385374) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338079) (lf 1071964473856475204) (lf 6510338079) (lf 6510338079)) (node (lf 3391789) (lf 828753594659766310) (lf 3391789) (lf 3391789))) (node (node (lf 828746454143238280) (lf 774702703892070424) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389107741) (lf 963870381587365942) (lf 8389107741) (lf 8389107741)) (node (lf 16577847527) (lf 7305577260705321746440) (lf 16577847527) (lf 16577847527)) (node (lf 3195235) (lf 1153051259327840312) (lf 3195235) (lf 3195235))) (node (node (lf 15503646887) (lf 85767007485980) (lf 15503646887) (lf 15503646887)) (node (lf 1035945575395639430) (lf 698136016963354636) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389566517) (lf 7305649320498383061004) (lf 8389566517) (lf 8389566517)) (lf 963853888912908312)))) (node (node (node (node (lf 1335431) (lf 819740898585133084) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 783712101901647900) (lf 3154485291) (lf 3154485291)) (node (lf 12249124504285601153036) (lf 738675560569667598) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1144050111280365782) (lf 6124994650483552600078) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1006739467) (lf 94568939520044) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 963865983540641822) (lf 16308936883) (lf 16308936883)) (node (lf 5973401625) (lf 1098969578946330662) (lf 5973401625) (lf 5973401625)) (node (lf 3195139) (lf 7969876227838769135638) (lf 3195139) (lf 3195139))) (node (node (lf 6641530511650192507012) (lf 1144031961552699459) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543129) (lf 864785691555921964) (lf 4362543129) (lf 4362543129)) (node (lf 1990887) (lf 1130531064315183192) (lf 1990887) (lf 1990887)) (node (lf 3440955) (lf 9076897053841562697766) (lf 3440955) (lf 3440955))) (node (node (lf 8117414155484147122316) (lf 9297969744653746339864) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341871) (lf 1144019866924875840) (lf 8523341871) (lf 8523341871)) (node (lf 68727060930637) (lf 8707610875103090622472) (lf 68727060930637) (lf 68727060930637)) (node (lf 3252619) (lf 1153051260133146692) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 1144003926019784732) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238059478307651620) (lf 819740899189112860) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728659) (lf 738675560972320788) (lf 1728659) (lf 1728659)) (node (lf 1693418338862825528) (lf 140747018207246) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 11611119757) (lf 107214061436974) (lf 11611119757) (lf 11611119757)) (node (lf 93091568007182266614972436) (lf 963870381587218462) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 104576584825608356753915930) (lf 130852286480432) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3244301) (lf 882795691481890852) (lf 3244301) (lf 3244301))) (node (node (lf 963853893275631750) (lf 6420169582758764707864) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 516123) (lf 819750796135940142) (lf 516123) (lf 516123)) (node (lf 7852564549) (lf 1099008061853302892) (lf 7852564549) (lf 7852564549)) (node (lf 3162439) (lf 1044943972181000240) (lf 3162439) (lf 3162439))) (node (node (lf 1368227) (lf 9371810764144247308312) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 130852286586990) (lf 106115624304824) (lf 106115624304824)) (node (lf 69826572574767) (lf 7305793433487435923464) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359103) (lf 9076861052532334362712) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4764803079) (lf 4832124958) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 1134992876326420508) (lf 1433647) (lf 1433647)) (node (lf 1098999269854576788) (lf 82471626866710) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 14020088513050138345532) (lf 8781713106670514438158) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1171597) (lf 107214598307894) (lf 1171597) (lf 1171597)) (node (lf 9002857885867424645268) (lf 138546787188766) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321741) (lf 1130537659237564472) (lf 6510321741) (lf 6510321741)) (node (lf 3195173) (lf 1153029267752779812) (lf 3195173) (lf 3195173))) (node (node (lf 5972893717) (lf 83567715794968) (lf 5972893717) (lf 5972893717)) (node (lf 2056363) (lf 9298023803242437673012) (lf 2056363) (lf 2056363)) (node (lf 7047274567) (lf 639585917098639368) (lf 7047274567) (lf 7047274567)) (node (lf 3391835) (lf 140753461166128) (lf 3391835) (lf 3391835))) (node (node (lf 8412526040113556504708) (lf 83570400690200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336097181701) (lf 1130512367248523272) (lf 42336097181701) (lf 42336097181701)) (node (lf 13577312605488510992432) (lf 8707836055084459556872) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 878297595049787416))) (node (node (node (lf 13356032135) (lf 139648916504606) (lf 13356032135) (lf 13356032135)) (node (lf 1071952929991475342) (lf 783720896249823262) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804250415255) (lf 1130512369127571492) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358953151) (lf 1153051256911921172) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10182836929063844724740) (lf 6443040835) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802505322663) (lf 1144052852273938462) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827031) (lf 1130538759554515012) (lf 1827031) (lf 1827031)) (node (lf 3359023) (lf 1107976775717486630) (lf 3359023) (lf 3359023))) (node (node (lf 972878684850651272) (lf 9297933715856727310360) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 16980123837) (lf 100062001201206) (lf 16980123837) (lf 16980123837)) (node (lf 16577781927) (lf 7969669054559328321544) (lf 16577781927) (lf 16577781927)) (node (lf 3211625) (lf 1153056756886061112) (lf 3211625) (lf 3211625))) (node (node (lf 12416508069) (lf 1134992876326076444) (lf 12416508069) (lf 12416508069)) (node (lf 57730333745223) (lf 747682759690207244) (lf 57730333745223) (lf 57730333745223)) (node (lf 16980549861) (lf 1071933684510490636) (lf 16980549861) (lf 16980549861)) (lf 89620399128600)))) (node (node (node (node (lf 1597579) (lf 85766739353628) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 783712104586002460) (lf 11611234443) (lf 11611234443)) (node (lf 1958091) (lf 891797947900542990) (lf 1958091) (lf 1958091)) (node (lf 1144050110474928310) (lf 8707538820807587446798) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 7453250302387237781643) (lf 107213927350316) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 1144009971319816222) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564384921) (lf 101163324604464) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 8707754997987748134934) (lf 3416479) (lf 3416479))) (node (node (lf 47832447000599) (lf 138549404860512) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526455) (lf 94564443029548) (lf 12953526455) (lf 12953526455)) (node (lf 1925315) (lf 1130538760896692312) (lf 1925315) (lf 1925315)) (node (lf 3375425) (lf 1071957873766367280) (lf 3375425) (lf 3375425))) (node (node (lf 4362330141) (lf 819738700165857304) (lf 4362330141) (lf 4362330141)) (node (lf 17114341567) (lf 7516979272) (lf 17114341567) (lf 17114341567)) (node (lf 110016382146554406048989228) (lf 891787497708060680) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3449251) (lf 8707836089169320017990) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 94562496643102) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 9371765730346996776988) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832836805) (lf 891797948303196180) (lf 14832836805) (lf 14832836805)) (node (lf 1024123) (lf 8707745986390446866446) (lf 1024123) (lf 1024123))) (node (node (lf 9961448981879698046982) (lf 1144009973803499566) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702322573461) (lf 1144014369366392862) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056413) (lf 17181138992) (lf 2056413) (lf 2056413)) (node (lf 3293455) (lf 1062939679261065252) (lf 3293455) (lf 3293455))) (node (node (lf 1253401) (lf 702645109585575960) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 9298023799943902789678) (lf 1548467) (lf 1548467)) (node (lf 16443580645) (lf 140753327054956) (lf 16443580645) (lf 16443580645)) (node (lf 3342663) (lf 1107994367903711280) (lf 3342663) (lf 3342663))) (node (node (lf 29140078338053) (lf 83570400493592) (lf 29140078338053) (lf 29140078338053)) (node (lf 140750441922744) (lf 698140414741495816) (lf 140750441922744) (lf 140750441922744)) (node (lf 140203773485231) (lf 8781532959386884407304) (lf 140203773485231) (lf 140203773485231)) (node (lf 3473791) (lf 1153051262549065832) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2617434119) (lf 13086851102) (lf 2617434119) (lf 2617434119)) (node (lf 61026184060967) (lf 85769423781916) (lf 61026184060967) (lf 61026184060967)) (node (lf 65426915254295) (lf 1130512368188047382) (lf 65426915254295) (lf 65426915254295)) (node (lf 141304224653533) (lf 7969669061156398088212) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1543675923) (lf 105558217089088) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508519) (lf 7516815390) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241755165) (lf 1130512371275055172) (lf 6241755165) (lf 6241755165)) (node (lf 3326245) (lf 9002902910864219226148) (lf 3326245) (lf 3326245))) (node (node (lf 5972893705) (lf 83570400149528) (lf 5972893705) (lf 5972893705)) (node (lf 4362575917) (lf 963869282746941492) (lf 4362575917) (lf 4362575917)) (node (lf 7449927719) (lf 8707502788712033533960) (lf 7449927719) (lf 7449927719)) (node (lf 3375457) (lf 7305793459875714990136) (lf 3375457) (lf 3375457))) (node (node (lf 10846928735012479320070) (lf 1143997876692451352) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125357547602052) (lf 1130531058946473992) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990771) (lf 9076842994153359736840) (lf 1990771) (lf 1990771)) (lf 819738699561877528))) (node (node (node (lf 1188963496369373188) (lf 783720904101576748) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35737416622125) (lf 94562832187422) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804116066455) (lf 1071946881670430756) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099733975230) (lf 7969732112650693017622) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99516339626131) (lf 117653516156995) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 783720900679024684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457348696) (lf 1044943975603830854) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244337) (lf 7969876236634862157862) (lf 3244337) (lf 3244337))) (node (node (lf 221203) (lf 783709902878392344) (lf 221203) (lf 221203)) (node (lf 12684992669) (lf 1144014369366736950) (lf 12684992669) (lf 12684992669)) (node (lf 7584161893) (lf 6125057697579801018376) (lf 7584161893) (lf 7584161893)) (node (lf 3195245) (lf 8781541999571487998020) (lf 3195245) (lf 3195245))) (node (node (lf 15637880999) (lf 6715389547731715719196) (lf 15637880999) (lf 15637880999)) (node (lf 48933166948361) (lf 891797947766325260) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023543) (lf 7305793435686459179020) (lf 2023543) (lf 2023543)) (lf 1144003925751349272))))))
set_option maxRecDepth 524288 in
private def p31180 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44360b5910c85af0b8c23082d721f1443e0d9910e8f1316ec375871d0f111b8637087a50d5201fa891c199018d448627d90008e271ee4389833aa23f15ac09d50f7836643da88ec5e10c2d446e29e808487c70f141f1511985ba43e288bc39f1fb143ce03190f321f1115e3c380c288a7114c25d8456a1e743cc375511581920092889c56920a5444606186bd0e75443e0f1828b2123424437046c58f4a1b12882c3cb2209443623b82f3027143d687a8082810f06cc043459f8b0e167a885c0df024d44262b586dea20f146428d8024a1d743ac39e5105808a0f7a881c47909a5418e1e6856920c544062ae83e4a1ff015c1f250ad80ae43c217bc2f505ee0d623b7c7a70ede1422043c563215902162c585a8800302140008086a1f715948475095878643ea397d0950e5d43f601790e4a1f700bc1ed50f9836615940f250f784ba078a87ac6b121e71c7439f90a4a1e30f142b0845b07cd43be219848aa1db40d439c448989121baa875c75d0dd143a628e85ca88db11c423684d2a1cf097c0f150e5878614dc1ed44898e3a1cfc1f24487890e130c24450e3893e4192870c5e10a96149a86fc149010543762b0846107cd1abe3ae86ae860715d403583ee86030c041a38302824b01640cc8124a0eb06c483a50db80d615c423783ee8d8f06cc3635041836609740f180bf0f0f1b9435ec7970d791b9e006800902691b1e2ac805f03c905160d980df028a0b740f282d7824e1b9c3c386c6822b074408a82d385ae0cfc16945af820e139422845ab874a410209dc5410b0904e609d80150271038607081168a1b16bc28685aaa1b308e486bc7b10de71e4c37950d58a9e075a869c4e5032143462f085fca19f152c2fe50cd87420bea865c0e1026d3f8e13786411fc506560c181948ef71c743bd41c5836200c411a81c4832b13940ca461f89ee134a30dc61b0a2e187a844c291067642243d450c9820242da863c1b703eb15dc0fa50c5873a106a861c7c30e370cec395871aa1830ba485fc7bd0e1b1e7c38650bd8c0e180c4d450bb8ade19d430c50b989ca112c7e850b789ca3f4285ac6190c2e0be424150b383060652858c1b9043e0092857c3e5211a0212847c057211d41de7ec9076a15b0b7c0f250ab873a0eda39bc057005a423a34ac6a90d2a1cdc1f250a9886a17a2853c0170a4d42962b283e5878a0f92851c3c500c60f9a850c05500c6373a84fc29306b142761a183550495426e0db85730a4d42667f286a8a12f020436bc6d7212b1e9c35546ff8f2e1bfa849c58303c63f943ba50918f4a1bea847c3c507ca0204846c7370f4a1aa2845c21d04e52d9e188831716cd42263dc8712a10f0e241d850858f5e1e7631c86a18d421e72841c3630ca50f661e183d8a1031e9439b507f8362071283eca4113da068c49f46538c7e194a328c63f0ca130ce6198bbf02822ef2619c153029230ca83dc63f06d2194a83cc5670b0941de1958116a0eb0aac2988035038d41ce2fd8662a0e3191c27c86150cfd41be2fb85f30a4d41b632086030cd5129e1b6859d0cad106e10e8278882b1054253841a9fbf13742cb8fde8d330e7c34046658816192c27d85bd0d020d242c943c18c8a198c33285e10a8a149a1dfc3c1067a0efa34bc0070d321a5a835cfdb0ebd41a61d28682a0cf14c40e246df879a1b7a33ec3a30cf941962198484a0c711cc1f7506185f2414a82fc29b06b1417614982fca0b70df41c081d68d07191c3415059879606d402580248f071e943c14c2b985630a426950578a9e012c1ef47338eba1cca82ac7a70dad414e2f0861c8dbf11d41f7469d8d3a1b7a04fc187013d4146213842504f1413e0db81f4a09b038409a504b86fe064a824c11102020092823c0fd02160092822c4271949064e2728192a0870cac80750418c8e13ec2e48680a07f06dc2bc81f4a07b0dd41de503b8866115235bc7970d6d40e61bb83bca05b060c81647318e621b0e3c386c2a06f191433250358f4e1cba3a5c7b90e951bbe3d686eea0673f743b047518ed21d42818c6a10e9d40be3a887690e1d409e0c19026a05b0dd40ca502b8e661d7436e502986e64022813c4e7204d19f6323867ca04f0e0c0ca50258bde0da432a50238b16169a810c7910bb1407e383879f0f5d407610e8274a03715a42c250198a7e17f428b8584a02f142c30c47b78d4a1eca3d5c56f0c311a7e3d585990d3e1e342ee47918f6e1ee43c546a38d461e427fdc36b1ff540567ed87a8a0271eec808cfdd200d403e1b983b6a00f0d9c803500d86560eda7ebc3271fad402e0dc81bb06b1402610e82509fd718fc7f550078c7e13842f786548d971eb436550059fea0ec2801c1cb06f2092a382c7ad0e0940061e783d109a53ffe14882b49ffb166411c4ffb89c2166432b4ff9852608741bc83589fef18fc18985ef0762194c7facfdd0e413fce4f68957154a3fc61bd81051fa13fbe14882e89fdb0c8c0ba4feb89c219527f4c10d02ed3f9e36a8fe58f4a1b82394c7c307621a9e35387288edb1a543b685089fc719c43df86f98f261be237bc7b90ded3f8621984509fbf176432b878d1fbb1eb43d546cf8f721b3a369c7690da53f6e3dc87b69fb30c947ebc371076d3f563db87b90e3d1b3619a82388d4b1a943664fd38706139c0c9c183020e064a7e8c18303253f3e2c9835509a5) (ReplayFast.packedGroup 6 0x3c440348fbd0c3e18c47e38d3b1a723ff4235846f083a4532060c0d91f7a187c3188fc7088a3e547a886db1cb2030435f86bd0ef21cec87083e5231a3eba060c0db1c1e025c30f8f511a7634e406180c104c206647e18ead083e05a4250844108d946967a891a38db6036c06c8e0f1cb2468602d9198a1b70ebc14646db8c3e34ec69c86db1f7a18c42a985571f8e3f0c86d8fae8db7187c7a886db04023c442b2855f1f5e3f0c884842f1d5a396402f82dd04ba077a36dc6e50d7a1b6c30f8f510aca157c7d78fc3221210bc7568e5904ba448a018c031045e41fa8cfc0370556071a8cec45907d1466e02f82dd03c9466604b8786a2d30a4c1d082fe9fc304347f046c38256039a30fc61f0d863b9a30fc0d90c3d1ade82a87770b05187e35b8f511cb2036c7078031045e46647d791691f7a46343b386d50db23f9437f9119051a3c441d7861ea333396406d8e0f1ea208bc01881bd049e1adc7db805d233245a47de51998ece155c1fb86d5210202541f3849712d9187e0fe8f6c8a0b10cc30f4059812e08bc01880590362037c0c580a90d661ae400386dd0a0a41fa35bcf950d6e036c70751978e6a1a740e35187807214ec89946b79ea200e429d822f20fe1b5436c86dd0d761adc37f873307b63edc7a883f1230e3ebc72c8097084a02a47e18261050e067c002519580c6159487346c38d863eda8c9c05b04ba1564887518d8ba246328b3d1671f29461621b80e68db7080478846c38406081c8c240f78db61b0c07b502b8a7641fc81583daa3230dcc1db834904a1463e861866ca31b10947e1518ba0aa071a8c2d1851f791cc639883daa30f0fc48c35189a2b243828c3c4271f5d46163198f6ca30700e41ed51818e160ba28bfc6910d0e0ecc34150678aca018c12f9066887b110c21e513780c244da830c57720c145e619083b6a223090c2c69178a2030e6c1dc50a980ba44041309110818f0a6c85440c5844a149a002c0c7000a03128bec2610b7545ee28a85a4a2f30264113512380b2448a8bbc39f077945d63178ec2a2e7420485247738b161dca8b8c1e521d60f9a3c2c7ad0dca140c3c2516f8a5e1eb28b6c1af15a545ae19e8304a2d300fc8b3c54107bd1e1e12e8786a2cb3fec106516386ea3f4288ec5692239458635d80c0a1db43b41f3515f80d63fea63bcc7518ee134a8aec067026d456e870852f006e45663bb9133a06a0f6a4ddc491093626ea88cc05b2265440e2ac81e2a1c314bc2c150dd80ba41b2833d067214942d62a383dea12702b40125073812e09a43c3c0c30f0e078a836d0a50aca0974833c73f0dd6078a820c9b112ba067c4a247858f0a16ea812c53d0b093ff62bc83ee9ff715ac1f74fdf8aee42d27e7c05b20811ee631f8fde8f5b156484947a78a56440a3d2c64b1f9d1e7e1b68ffc8f270144899459f8b9e167a3bec05521ed1dce1e590e08ee30f1486e476980c644623b3c1b120cd129e31f84a68ebb1914839475b89e241b232cc63f0cb107260d881c8838706c40e141c78362071a0c6c17b03190f761e183dc833705f40cd41df8366077a1f3c3c507cd078e0d981e283c306cc0f0466d8c8219b2339c6410ce519be320866e8cd7190433547578c7e3fea395c63f2049195631f865487d30f141f446578c7e195a338c6410ce11c4639587108e331da438c47498ed21d9a38ec7690e911b0638e86c08d631c74358469b8eba1a6a39ec75d0e791afe3ae86be8d731d7435c45898f2616223a3c7930e8d1d063cf87408e0f1e7c38347178f5a1c5a349c7ad0d251d163d68744896f1ee425b47098f721c2235ac7a70d69001e3d280068b131df42c445098ee614223aac7710a1112de3aa84b68e331d6c25b47178eae12da19dc71706751c5638c833a8d271c5419d40078d26001a34dc69b000d455e28e85a6a1a7060c869510180ba440287cc06321f142b61fc90aca1ab06d486a50a98c9242a20e2c5350389429603190a4a2ab0e7480746998c8e1a6282dc1b520b51b7e03a86de81cf061407345e98c9217a2113c1b9044d19ee323867a8cff191c33f46818c8e1a020c7c183031d06460c18190832f060c0cb41d7836a075a2c9c64b0b25198e32286628cc3191433043ef879a0fba14fc1bb053d199e32286669fd70dbc7f543df87960f7a895c4fb225511fe2ba847ea0e30e8c838503f80ee40fa82bc3cb20ad454e1a7834905f909562198480849f093c1a08254a2a30ff489a514f812e030a86dc06b079a15c486d83ef08d610b48a6c44109a50c0e1e684730605452e2c585a4a293151c8824ff987423fe2375c71d0dd5451e0cc9145812e0302849c1b304be174484944898aae12228a1c16902714506265848aa27f0bbc039904ca26f0f1489b50538aee0bc4829513d836609a40f143db87860f6a0f2c1b303c907d603981b705f207d289dc003010144e6015815b010544de22e83e6a1cf06cc8735135878614bc1ed475988c61d3e25b874f0f3e1d62899c55921ed44c629785530ba2160a897c65b0b491dee358877b0b0544b63bd86b0a257172483451038ba6160a23ec47d2205442603a9108a253052403f443d887a134a23fc3cd00ea11fc1f7414580be05123bfc7a70efd1e5e06186bb8f4a1aea3c2c7970f09167e1198533081e167a893c15300fd0b5e02b814301be0b5a892d0910511)) (q (ReplayFast.packedGroup 6 0x255a8efc9ab033a2b028eec1a1033e2e128edc5990eae476686b8236a383190430582912381475e1cb8399152547561bb91bea3a706f412551d185220da42f7872b01e2473e80f82b4a39b1eec7ee872aa3970d3c12651c982263f428e3c6051f9947162ce8a72a3871a843de51c1a18619ca8dfc39d077946f61ce8278a377182c33751b9823e0ba28dbc393236b181433751b386560efa8d8c6a10f5d382e70580db1bb546be3a887c0a35b1c743d951718f5e1a8431e51678f621d1c20b5151816e42ca8a3c2210b4944e6226908d809242d2817c5ff05fd3f1e0f382729f870e6c19083ba9f7b01541fc8565010642341f34fb78a7600c27c9c53f0a823e4a7cac05100fd3d460ac919f087f1b5c0004061887e10ac0304f118aca078a773d09700613966071829e88af115c1ac426f84de1be438a472f805644e439791509bc7116416c91708ae31c0c15a406180c2378c7a88e5900a215c47ca802f01021aac81a83db1ea201846f18e5900a215c47ca802f01021aa47f28fc31e2214047734f51887e01846f185711f2a0fd47a842678a6200b42ac80510d561aa482a8fe50ece071c3c9910303ca0a441b2826304ce3db638986ed047115c62b88f6d1f7a112c7e3902f0c5e3eda817c4470ae13ebe1fc908e9edb15048d885719f863c4421f85710aca3d462128fae9ceb00ac8b345719cb201846f180511f863c4473a802b0ae23db40ac807f0d523f94773d0f71ea11b6e15581c28ae339d436d8fbd0ae23d42756d02f08cd15c67e18f1100c2378c0158e5900a210fc88c86e90d5e01fc040814302b60fec7568fb71f5e15c436f46db80c2378c0158fc31e223964028843f0ace3b9c36d8faf0aca3d4487b86e90d5e02041fa813b1f293b9e0308de3040a3b9c0158e5900a2469c7e3853f20f210fa7e1cfc31f7a451c8d751a78a720abc03f86d7038d451e0308de302ba3f0c7de91a71dce396421f8573228d469e7e181fb1f79459e1ff83da8bc7178c14f514780c2378c016805100fe1aac82a91aca2671d342314fc3a2663f0c7d7513380c2378c1fd855722663edc8b391471f29459e2ab80611bc60fec8b3513380c2378c1fd85571cb2014434a9132a28f01846f184471cea00ac847513380c2378c0408001005a058c8da8ee69f87109421f4e0f8a6200c269dc61f010116462ab83fb005a140e298846e88af16441134441805e020a21fcfc308823ef42818e0f087e115c7738f510a62154c2e886b700611dee01480510101115e21f80611bc6140c707802908823ef422b86ab206a415c89a8f9488af115c756843f00c2378c3bd805500ae3c440008d3b1f5d437e23a8ffc9a7715e40308de30dbe44ca3bdc43f00c2378c2818e0f0052020222bc0611bc6014c21f8fc308823ef42a984571f5e1a5421f80611bc6140c70780530052437a237c77b0101115e0308de300a610fc2818e0f0052020435486bb084e451c72c443f88ae10fc75644578a06383c2208fbd00c2378c1fd8faf08063edc7e186df0af2109c7888e5900aa09a404b8457236510fe2818e0f00c2378c0148053225201846f184411f7a10047ca84031f6e0fec7d78d3b1a721aa47f2846f234e10fc235c41d08d511be2208fbd1f8601dc038846ea34f01846f184411f7a0fec7d78fc31ffa109c237cf1123663962235c46f08d6134a281c4411f7a01846f1850307f6100c2008faf1f6e3e5488290570a52142c2a58ee7088e1b7c7e3802d1cea3ab4157814301be03de07b81c6a2fb1de435780008a07469c0308de301ae3964028808101ae39647e184411f7a154c35486af0f061de47a885d10b06140c8be51b583ee3db28d9c2692205469e0308de3005a00bc7738f950e6f153c882446d8a824412220cf511f8601846f1846d1f5e015c39b844107f20fd47078fb71f2a00a42238e75234e1aac35490551fca439c78881fb1dce08bc0e182ab235f07fc7b651a7888e39d40308de31c1e00a489347379f8611b47d78f510e6e419c78847379f8611b47d7855d00c2378c0fd87371dcd459e017908e88db109c23650e78abe439a236cf511f8601846f18e59234e3db42368fe5235607fc788446da34e3db48d780611bc63d440288fc30d52020403f91671c1e025c2368e750db63ebc2ae81ff0f0e3c42236c0611bc646cc7ca83f507fe11b47d751b38a8246c602483dea2cf11047d786db1cea01048b384411f5e01846f183ff08db3edc884846ca35f01846f1802d040a3b9a8d3c0611bc6469c013802d005e3b9c7ca854307bd469e0308de31ea23f0c02891a70d561aa482a8fe523563c442b681fb1dce46b68d491a51f8d46ae2af877ca34b0ab48d251a98a7e16128d3c0611bc6020403f8163029e05647db8ead1cea44242238faf07ea3e523cbc55f00521e5a8d2c539038d468e2ae918d8052423a8a6c29305fd44ce0af8fb6888301846f1844107ea01147ca479784d2020484c81e28e77187c04146db80c2378c0a1815b1d5a44247db46bf8f2e1aa230fd1330d5511b60a48eac888301846f183f522cd018606d8e0f00c23db47a88203041207f47738fbd1e2214c401886d51fca446406c8e5881830e6c7ec40619ea201848d18f1080c3080430f8d3b1a723ef43188fc7088a3e542368faf07e60304030805d1d5a39640b484a108821084282446da34a) (ReplayFast.packedGroup 6 0x2acc7ff80e901e227b4549c375216d1bc620b84ab09fd0ae632e8ad70ede29fc2cc836d01ea2b0415c83b7073a0e6c1cf8ab315b21bc43dd8fdd159e195a378c60515250ae615c8ad901ea2b043b78a7f0cba2b5c1ba89ed0eae1ea437b8fdb06820cf419f8aa515661bc417e85ff1526475e0688fc695272a4c8eb923d8b6e19b2378c1d903ce2a4c8eb821705021bc2915c1e704e92a9615c8ad901ea2b043b78a7f0cba2b5c1ba89ed0eae1ebc35087070f521c241b88aa506da0a441c985ef061a1814159863705ce06f42be81d904190ae607a8ac1077e1dbc53f865d15ae0dd44f687570f5e1a843838371154a0db456981ab0bde255c04a82b905022a4c915857d245a2acc148830d056a18f491cc0e9091a05da916c341067a0cfc0f382750cea0bf2915c2110426079c0de8ab324530a4418682b2857303d4560837513da2b4c0d589570ede29fc1b88aa5012a197456b85ef0eae1ec437987af0e0e16641b692290afa084c0de8237047a0ce40c582b8a453197456b80f515821dbc53f837513da489e34f8756959f137456752258f621bcc83e465d81ea2b043b78a7f06ee19741b2836b154a27b427391c8a36b15342a486668e631814148866d0f761ef438286a1056a055c31c465d959e197456946f18b6e09b232ec65d0ec203d456083770de227b40c989570e622b648b6c39f0f3b1a141de473189ae13b424d84fe8de319743dd876f14fe03d456083770356255c3788a930e623f0c559838f0f3a0e7c56c8ad189da46d23cec32b07751cc6549868515aa2b642cd82810b6e13b48eb90208de30ddc8df868522f22b6490d8ab28cbb1dbc53f873101ea2b041bb86ef0e8a1bc43428ad315aa2b6426b859b082a105c1e98407096241f4549839d0cba1e742718ad309da03d456083770c8a060c0c9850513762b4425084ff0c0611343af84c301a23f6c3a5875b08c616c41f084308f3b489c4f6465d81ea2b04569868515b213b41bb86450bd619748b689ed03063f4408385052392255c4dd8ad1154a13fc30183150f3a1d8a8b6c0f515820e74913507d842e0a0411c46f181ea2b041bb86f11fe7138c33146f181ea2b041df832b12ae1bc42738ad3035627b2378c0f515820ddc3788ad28e630284053902713d91bc62f5870501ea2b041df83070656255c0d589ed1fa203a41638aa5056a0a4491e46cd8b3a137432c43a9870640da0e0c4dd094d06fe1af81bf0e420ec419a833304720ad438386f0837f1bbc382907c81eb2b4c0d689ed22da04fc3b78a7f06be139408381931fe606441c1831301422b5c56784d90e5617bc2ce87a90f5e1ec438386f30e8e1b3413f83a9152602548f9823b037a06fc0e080f505222acc0f38323041503d631f871323da12d40bf84190e6203d28f9c33904560aca366c35f0d9a3fda83ec23906720ad23b7d07d0ede47cc8b6d16d12ad027e206809e8eab07cc866469b8d361d528f9c76f20fa2b4c0d6904b13d9366e27891f290b3180c42bc38d0cdd1dbe83e8ad520fa2b4c9158ad915820dcc91289ed0356255c8bc8ab309da08a49168ad724520d1c1a4839d15260cac1df876f23fe2a923b7c3930c0a19bc3de86a10e1a1eec4ab864102f6216442b836705220c3491c869305ce17c42f6821b03ba096404a876f1b361aac0005229a0fa2b0491289ed24522b4a8bcc39b22f148f6559839b077948ee19283bea4731c140bd836705220c3434982b3056a0b9c31b8219006a03bc0ed857f000e1b5483f52378f3218ea91ac21d01a209ca919c325154948c627091d0a45f17bc903522d86e60cac8aa83b71526475c1a3839b0b6e2acc302866d0f763f747f590070bd647ac552522ba0fa2b4c83e8ac1073e48944f6922986e6489e0d5900d12ad489683e8ac109ca0dcc8a85223863e0eda910c4ff0e921e8290fc291061a47b290ec5b70f71486e27691b6a42702d49095219843a03442e483a504f1485e2b68584a42b16dc3385213815e009204fc0cb013d48460e5820aa00b401432a51d3842a474a907c4f5236d48362cb920b87623fd432b51ada35a1042904c2e9217e19ba903c29123d947e60ec82e6a3db0da48fc46d1872213cc091860703360ba438686d0a3bf152c1ef51c38c0a19bc8e18636a0fb477c83e91eca40b033413951f38c0619ba8f6d1dd06fe47b44d581a7137947768ee8a41034e294a8f6d1dd23da47740d381931481477e1b991df23e6480e1cf900ca3f71c4c3d4872aa3eb0b940cc826aa3e747cc8ef8ba306e606848fa51f9856a1c1c3d78654a3eb064c52c51f386e647e41db839b06920d1c33483bf0d0e13d41cc91df23e6181433787bd0e1a47fc8fa830d052247ec17392018afa076404a8210a3ff072c8fe865b049947ee1b991f9077e19a434383b7073647cc27a83990c0a19bc3de86a10e1a0d1c8ef863b0c6e12342f591fd23f647d28fec1cb059d47ee14882e9023202540ba51f98656477a8fbc373237d47d65ac81a123e947ce8f98a34a3eb289c8f9c4e722a147c605b9026946b2dc40d08a34a3df02dc0c751ed8326294a8f5c10d05a147a62db9020a3bf41f41b991dea3cf096417351df937a06848ef893ea3cb1ecc8f0c74909fd41f609f819d034a41f48f051e38c0a0ba28f0ca5323bf13948a85021a04219c283ec37306fe41f48ef81a9033e))) (q (q (ReplayFast.packedGroup 6 0x496c5fe8bff0072497c60385d30aae0fcc35b8766a4bf130411888930ae60d0c92f525b84620f2c2b983430982103c92d8ce924bf227c2cb88a32352199a92ec0571dcd496e11885d3113d46261e683cb231208cc449840f18e633740fc81fb17a233a41fd888ea3132ff45ff8bf50a6607e40fd8bb9180e00bc20085d30aae4622441c185030e220c43f8024a4b308c45fa5257830e061482c8bfd0aa606dc8ad8025079a2ffc1f981f921fe2ee28adc187030a41645fe803d008e2ee45f8840122b51d76271837d0eb949560f383230421163e2c784d2a43f409c0208b1ea3bb13b4320817b09b61c5a8b3c1ef041d4506165924e974b088c13c4ba18bea17e42934b9f893e487a15dc4f7228210c213dc4ed09de2b3211ec1a70f9903d611e80f505761dbc13d4b998706198a52ac4dd22ce1b323b7c1a5034e26aa13dcb85034626f211ec2bb01ea1dbc8ee827b034e08f452a43a989ce0ea211ec38b04792e0639083b0963f139c5d2423d8bd62c7c1af8b9f050a491c05080b31732166c5c08b5906f604147e884e717421b343d887b50de61a9c11e83b1037a0c1c1668293061e2dc25c0cb1f173e2e642cd82850bd60a849278b811742139c5d280e9170f0c4c0df4b818b360a141af86cd0f621ed437986a724660ec45a0830706122dc404a81e70415295613d81a7163e0e2c8ee8b8717022e7c8138ba106be0a141c58a54a4a713ec33f4b87970e2c7c5cf8b990b360284142835f0c9a137428686570f621ed437986a7047a0ec40de830724a62d641568f4ea4a70414169523386be09fc919525186820cf40f49204970f3f4c5d04b8194062d6213dcb8123ba2c5413d859d170d493e2a681d69cab139c72a427ba3ba09ec5c3cfd3170d49360f4820aa4970c8c0f6820aa48713dc1f68430894f172413b427b970a135c58a91dd2486492c253427784f60d2413b524b8f621d1c20b92498142491e08390d2a48b07d40b74a0386f6280a921cb8509de2c548ee8183080e064c27283450a0a2e0c920c491247f135c8f284a6a467085c11c49b98c2a26e290fc107089d48260f391f5a2a609d28f4c12f02e943a61d286809fab029c20b4e55820a2e961c18fd096e70ec47ea866e94ab16647fb493f8bde16743668ff70f521ebc389870723e50aee3b780f5127e0aec52a4b5b8e121c0a5a1c39d04e92c8626c872a94ab2c845a1832b173e2d6c0d0837116e629548d98669020a3f44273868696872e7c72a832b16862dce8f48ba496870e645cf8e5515ae13bc1b2817d1686085c8bc89c116e5403621d80e69cab06841ba8a5495af0e748064a5986ea064a15dc93f01ea1dbc15d43bb86e20c9c1dd4a518502085c2cd80a7047128d675481991ca926fe2db8670937304c417f4671873213d433842bb93720dd44df832b06ea0dc4874837706b605f45288ba114a618fc2cc8ad709c217bc3d487af0f621ecc38386a10de61a9404a83bf0d0e0aec1868a35245a29641ca8281042e08dc151871285770d6c52982bb01d2062c0bb907d091a127c52c8639173a48b43038a348577063415d81bd045e084c1058f1d173715b48124a518342295c56b87b30e9217bc26c81a109de025427f848d092205dc0ba8a5101d204c490f8a34937326e40c989be937326e42cd8b991372166c2cc91f51fa62e6a900c28f07360d628fac1a1149d3ffe04a817693733ffc19590ab173213bc0c98a59072a0a0410b89b90b6e19c43df86f90d4609b490085d69fff064c19590ab14b247d40d0836b014e137c83e86ed0de63f6c3d88395094e3ffa8fad0ab14b20e5452984ef159e26e64dc91e9873e0eda7ffcba122da3ffc5d1516d873e1a141dd50e9944e06845ac50b3864242aa7ffc4f524292b5e2cc86570eae13645294a599682068450b4a03820a063a4dfcb1f0342280a4dcca5903422e8a4c7c39d1fad24fe07a876f137e24fc4c781a51371145e28b90e895a3137432b49b99372139458f8b990b360dd485980a1163e13d41cc8ad11ffe2b5c19880c116e2181433787bb0dde41f45a0901f873a3f627ffc3111ffd2b5e56b8fff81822dc256bc4f50732181408d920895a313d41cc8b59062a2acc5b8860502360a4490449c3842e3db24e0c6410c0a0a44861866e937326e458f859b173126e61ba819517322e8c58f837501420e7c4dc879d174126e61cf836d09ba195c3d487b10e121bcc83e8b41076e44ac2e480d1060e17fc13d81d905e22dc41c8811b05d9263e1ba818312da26f427789b90b36135c56889c106da195c3d887b30e8e1d2427f89bb09ca42cc7e880a101d2105c4c784071386191c2824ad1937225b42cd837509ce409c7e880e9131e45b44e1498f89de25b40be864107322b3c4bf839d076e0c1c56b831f064a26744c78ad106ca0a443dd87c30e362b66382822b05612b5e4b68acf12fe0e741db8307014240842d880d104f209ec10a81d915ae0c7c4ce4ad795a2181456ac7bb0f7a1bbc386823906620b9a567c28123d124fe49f80f4937f03d45cf81a5137d2ace1cd9222954b1c4c3768236927f2a9449f81a113792a960ce81a514a529fe1c8817d06761c5438686f923e903d607a8ad48f6f0a9c0c6465da03e0aca15cc6cd0f6e063207ac76f14fe197456b80f515820ae491983070b320db42f786530f5e1c1c195831f12ae) (ReplayFast.packedGroup 6 0x4ea237c46f04ae1adc29580270ab6173c2cf8bb9007e00f45fe925917ea14cc144907f0bbf415437e459f8b9e08cc14486fd0efe41542cf81c50bbe012c01f8bc28bbf2f4401e8c728ab702445f1452b86aa0d2c237827504f2095c35b80270ab64964295853520fe1b6437f82890ba6173c6948c0b0ada109c68380571dce0fd409d8cee8ab70d541a5846f04ea09e435b834304a2011c0c3818520b2095c013855b0f02173c3d385df04660a2437e87010efe1abc2cf807f187604fc0a1815918b2330c447c2ef0dcd177e5fe83f50bbd1e9e2e780810d521ab484086ff051208cc92b81fb180d1e066058cef0466103c0e881e703ee2c14588830d19a9156e0c3818520b2015c2ef855b111d177e2138bfe8ab7173c11982890dfa1dfc2cf842719b914ae01384d109921304267925917ea31fc2e782890dfa1c043bf86af0b3e31cc0248c370a56177c03f452b830a04fc0ac814318e2314c177813488df1adc3c092590f4e173c8ad855b178611bc4798c6c88df1e048ad855b17861adc3d385cf24b2009c237904f0a5607fc6388b0d0d5a1bfc86d4b0d804e134426484c1099e2c34040800100ae014c0b18c7718a6442463c4b0d804e134426484c1099e2c347ca807f182e177e02b85de961b05640b1814f186e31e46298049221231cc1fa8c748a57009c5e1821318f60bbc62980530a56020403f8401028631cc0248c368a57154c29585cf09a2132426084cf0d5a1abc37f8779225a160c60b83fb0bbf109c63b446f8aa215e42b68c7518f6015c29583fb08dd156e2ad834306aa094435b87810f4e49642e781c50db21bfc14681831416067c543455ba2b60d0c1aa82510d6e1e043d392590982132426884cf0f4a009c5fa8bb90a6a41fc36a8fe50ab62fdc2dcc05521cd156e2c385cf17ea14d4013907f20aa1ddc36e86af0daa1b140d8800f00220d0c1a8917d180e15b40ff904f17f616e45fe83c30ab61db42ef85270a7e303416782ad1615156e2ad855d181e2ffc831842718062fbc0b18f948b732fec5fa81b1001e00441a18351009215045f882cd0a4e0aac2ef888715f21db42ad85b9181e183c586517d8aa6160c20083fb08062ff45ff8c030092437c7fe903f17e22fcc22c82d900a6050c885515b81221ada896c26105111e9e63f85351816009c0e286dd0d5e1ccc3d3803f00922f8c62590e189a2132426084cf02a63e5403f8c2b00ae223e2138d068f4f302c0138cef081e0f723c0c6b706860d5412881850306061c82c80470f0233bc6058c4b081e08cc0c58a048f031adc2e78047007a061c0c29059004e223c119878117a230ec3d38c8511e7097c2af8055051242440f147a7830e061482c81f703f6330c67481590aa622cc8be87a691670d2c1a883fb08063374671903f1ffa15e436f847305fd1e0620785330b3e1e04448c73307b9223e2e78587007a2ee44478bf703f6301c2a9915a911f097c2af80550f131e240f146b786860d5412881850696061c35b888f036a06f482c88f3004a224445982332312302c5fb82750b9e097c45d48b3879a0d540c1834b181234d46768d0321c209d4649825f1166029c40750e18aba00cc0fc81fb17c234941fa80570102174489690e091230d0c1aa8251111e061c0c281b5004a14440eb8183069621044058fd9033e2232447c6b706860d5412881850696061c92d9259112249ac13a81b7004a223c9368c0b0b9e227a936c40f24dd223e92c8c09111e31f2935d259030a061c441926b24da34d463e825f192606dc4478024a4db22442078185030e49bc0128513113a0f7c936526f8796227c936c5cf19dd49ae4418185030e302460585cf04be2fdc0db889f004949669359259181149ae117823318f949a6934826104ba3252934c4d1099213042678c1904be30aa92dc34306aa0944659925b17f11ade1a1835504a21adc6598bf911e6496e6378235030a061c448840f19420f2c934802491e72fe46598185030e06d482c802519420f342078ca511e60fcc1fa8cad040e2f2a35bc34306aa09440c2834b030e1adc92d842b04e649ac0da9059004a0f349368bf717de2ff45ff805b20da0fcc1fa8c07040e2ee2936c23324de220a935c34b06860d5412886b7085609cc92d8185030e49b4119926b110600941e5926f9122103c642825d183949b65fb8bef17ea09741188882a4d70d0c1aa825124b6499c11985131122103c1ef889d0ba633a2933c51b0a261612448c185030e22444498024a4b70d0c1aa82510d6e06140c3925b004a499c67692698a260f7a933cc93036a31f46048fb70daa3f94932d265084a340a932c56500c6499292dc34306aa094435b8c9318120f2c1e68ced1a0600cc2b2806324b631f4117853b20fe1b547f29265a1ee10ac613525b99260f346818565079633b4019851103ae496c692820717c2498e1fa908ea4b7324c1e68d0300c615941e58ced07e6496c931873d07c9498e374911924c30364613525b879633b41e68d0307e615f4649806300662f8410882c5010234dc355903521c91ade0c28187036e00941e583cd0d6e30246768d030066496c63e81f903f62f84692925f880249762ab908ea4b708bc447c88f1a4a0f2c676853b00660f34681820117c20fd492e488f879a340c1e58ced07e6223a35bc3cb079a462411885351126)) (q (ReplayFast.packedGroup 6 0x1a5a144c0290d561bf43bf912d0512305486f9268962300a426884c90982133c63b8cdd1a0e33ec1178e0f216a01242e886d90dba30fc22286ff0d5e342c144877f0c46095c12f8c5d1a1e07d46444b0b86860d54459824b01ea00ec02c835117722f8c5e185d1045e383c36c86ff225a2eec2138bd507ee0fcc5ec8bd1216a01245de844517ce0b541578b0a916703d401d8355030a0d2c0c3905911662ee45f18bd10ba20fcc5ea8427177609e41308187030a06d41e680250306287c0e68aff014e2d1a459c187030a416401d8355069610041fd8bfd19de33742a9842704f2307404b80510f0e32140fb88b2961b1aac03f496da26214bc8ac48f3826e31623d3ccdd0b2231ca3c0c13717e5164602b85908e5f054c000470180c61eb236dc0972151156e2c585470b5110fe2128cdc80fb0154040404d8b16426a01dc07d195a00ec026863319390b5e20180f4839342d4650404d807601f4656805906aa0d0c3148cbd0c5e32e465f85450bc2196c2fe82c50496143201dc07d195a072416b804d004e32a45fc805906aa0d0c07a803b179610041fd8ca1194a012c024824b18de30e42ad81c70dba1abc21f86bf8a2a16a201dc03f0076328461c83f3194a062c8228c1b0126060c09b8c55028206644994137830a11d409b42d78a5e14c4650804b18dd01360e48027001e004403e8cad00b2061c29485470a9215146508c6f19721afc5e5804d0802411c1ed87350d621a748d28c9d0102015402982d68d7f1304267803b08a907260c381851952072401283cd194a01f46568059216a1ae665086b787e603d20e4c059216a3284237807d195a2fe40db8c8301ea0fcc65286df084a109c62a8cb71836017c0e4455b888e111461c82af197114ce12585a882b7015c0b1808280fb01f4237815a8a0321940cf88e688df06140c3910685df14542d642d798aa44fc641407d80fa3284013815b0aa215ac652926301222f2a0add02500b101f602c853d009600fc024807d02b616120e4c55f20e5056e61c8bcb0aa215b42b585691906329465e805505ae31540ad8459041605ac37382d921f21ba439e83e882b706141a58351026e04f40b582fc80fb012461c803f1796009c654815b027615b42b585691906329465e845b1f79016635b805919662fe403e8ca105de012c0248c39007e009c2378cad18de071436e86af1796072421f8ca500ae0fec040443f8dbe10fa0e4ccad179607241fd8ca50af2083a0e4cc6f179606140e4813f0286459c09a8c5488df012c6378cb317f2071436e86af0daa3f940248c39007e2f2c013846f027632942b6856900ae320c65e90f905ae021c16c8c55193a05ac373446fa21210fe3bf8c5485df012461c803f1796012c63780271952056c17783f9194a109c60d8051038a0f6636b807e85df00fc5e58049187232a40ad804b18de072621f81c480fb01645fc8cb30d6e130426783d30a66103c03e823518de011c227803d1796009c0e483d90e5a1cd47f286b1008e30e401e8bcb030a000409f814302b2315464e86e7026e07dc16c8475190643e465241c986aa0d2c1a8840107ea32b4652842520c64424213820503f6414465b8cbd060a306c64e8c8304d20b7c599407d80b22fe4659840f0d6e0d0c1aa825100fa00f40238bcb1872072464e815912de0f4c26084cf163a10041fa844f093e32b47fd8ca4839308146568401163901f602c8bf919661adc0138c6f081e14cc1ee87350d3a071202cc6b706860d54128846f18120bbc676807d17c200f492c805924c2340c01e8c7d0a7606c401d8c490786009c0c1809700ba062c054808f0d661ae449a80070dba03b40e44059884a11bc35b807d17c200f463e925906860d5412882ef19da302469a8fb70db21bfc02c8d250ba244b43c0405988de1adc03e8be1007a31f41a1835504a20bbc604803b18921304267915f084e309c227847500b2319203ec46f06860d5412886b705de33b4604802700fa31f4023855b1a4a1afc92f85008d7f11bc1a1835504a21adc1778ced004e302403e8c7d008e156c69284011892309c028877b0e5e1aa43578d191fca1de488c8c93226234d435f8425211e340a35fc5550aae34e468184731ff9156e6248ced0ab60fd41ff8d031a3215ac21284270dbe34d46138c65012e098402886bf0efd156e676807d18fa312436d86a91fca42043d3855b1a064294380455b8ab6418c03081fb040a324c0438cd08f4f0154380c1fb19251b6e380877f0102346463280572212340a03ecfb70dba1abc03e8d0300ae0fd4040407d8db63edc36e86af0daa1aec03e877b0f03109c613407d80fa10942138d35184e025c13080c28db73edc1f3c6dd0d5e00047ca83f50db50bbe013804b007e012492c8c7d17c231241f387011a321dfc63287811a4a1d9c36a8fe505de000403f83fb00aa340c86f8c9285df061409f81590dce04dc66882d908ea0bbc68190f919251e06013877f18ca44246818057224d1dfe029814300fd1c060ad80011f2a0fe436dcc270a03109c68143e798121aac35490551fca420483f8e0f0db6140429c8d2519a234dc2228d1907ce340c0ff8c9300aa43dc8738c27085e34d21f3c05707f2056c85683e712da34e41918459222502ae04b80aa88df1adc23780910b3f10ac06e455b8982133c227452b8ace) (ReplayFast.packedGroup 6 0x1abc3bf400783c62c2c6038c61191e2cbc674809707fe001a0f1cc2308023072003c0071a2a1aa4051877f188903de000877b02922fca06fc13102e502fe05f819f034e20aa05fc81d034223aa02cc855100e06b4434403180b200240188ced01ea02fc613807100ca01b46818be118ca0fec1fc8d251a3211b422384451812312469b83e70052037c0a18c7d0a720abc07b40bf817e324c07a803119da0164004835506860d2c1a880bd03c63194033807517c2340c1fd83f91a4a34642368447088a312469b83e718fa094c16a82af196609cc12e925915f10f9e223846d06aa0d0c1a8820504a20b4486a41e3806233b402c800907ce078c5f0802d18fa304e2a783de87cf02fc0188ced00b2002404583e708da0f7c2a7820e87cf0164027808b17c2052403f86a90d7606648a28c08817f03d40188ced00b2013c03b806900e6340c5f08c6507f60fe46928d1908da111c2228c09189234dc014814303f6469c63e403181ea078c5f0840107ea00bc6928d03017e31f429d8059003200245fd8c9318fa01d46328071184e013c1aa83431966093412e83e71812025c01880070da90f9e02c8009180502fe02c807518ca00640048bfb192601c4613804f196602fc12e814f05ba3e5484c81de83c70164032806900d6019c6138c931a0615946328c9303c6036c60441e38332025c7e78cb280b301641f38d2506aa06141a18183030e036c5f080f5080233b482c804503c5303e7f3907e87cf0f9c5fe8be087cf01642368ced005e304c6248c0f18fa14ec60a8c9303fe33440ac83e7233d305602c8c131892303c63e8cb308da33b402a8c1518421cb47f290e724ca34d2610c46d19da14ec0178e751a32308468183f521f53086884877f18c9305602a853b005e1aac35490551fca071c87382af1a6a34dc2b391a8981f11b4676802f030a061c0da804303f608140128c9319a20f3402a8159181d304e2368ced005e0d540c283430306061c0208c03049a06d40fd81cb004a324c08b83cd00aa04fc607cd0307ea43d2601c183030e02ea5fec0db00752fee0c28187036e01dc0124507808202ea0f1c24d0175048629d8039212e41fa05fc20519a1001e0d986bb1fca078c0ef80bf0a0e04840034bf583422b0a5f3c4e106de195a5dcc14901512d1e65683fb194923ee2a3806b183a0fcc60f48dd8802100c67148ad8de61c92407c5cf04be44948734091807602440678bba812302f406e4085901e0684423403b810a024401d46b797fa301c1f98bfe8a670ff407a403b830a061c01d85110a26009201dc059010a0d540c28343030e2ee4012851f0076081c299403b830e06145dc80250a3e01642d486b7030e06145dc8025079a01640428547007613441aa8343099208a412581f9040623744568cdd190a155c0318b470a8e32142159199183923761e68c8f19fe159403188dd0856466461148dd879a13442648b46915b0f341aa834b11ba09d406c9269115a0fcc6448c1f1a0e44642e89091225923761e68355069610ac13988dd07e6322460f8559234123761a1834b11f622b414183b711b91ade0c381851772009428f83cd00b202142a3835506862ff45ff85a90496081c35b8c06977301641aa8343036a148429945478a8e00fc1ef4b4781b210c2599c4d1099213042678bff045e31da597cc2304ba323a58ecc6d04ba305a586c7f5105606744344b05830620f4404819d0f9d2246194820a8dc3020484c90e68153015437090e6810b021421380dc810b02a4448808519fd028e0c28183008e0b0c0b68116810b02a44488bdd010a34a458681b7014633a4075c3f501e9028e2ae803b180e00a41aa81850686061c1e59059004a092c02480a3088a3ebc68a40a3988a31ec11781b100ae0f14014834303060d4469682d50a720abc8d38031160a27f407586d50146001a586c08501522244694855d17ba015c01d8c07005206140c38c8f04be078c37486af01020fd46749059041d22461a183551122092c02c853d039a11be2378584961700a40178bfc91672c6450081a114f922c626884c90861224602c853d0b5214542c2478780b61e1a34bc8910db9021602c869722360212457c8af07f20fd467148af99ba0ffc67d4881805a00a45fa408580b21a5c2ad80a90076301c5ee8ce90052021463d8fb70a761b7435787811dce1dec02b88808f030fd43c040858a920212440ccff085e308a43ec04722811a5e02c80a906aa0d0c12585490d2e03d23c0c42519fd1bf61aa834b0b9610ac13946b58ace409234bc187030a4164212869720f22f7234bc69707ea41e467f4697a0f233a2054c05906aa06141a1818701ea02a421f90590496156a21fc425051210041fd843e85132f541f98bd0815303d401d805906aa0d0c459824b1616100c20083fb0152300c5fa8bfd17fe00b4846842717e211145f78c0d00a2469c09f81430f0102a60148b11015231fc6778e0f211a1b7462586af21c102a621385d10d2e02a463c828918411a5e2e88c7305123072054c5d1084e0d0c1a890b50092111416a80a9186e304c144c22f1c1e177c89640a98ba20d541a5842704f200a40c180a9045e305c04b805104c2287c0538b2f051203c45864289814e03bc45788b10d2d02a62e8802905121ad482a8e0f182e025c0288261015221f44408af901de)))) (q (q (q (ReplayFast.packedGroup 6 0xfd485a8cee83c732146778bb918b105e6016802f0306061c85a8b0b02f231ca0e4c019214d04de01880a3000e329407a83f50391049e0d681a7126504860d0893c814700c4003800100f7002426884c9204a159c03cc43100e3035c01d40298ad64092003c0010ad64094018400180f600c41aa81830696001c000914903c600a41fd840111ba33740388009004e0104021843f187631cc677842704f214c42e88c1d00a2098450f807900fe02a435586a9190a415436285791ffa40fc0e386df08b20b64077812718b101e609f814311e501c61e680310306061c5fd80bb190a035c11482490ab23074639877d005a3f9c3b340298002001c018914903c601ec0c1818719d20fd467f83cd00522fec129402987fe34541fa8cff005e0d541a5800900821e046228d29084e308c13c8051005201fc05486a9191e1b142bc8ffd207e1b7c22c82d922163182014c13f028604dc630400180e20004647802919fe01e42b2826680f301c40008c8f00aa001c03c8ce9005e01ec01880a3010231ec35585490492075c81a8211058a439469640f7836a010c0124029800e00040388c8f195a015403c8ce9005e02043548fe521ce1094694400180e2001c03c8ce900520f345fd80410086311463d853b1ea203dc666805318c2223c09f816b0002345435590351ce903de038800700f233a401483cd17f6010c63d853b01ed00a60188183030e33fc090802918f5048603c8ce90a76015c07bc02f1a75028e03c8ce90306061c0908229017501e68a4803080e3001c03d803100f20f340388027005e00b40158bfb229203da038c079084a001c03c8071079a028c5fd80450082010c6508cef0ba20b0a051c00700e200c48a48c8501ae01540408ca124d2028a038c079000e00c40c1818707a60f9c1a88009009e01c421280bb04520924040812118de2c74051435180f210941f3852f07a601e41e6800700f60d446418055099e010c10744cf830a060c0c38025017606d4114812118dd0d4606b926906a2014404080a38d521abc7f287792206028a1a8cc1906a201543d643e7800e01e41e68bfb008214bc8ac83e7187244c42128c4a87cf14bc30f872e86a3134426484c1099e109c61542c398e630ec2988cef0aa6160c3bb877920aa1abc83a80010efe330c09f888f18b1094e05d8249041d03de6398c3b0a9209240eb82c3042101e6003807901ee009c017802d0062060c0c380bb049242d463940f781ee49740188183030e035c05d8c1f045209240288c7501021b5c3b340f78062162c05a80430082011407b86ab0102000402b805500a604fc66e8c3f18ea322462e852f1ea2223c66340f78062415407b8c3b18e614c40e385a9055e151467940f7a06a44d203cc00700f206dc07b825324ba341c2a985d112da00c40c2818719ba0f2c022802507ce013c2814253836e00c40c28183030e009c001802f005a0d442e883e72152094c0378025079605e43d343e789a2060c26484c1099e061c0bc8c7686a3060c0c3817918fd094e0c1818702f2305a07bc0070062060c0c38253004e0d4203cc0070062060c0c380790ab203dc6528267211e0d460168c6f02f3092405d40f780f2156400380f71a0e05e4133c027211d05e607b8bb700aa028401881790306061c05d80d7049230a463f802d04ce020207bc55900aa097c2e8878521cd01e600380310306061c6418c89192a17442c88c6d0053092402180ba800f00c401d800700f201bc1a880f700522fdc64491a3192900a601d807900de0d44018800701ee0f9c2ad8b0b005200ac5fc8bff18162fc4380852d089630322adc5590076013c04086a91fca440c2ad825f211e32922adc559211e341a1f3c03b009e32b46038c8f1a5200a437040f7807600242ad80f707ce33fa07bc3fb01ed0d462158079800e00ec027801900621dcc2a4807919fe329460f8bff012e03dc3bd86a91fca1aec88c8c890186095c1308d070b1615cc84d858b0a2e16942c5801700320d0c26083510f2e0f021a8c4c906960d4426785e90cb619fa07bc40120ae337203cc03b009e01e41fd85570ee201cc8c6855707f62fbc34a80f68ee30fec01d804f0ee200a45fc8bef20da2fda3b8c55707f6423a03cc03b009e00240188cad180e308c01483e701021aa47f2807918c201cc64786db8aca1df203cc031195a308c603803b00120f9c36d8d290b16013c01480810d5242043b98549000e005c00c807b0686130408c877100f234bc2b9879304ae1e5c1e0914a8f2f162c33a85ca8f2700c400483e7009e00a404086a90d76453a3b9c0070076013c01888810ab6020435590550ee633fc6528b330ece31d23b9c8810062001c2ad925d007601ec10781f100e6013c4408031000e156c04086a921021aac82a8017195a31ec6038c2318c23edc77386db0ee233a429c8d291a5e1dcc696455ba13a00ec0048b4707ce33fc5ff8401080633742ad8b1087cf0fec1fa90b519d1094e5a38ca5195a32dc2a9908e800f00ec03d8077000e083a0f1ccad08023282003c03b00e201dc03a804f00f608442129057000e32dc6508c83183632b45fc84010f2d001e00381e31852308c60c916f1839078e07b86a90d5e3f943bc80a30f2646ac69440a3991e32548988c84800f415c58581e3000e100446e8c8518b2028c3c98c3b0dd2) (ReplayFast.packedGroup 6 0xa6421f429f886e10d414f4c95863e0efa649c38f0b6e13c48e04c8f8bfe47e2644c3930c1643041f34c858e361ed43294c8389f604c430a90e298ff0a641ac4c7d8252461263dc1bd056531e680390151b3531de10a869298eb150c1274c73826213dc871414785221eec3de87050e1a1a8415a82e9028e18e2638d1cd241d31be29f85fc98db13848f64c6598c22f8c5bf4c618c0a181c5d74c5d8d1e1d7223cc5c908f104f609e816e8eff16fc3bf4c599fb6215a62ac531038d314e1af823898971bbc11c4bcf989625b45e74c4b92da2da2624c59d174d311608f811b15c930fe38887a2987715dc30e4c39837206dc13a4c1b9372306a61bc40b0a0930ae86b8652985313e43414c279e3a3ad411a8df29847435c11d4c218a92169a2e3c1eb04ed17062e085c70a4d307e5fd8276983709dc5d281f3004911e623c8430983328e43028a70858f0b1c2ad4c178c0e46e260ac43322921152606d1af08c5302e21d84d292032404482802498130db411c90d70cb12c46106821300d2413a34dc549204507760848b1083b707740ed869a93770e3c7ed870913761c4a603c4b108cd17762c085dc97ff15d430c4bfd871e0e5c5bf4bfb8aee18625fcc395072e2bc216dc56705b50b1e1638b1e97ef08741264bf38142474a3aac12d0ea92e761c78b9c8ae715cc2e54bf189f61a0433f85bd0bc92fbe34383be97c7180c5bc4be18f522f767ed83e6897312e425e843085b715a4341426385b6098a5ecc5690c312cce2d88b3297ab1f042674263871e0b7c131918e8c1f088430745178ade145c30c4bcf862226c2129c70d026d07560ea82529797159c2e54bc78426083403490c696e32dec2c08b70977f046c174478189ca1e025dec3630ca92eee30a8682976f0d841af8a08973f138c3334b9d8c0a48f24ddc9bb0cd92e6e1a3846e9733160431e4b4786921a0a599c5ff0d05164e20585bd0b252cbe18e829308dd2c7633385eb0c6d2c460e882d29617138c1be85fb0ccd2be6325822106b12b462cc8217046d2b3e27d86808b5f127c21985ae93770ce413282e69373034c88a410f891a05d207fc0ff021e00924b6c317061e268a49ec38907162a6248cc10d05a523ee2c5824c91e708541ac48dd861e2ae2062c34f06820d5406248b1939e048c4ae48af869e0d04167488f93462de408e8ab89103246448e8526903b166459147ad89ba138452e460f8816164a2f2c6130c1d11e6323906909a615d42f284790c39031680580c506b109f6147834f05ce076413e47a787160e1c55c479787120e1c59b47938a1e142c30e47858bc629b215ec2bd06b11e0608981968eff1714293460f8c1e149a3bdc6f32465178e1bd85e28ef3165c568477783a6084a3b9c1cb04251dc61cb8ace8ecf0dbc8ed473b8726470a0bcc3f302f103de2b280f682b70fe40ad472f86ca47ca29cc397242900a629c80288df70e8c4dc46e1811a492a36bc433173d1b361bc91fc8d8b00e481546bb893226ea321c05b21ed16263218588899f13d426743e787260f9a35cc0631e211ade29e8f928d6b0ddc8b6469587fe43f230fc36d0d9917a61bf91508bc713948e4459188ee418215fc3631fed061e2a48186824b0afc0924583879a2fea2adc4e71731154e03b8ffc8a6f012c86a4503874a17140f5901c89a3415c8a4824a899f0e64337446f86fa04342fd82d0887f079c86643e789e246ea1edc0b714050d4634885aa85db0d2419e824c85d70dec0c942c38506421a145c3a11f8d0a261c685b705064082133c34f067e072c126425386f2472c16741e380de431a0c3c0430492075a0bcc02f0a5e1cec2ab802f0a5e125c87683da826f0bb419982ea824b038c2f140f7a26e43ac8cd40ef893a126c24b8b9c814706140c380f6812311cc30d4029855e071a013c19f1715001e1f880f48003000401380910062001c5ec80f522922f441f883fd00522f5203dc32b0415009e0458bfc800f009c003806b17f901c617f903e804f00040188007004e00a60148bdc804f0004048803122922f445e58007079a060c0c380d71776009c5fd80bb178e08a4124911917861b8c01c90550ecd009e00080910062452406b8bbb17a214bc5e5800706aa060c1a58009004e01040218425177a2f0c5f182790ba2098450f8071038e03c4077807b23260a2c5e386fb0af23ff436286df08b204945df407b833e2a6a038c6d50db23f9437f911905162f1c1d781a9033e40fc5e78323129d001e000803100f6001c0489149051203d2003c07b000e00c42a380db007604dc03886b9194901c60338069014632245ff8c5d0ab201c209bc06511f603d2051c06700d2155c07a83f30d6e32140388c5880f7001c0008cad17ba33fc06d803b180e01a40328067191e308c630856500e3025c0cc8fce800f00c429e921700621ad4000800700e20024027808b000200c40c1818701222f8c5e3914921ce2f443719055017608a41248bc300f300e429d907e80e300c403d80310a7a11ba003c4d109922f2c03c84d1099201942184001806200045cd803100021ad401880a301ea001c03890b5115d01c601880a301ea001c1298137000206140c190b502f201c41fa8c8900aa439c05486e3027e41540a9815d187e331c2248117040a342c1508c750a6e071a038c8b100e201b40f142539a0e)) (q (ReplayFast.packedGroup 6 0x66a795cf2b08020fec793417980ae05e20adc02d02b535f61c88d7c886b0c8c21a41dd865207723d6c4d90f5900a601a80289e1b0d5400085950686094249fc36d127d27061c989c08f9b0de48ff429d830a0a723e3c7c7100e06ac3e647c7834206943e341d58a7e075242ac1a510a93bce24d894c9c6b3bcc7178e5304be38d2779cf0d1e8a3bca887c1af0f911f860d387e0a2170704500510793d20f9c4fc50a595620f9c5664819a14a2062009c013001202ea21bc0fb086d440e05f8855035a201a87ec4ed09de13ac575506d89ee120a261c4c320d93cde03a83ee9b6315e42934daf9b5e0fcc6d84f2b9e560fd479b50eda1d636e48768dd49b47368c6ce83f31b3d43ee89c84cb097a114242bc4ed10ad0b3e1a3833d059d43de0da90f68f03139c333437b86f61e0286fc25f21bd43ae8758f8507ea3e7287bc1b9049943d68758db921db0fcc6e350eb87f610047bc50e98b2a0002872c499149d438629f8543059d437e2af910ea1b70c943454ea58c0e3a9286ac6a10c751b0e0fa8480886f10dc36150cd8bc604825fac1b517e9431e1ef800f0a4d2e0e24c8b82a16f144c29085ac8d870a5436142ef8a160bba846d08d0342069c2488a44a11b42340d6849113e142a6308912aa14f136426d84d714c1206642881a1103142960d381ad10052fd60db820a858313ac5414127824e2fd45214127834e06b44f74121824e04840938955035627aa093c1af024d04860d28120857b0b0415e509da06a425284dc4d909ae2b8284cc4ef096d3c36130825d1e193d161348f449123072c44847e1834a1f8284bc49901e94246277923ea11f217c42081c110e942362488ac4a0db132c2184f5d893618ea788c4eb247d3aae275846294ab16741b68a548b3f02542cf4bf386ce05ec36587050d2606345f982b09afb13cc091819a8e530e343948d9a8e631cc483e466589c613ec3328661206e41bc19e85c30d01343e1c6838b15e132a63dd8b9c98930c841df4c19950a06744b94b7189c641bc331473199521bb2137c731073e40f41378307077d09be8d9826f067728ac4c9819d155109be8d9873109f60e7c33f86990b6216ac64a9039211a09bc537819d13b109be84685ff06763ff48bb837304de2cdc50e9231130909be31f839504de251451c8a09177e0a4469b870a84df0674847826f12e50cee5368aed033a275a137c281042e0d9c0be838f052218fc19d826f0e1a06641744731877e0c1c18f832b0e622d845b28aa913262d4427a8d390236181426787bb0f7a1f047ee870d0da60ba409b819b06620674515818306ea2d741de91bf0ef20d345988b6304ba139c2ad83a923e23d74624861a8e630efc183831f065630640c18375077a46fc1a683850e62139c2ad83a9163e409c8f885450896312405685a90c3604e444784490a3e148428a9049011603d42c28b7118c23a6c6be83ff1d492dc65b88eaa8e631cc46878b7f17562ed414884dd0bde47b407490b69a1f13d4687906d13ae27644c289c706d23c443d48778a0db18148364d358a7240543bc4d0f96f62cdc69a90150a711cc65788aed12ba2a642db873098333064666c9db194b2bc40ce8a7098333ff46878377077a46fc1c28ca509ea423c1488c19128a275c4c283670c0a16dc5ce89c10f7a1c341738259199930660ce8c1920d932964f98aed12ba2ae454c83670c0a2e7465281469a1f42348479091128a342c68750919a72067460c8a6f099e0da42f78146a11f28e40ce89a2a11b27cc4ae8ab924622bba636c5ef18d941d627285e8a0e71c34173506d899e42fc5df5061a02a195a694c5eb1a5122c61488d36911f22c444750238a7a408a82cc58101e915362a685fc8daf139436b4c458a92075a458cc451161115e00d829908ad41162f1832c8207139422740b98172040c0c74cd1873e3342106c585041940ae27c90e883a30ca40e880930415034e069827699ff165467f4ffd82f605f44f94ff789c611327f9c33d03253f3e68581c0886b04a421a4fc79fea421a7dec5ef0e753ede31585d69927085c6494c898bc6264a642c123191131262a28c48845b0d9411682ad05463212697c5991a5d3be61348ef89f5f0d7415a4f938b320afa7a8c3630cad3c461b489bb9fb626ec25791b68cb3473c32c4ee789ca141273ac70d1a7718145df4d3987220e645bf4d37842e0d943494d3596fa2ddc26e872a9a5f17bc329473195e22bbc55c83690bde1cc25dfc29106162efa32cc3690cb134b62858549162134a607482b49893141420585a885531bbc34982a9046d207640e8ba91652166c5d8481d9892165c40e4c4998922c9a692c38106b134662d085a30bc9104636284109a2b13ec29385e50b861a0a687d00713b1342e80a920e995b342c6568b549a170c4c1868b689a0f03a41584d0385220aca5f1c60517c50a76324829d06b133fe271903699f71a1c8fb49bb852226ea679c3690ef133be0da81b70419331e3028cc699db142c2e54ce9823e3222671c3732445337614c82fe99ab15640f24c77814206f43dd8c77049533461b983bc9377190430289ba999b3d5c663c5171eb9330e3038136997f185489545e18bc218625ddc3a3177532f62f685f10a1132ce2b5852698f717ac63d4cad861e2d42654cfdb0a7132962f58ff2993b076405e8272886b) (ReplayFast.packedGroup 6 0x5640fb8ccf00ae0f840b1917d0aee34c40bc873f0d6202040158c47088e18b468b417982c645f42a890fe82c702440fd815900ae0f84675802f02c6020604881fb03ee0204667416380ae1aa484081631a6215841f2416380ae14b422c83e282b302440ac917d0aee058c31886331a8d058e048815922fa15dc0fb8c4d19b1056604881f71882153c04881f702c605640b48d4882b3015c048862f0596056422086ab206a14ba0acc17902b2053c6218c350b2218ac627462f8c9219142a641638a9e33d4317816302b230f4673462f87f6155c02b90ae8a9f02440fb854e8a5b1924323852c8a9f18c4620452d8aee185a048c0910c8a191c3438c9a891319243238736858b19243238bfe812312243ba8fe5007a153c1628bcd0dca26745f486230c5e2fac5ed809105b20bcc3638bc08123192432380910f562f5c8ca8be4891300f42a782c50c8a191c2448bd317da436c0254489807a153c1628bcd0dca12245f4862f17b61924323862317d62fb429683f317ae1cde2ba84730c2d14b632486450c8e44c45f28689063e1eaa244c99d0a9d0b1637282c50a5a0fec02a84888a5b0b1437190350dca153c39b9057133a14b43c38cf50c5e339a297c52f0f0d1cde82b854f133a0b1437190350dca14b439b87878802425239bc6450c8e337c67a862319f233dc048831f0d150b1602a86e5058a10041fd90571946337c873842519e1012e29b804b06ae0d1439b42c58a9e192432282c50dca415c3c3852d00aa439c88c855903ca0b645878623167200bc03e909d0d552ce6324864719ee1eac6784b0f9a8610ac617499d8c92191416247878c8a191c3438cc0858b0b142a646e58dca153c102803d17be32446578055133a340421284271a5630942af90e70dd21e1c357913a933b419c86e899d1a551b962a78205007a2f7c6488055195e415c675907f005e0ffc68b84251a56097c87386e50dd21af43578427184a3e5409f912318c601d423a90cb02a6311a39bc737216a09424cec42b18490206680803d010201fc83f83f902b22ce468b454f8a9e00f4108454f8a9e310401e8345098e0d341a984cd036a150c6338bc90ad2159c17e8b0f16ce12040b483b9093e26725b3c345069a191c0b483b916ce2dd45b78b898c06352a5b3c647061e2e243028d4a933b2d9c4ce830f13552c3e1a9834d05fa06d42a18c67098e13346098c8d1a222c3c62f8480991b0fe40b4804b06ae0d141a98d23088e111485a846d05a2094429b4c1382d2080c6894bc98a8616122a7cc13188200f40da8bdf0a86319c5eb8585179215940318bcd06ae0d3432383530ad2159c17e8beb04ea2f9404382df04be1ba42a7873d2339322e23b8616990f159403186490c8e185c6f1861898cf192c32483cd1965317e22286271a19316e2b58210989b188c8c7844519ad31060b48cda982700f42be8210888310042204b39888e311a587c357069a09d43238ca71916342416f825f0a9f2cd43018b38840733e41fa8bec82d30d141a686450c8e0edc34441458c92191c5ec403d8c920d34323835303f2080c07a919902d20bec5878bff007a0d4c1a682fb098e191c26684830c3500f601e834506a60c0c609854f088a111c16881d70606304c223844522ee0d4c1a682fb06ae0d14323861b08b205146698595233d05163188c99189a05146334c13a2ee0d4c1a682fb18260fcc62d8c87198a191c318861b19ea11640a28c3d889230f2609d17706a60d3417d8cc91916317c8d18459028a310431884491a1930160909041180330040d1819d148d300656381a913e52c3e1a2834d04060edc8cc86450c8e1a3457dccdb0c56352a0b4c20303f20d341a9816908fe0bf48c6820302d211fc8cc8c8d02d2080c23f916f233105a60fc803d040603d48cc8afb1826019c1a2834d06a630140b4847705fa0edc8268c0107e633246538c8b1a222c3c6204c01868a0d341db835305fa33dc6438cc5194630f4587c2df23112bee1a6835315f60bf48a18353069a0bf41ab8345180a153c6558cc9194e322c68882df0a8e44141db8d0504a230041d78233161d32ae1fb8c8d9a3e332a57dd1a7180a45f457d8ca707ee32aa602cc0507e60fdc6734c0599fa0ff466f4afb8a1615bc8c98357069a09d41a283f307ee32346658d1d19ce097c2a391051a360edc1288c05075e08cc57d5193a32633228d3c1690941468e323861aa33f441412851998406081c1a2834d076e191432386891a65464e3198cfc8ca317ac2ca8650a31f18ac3148ccaa31b11d48a15189875e05544cd517d8c9619240da83cb0a9e149a8bbc5570ab2322a8b7c6330c5233626a3cd471a3f18ac68f4d47888a18ac6a34cd38a8e334a68dc5471a3541fe6808ceb07ea2f7a296c52f0a5a33d27f3c5650c863f9c03c4dff846241fa2efc5df07e60fdc70045df9bfe0ff4702428d8bbe0a328b6c375031d459e2a9841d0a09000e00187868e9f1d3c23450a38aca428a2aec55d0ed9456e84083e8a2b31b2c0c65151884a362a8a7c375032912f626584bd089945161b882cf077140ce27084ff20663faa674c29119d14506193913f9fae44e61df839f0d0d44de149831d23d544d68428bbca25b0dcc8bc51278d461d92892c2850761445618483b08e530c4c39451138732366a861c641042e430c29c4f458732))) (q (q (ReplayFast.packedGroup 6 0x7e08188eb079e20ac52c810311d60f3c415801f1246178c46487870f5e1cac26e89048f0f007c491810311d60f3c41585e311920da43fa83150bde0dd447c8707056a0a4455988d68047144429185e30bf9007e3c3810311d6247434283cf1056008c00c8011003e47c458689011136166c493810311d60e6c1e7882b17af0dd49114927924e146429188d70c32244630280608f0f040c47583cf10562f6c491810311d6147c28885230b4a1e1c91d88c90bfa17bc7e44869a3e22f5a081cbf3074e21a43fa81071222040a434c1a310d12fce1d3805897d71914271900097cb15f431e4bdf8bde3c825edc3a9161b147c28891f10b5122de342826e879f2f7c1df85230a22146428f8881079e2f944918377161a22dc5ed88c9031223e401180110d0a249c2e585b7120a137c5f587f5022e0c547364beb961a22dc1cb864117b6232447c917910d2235c3388291061a2fcc3dd43cf97ca248c3228b0d116e2f6c464836702f6147c28c851100220f3c29183d11136075c4408281077e1a1449385cb072e16dc78f8cb71d820a8c27190c309d2134a5f4d0150ce12f9643481890eea2f6c464836711f2138439587b30d4a06343d48fdb17ca226c1b99179076e235c1cf920f124d2f960538904961b2f6c464836711f2147c28c85110022148c586892717ca1a142fe8923110217bc80384e10f661a940c68be922aa226c0eb85a70b323d3c1178ee497d32f9458689270d0a248c0c4877517b6232447c8307064231b414888d697cb0efc5efc32b03121dd2586c66917be2f6c46b8669073a062428c85230c321814586832b0ee92c361db837716192f7e1ce831f017d2f6e1b88325215648ec45b9117064a062428f85190a22006429180c1209e2f6c4918775012a2244105889b037a22043b3c21705021d9a5edc0c111ae0dc419283b706920d1c45b89270a3e146428885230f9a22042e58619113616dc30282811ea92f4e1c185fc91f323e43ba80e907a20f2c27284550a22148c2f18bd297af16a41d44bd3963e17f2081c3cb07a2040a5e6c383032d2f0618c9100921b139422a437b816e0dea47cc0e9121a23e402c891191d6123428883cd0a460f4458f8923120a13745e688d7061e178c46485fd0bde44d42ff86070c0a244449384f9178205ac2454bcd963e178c47589230a22148c46485fd062617bc1918bc18d223dd25c4c7790b2e1ec43a3841496eb36bc1fd84011ebd2d9e3019013099d2c3649185110a4623242fe85ef061a3dca47cd1b3161a248c52c882b0d0a249c29185110a32147c440890d079a0f2c24f88f90b0a244430b85810c063e3c7d4818b07ea383406d8dde961b193452c882b0a46144428c851f11020f341e585a50f0e161447c85811f4a3e2c0c583f51c15243601988f8920f0d8c80248ed89c6113a45dc6450306139c800426784ce1b32453c6171711227e8cb91829127082469946e5a0d613fa35fc90d0382229a359c6b3120e167444f46b38b2e1664449462b8c563cd2146c0f5006700cc1468499093a1fd22efcf391d7208d46fa4551885638ea207c39d21150a3604a86e481b344b482740ab8a6a37fa019c6bf0065025e118807880bb08c47f3403381b222ec14686e50796025406d8b670aa23e147278fb51c1201740198233081e025c05587ed120a1acc0d291608aa30a3437283cd07960fcc2ef8f870aa208cc2e9824f113d036606c86e491771b9428f85110b4a16a48f880950eeb1f1c586428d8dca147c28883cd11763c240fe81f904023d8c79a8ed91f3a0a342e98fa31f3e169432d8774851b036c70283af045e0a3470748bb8dca03641e68b751db21b9472388bb1ec6082479a8f9d22321b8c82a8e0f01b6381245dc3cd1e6a0f347238bc116ea3b64372825d11760c1c1e680db1c0a0ebc11788ed22aa227a5e0c3cd0b021afc7ce4b75879a1b941038f9d1e6a156406c80db1c8e46847024b679e860fcc79446e587960f3437286bf167343ac1fc840307fe3dea587c4f909a526761f883f71b751e1e28f85190a22148c44089050b2e248a3bac3cb07a23fda372c5110a321b941e583cd21ea16146ea46e58a2214641e6877507e21b923bac3cb079a14642888db71b720fdc2c28dba8e6f0ff46e446e587fa16146e446c78856376235fc5190a221612319c4e1235a2f9a317c6a30ba918ae7a384611d19188e0d281a1128d16462c5858d04f1155e28586be83c30b7c12f81e08a9f014c2a745518aa2036c70045519e5207e477f855701b2468471e454f805a053c041452d854217f2220c375237d0f967958da287c70db42cc84d90cad02fe1df83b706ee1a1a02cc0bf00b10b2e2c58ced0b4905e666d86331a6505a657d8d3282c71924323857705e218620acc03d1a81024669980718c463522025c055101d00f632286470d0d00ae1ab834d06a600f404881fb03ee03d401585790aa645f4038815917be0ffc0258d1682b3154c2bc8357069a0d4c20083fd00962f6a038c5530af20d5c1a6835317a633ac2018ce70097414436f847300e100ae07a802b012207ec01e8bd71a02100c2008cfd0096337a040c64b0c920f346d8402b805600f404881f702d22fb2025c09103ee0d141a9804a80570f8404881f703f600f41a2835302b200ac1fc907f1a2e012e222844705a2012a015c09103f6) (ReplayFast.packedGroup 6 0x336c0158c8100ca2fb40168649098e0d343238353099a0fec298806918d60bfc2a786ab20aa3f7c0f081c680d3019c17c8afa80cf0b6466d802b190201945f6802d069a191c1a98c9b05fa0bec23f8d1321f21b8c37490550d5e46940ad8d491a46078423b81c7223a14c4699404f99b600ac640806517da00b41a6864706a6013c16c806700d2326c17d813300ea344c87c86e30dd2415435791a502b63524691911d03c23154699406983da013a033c34d06a60bf403982fe809f336c0328bed0c96192426384cd009e01dc0398d1318d6019c6a5848b05c211845b781f104060fec0e485411a65019e324864717f5013e0278d4b00ce0b1468940679936336c0328bed0aca019c374919b18d601b4618877d1981019e64d8565009e352c66d802b190201945f6802d0c92191c357873302b6348c0338d49234a1b547f286b9233631ac036847718621884134856f1a89019e222814519f214bc699404f9936013c66d802b190201945f6802d05be021c37186e920aa1cf48d28d4900d201d4689806721e501a666d802b190201945f6802d1936013c04386e90d5e31ac0a7807e80cf2fb48568203088a348a032ccdb06ae131c1a68353099a330407b806500d201ac0338c3104e6326c6898c6b05f6097416e87f51a96122c2308b3481ef03dc0b483b9040219241a6864706a60bf417d856919151da60158649068a19141a98768877305a407b802b068a1924322835307721da641a8c6e877305146a58cdb0c4e35220b4ccdb01ee07840b44303906a43420f0c02b19020ab41558d49089231420b4cd3301ee05a41818d130056320429881e1088a33e401c83f3113d07866998cdb0c62352207bc0f7193608040bc8d2281ef348c66d81e118d60ee4689876901ee1b8c82a87fc87730d341a981d905f60b140ec802b098e1334242916483c3348c66d81e108fe1f4a0f0ccdb1982348c0f086e320aa07641a2834d07720d5c68987d70eea351413a825f0ffa0ebc59d47fd805632041fb83f11a6633e42368547182207146a047f5805619243238bd9178d1f5e6918cdb0fa718b46a547758ade321c2b783f707e234cc217c13b19f10786325864703c2344c03186b921ce021c12b8d451a9615bc2e541e188fe352c2b181e10c8635142178c308a47111c628451f8ade321a21fc197089e114402291de8147087414583a106b210fc000806d0b2a028c1264511873e30a215cc36f014e0ae2166c34f06820b3202cc059116628240cf8a84851b00440599092847b00442a4804c81470044051803a804f049c56e802714b90216504859b14d9016602c81a1034e280202cc9e3035a29f200fc01f13c606ac4a6401f8342069449a4019863a45a2008c01f0032004488140198bc60064288852303262f4c3fa40338dca14e200cc01f047a004600c801106e60e7c1db832b0519006600c801f113600ca00cc01100b21dd400c828c80670a3400f851f105e0214019875f1fb6208c29c81a1107500ce00f87d30065147e008851f0a221ff2042c8470022007c28f8511034a02143eb87fd816e47c42d287fc904721ec29c88468ffb00443f6c32b23211f4e008801f09aa136c26b85e91045146624884fe82b30e6c0ac40d989da14e200cc01106e62b5c0088519003203623c3ce371df23d5a3bac39d20391a667e58f1704be3d621e8c37315ad0f2e05b824a86331b9490d428d802241d43ba40238d0a1a62008c02300221dd20acc3192299008e272828d07960f440ac8023089905660c1815909ca4004146801f0f0e13a4008848d09fe1f4c3b08fdd034a423a3e9c7ed0fa648fc3fe428d89ca0dd428f85110b52199c58f84490519217e1cb90c28d671cac24891e480231acc19591b3012a146428880110d0e0e7c7ec81d70b0a084a359c32b012a1464288801906ee2b5c8bc904f0b0a08422d6c39d0771056628f86450a2216b4359815886ab0d5c1aa4841a02a0702019c4ff01ea1234019483588920b32403c37117811fd61e583d1020e243237ec4ed0cd51afe830867087eb1a1481c41038d0a46ca02cc1030c8e0a3424686bf0dfa1fd4403801f00b2060c1d484e5200213a443784d909fe1d847ee83f5211e48fc0d3888c900f1bf40818679100e202e2718690900f191c800818300b11fd635f851f0a2216a237ec6fd02061afc14687f50d0a007c24688411016201c41190911069210600f8841034221d2420c01f091a1dd40d0849f1082217c78888628d671acc49588a30b36242a3fac6fd23661dd237ec6fd02051f1e8b986d5012d1afe08186bf0dfb060c32387f48d7f040c00f91030eea0f361b9920286ab00ac12641038a3e10a4288801f02060d5434685a501ea440c437823d079a412c359435591760162081c51f0a32172c00c801102060d0c1aa800100761bf48558595180607dc12641038a32147c2e585b1051a10a45f5801f02061234464837306ea1afc27f87c7093e43f2464c687237d040e08186450f0d226e27684ef10f51afe3af87611fb63f7484786710d7e24c242ac375076d1f961b18778847b215411e87e490ab06bc42a410389aa040c0c1900087eb23840d3885e879b0f341e58f971f620fd404a8de490df21d40d388f0905f21bc0d0882e90571d1c3b247f589ca44823c3c4d909ae242a1e7c5ef1ee9040e26d84d71045)) (q (ReplayFast.packedGroup 6 0x15d42ae856f036a3bb22bac809114210bc44484e1052217bc32c455d8aba15be2308547033a17bc438455d8a2614942fe85210aba169c7a7455d8a2614942fe822f01b6384a2accecb1e3a08bc6fe455590221f640ce88488a9f499c67742ad9cd639cc1568e6280f706dc0da807a8a8f17bc4184531837206ec1b990f721d20d62297c8cb0bde24a2296c8c50bde247a280c8190a02209a293c5270a5a05240a98e5e8a5b149c6b881411aed149e0ab815f029a359a291c7b10f6a1bcc3538c53066a0ec228fc09517e9133612f8672898f060c3228383201512fe3479036891322142f788a088c31f642f787f8885f22143e780f11011100e3fb85990ff1100630882f28127024c0e6820a87fb17ec7f0404d84f2013413943fb933a36da1fbc123061a181c1c88fee87e70a4c18e82d086a72aec5bd8353034e2daa1e0c35d0e510ee613f908686a729644d28abb034a2dea1a6c1c90cfd0c0e308860d00d108f610e823c85f7087420d823d84e6402411e824a85f3165458542f389f219ea170c5ef062644d216ec5c30b7a01a216ac02d00aa303c0f242418482091c1ac42c98ad2179c03442c580a2057403f424585c20b7477b42039d260b7c74041e18bf6305458541c98ade40dc2c5806c8387010c12282c9249d00460088b7081ff004407f4197802219920bcc0111a3105a60088d1482c7004460d415b802217020a8c0110efd053e0088bf0828b00444dc40c5802203120a1c0110bc90136008804c81ef0044823409180222e82043c0112091020e008921280fb00448584071802241ba036c011078101a60088526804b00440124067878a1572032cae106da2a0200fc01f1832282202fcd370e41013e826831b01c100f6118804a806b00f403280351a66017c689804f00ce01b40348d2280db013c02f8d13006a34cc032806d005632041ab8345097e191c2238c51198211b4608824b032e08bc0c58a0e80db08241014067806a34cc02f8d13009e131c266806d00e2058c0a2806719360bcc2b2807d090501c603680351a66017c689804f098e13346a5856100e207fc2408c9b00fb017c689806300ca00d4699804f005632041048bed040633040168541088e44146288c11045e01f4040d15b0da901f60158c810c92191401481c30a5a3522034c3f900d101c60368065006a34cc02f8d13009e00ac6408357068a0d4c1048bed040633041fc85411a46111422391051a92314416a8c1104960abc1178b0680db019401a8d3300be344c027802b190211640ff8c9b00ce352c22d860b1a4643e410486e30406415422284471a9200a462840678c92191c2b4861680cb00d4699804f00ce004402f8d13006a34cc032864b0c92191c0368d450ace3304038852711fa11643248647114d01c60158c810a8214f467c87c71a8101b602f8d1320ce3302033c1ff1935019601a8d3300be344c027802b190207fc1048c9b17da428c016873f0d6201f201ac0351a4601b402781631936017c68980651a8a00d469183f700563204298807080cb017c68980351a4619242638647099a019464d8fdf006a01b4691406580da0fdc28f403580be344c0158c810a62013c324864700ca058c64d806717da02041f98cf90a8e33046a085d301061eac16c90f90dc6415401a8522810700ac6408cc11a8208c41ab8345049a326c1a68d4504ea097c57f4081809e01940b18c9b00563204298805f1a26321c2b78d4500e31c04660406780be344c1fd80f480cb352c07a805f1a2615f41f9808119f1017e008805f1a96013c3258649069a0d4c0328d2300ce01c4699856b221215042238c6b03fe07242938c510412326c1828ffb17da0b8c0a1849f0fb902062228090806b00ac64080350c9219140e380290542433c6a4407180ca348c033805f1a961114038406781ea33e40338d3308022fb402f8d4b0aaa109c618804f01b607f46088cc12342326a033c02b190233e401c80651a4615ac8848c6b00ce2fb421390251862350466080970dba1abc0a48f9480cf0824027406580be352c263834d06a61334246806719f20194635848508be154c64d830505c62dbc1fe83ff1a66457c5f6406580ce33e402f8d4b009e18a4699806507fe01a61048bec80cb004403a805f1a9618a46998ffb0ad6192c324806900ca149a034c53f0c4a3522033c05f00ce15ac034406d8c52352a034c0691a95019e02f8d4b00ce01a63148d3280cf004432586490a82431a032c64711fa23d4302849b11a204c43f3405f81ea017c69984891a4615d40328bed07fe10ba032c04f1126017e23f8c6b009e1224691806517da07f464d855900be03d41fe8cf9084a151c2138d451a8230c42c385cd04d21e22032c47f18d6013c2448d2300563204016805302a2100c04186a91fca058c1628c9b05b23352027c04f19b601940a28d4b0c4e18b46a487691a45019666d802b0c920d14322864706a634cc0bc863115f6348c6a486190a160c0a027c06700d2344c2a9804f1a6605e457d84731a45013e03381b700d2344c0408579009e336c0158c8100ca2fb4016834d06a614fc2a08d4919f2469436e87330d2a348c83186df05fd01a60088067036e019466d802b1902192c1ab8649068a0d4c0348d330ada149c29f85410a7a43846a482031a82330412682ad04622c0a034c3e100ce) (q (ReplayFast.packedGroup 6 0x53a0a2c00f0289050e007814281ef003c07b4091801e0242043c00f010d020e007808280e3003c038406d801e01b2034c00f00d100960078024826b0e5c7f1407b8d223d4a007c07b001e06dc0da9267041e02542e08574801f003c0dc81b5048901ee03d8501001e0dcc09a45c18b8221942ba87e103461fc22f2c34b09921a022e5c0a121b117063f0910e8aeb21443f088e68ae30db40e0859d23b10cce1898363057e41ec19991ce8adf0c4c483455d839e2fda2aac0f72099034e0f480d28a9f461c39c45478a3a16a2298c4d90bde4214395452f862a17bc8b884c68a5b0e0c3c04525815e020c07b8c7c898b06140418f0c85f70e8410e827303e619141c082fb0106061463f42fb870219141d0821d1e1a417c17d41638742058a0a0c4c502810906015824087fb127c1fe41e189c6078215cc4df0571148627688588a3f0fe44ce451b861633a2201c3a123ad0b261408402837706ec164435589ea3d12062c34901890d161a98a3a85530d141aa426380562f1211ac365055108b611a822c828f0c340a341db84d2098a0d9c1b303b5144e31f893e84fb0d1c13e4457830a115a266c3651925058e61c8162898f0d946974489850a3e4a0b4c3a302d1118629e8d2c885f0c4460b440386da2b420eac53d03a90af601582bc86af0e445df414f8746053a062c35701890f2e27c83030cfd0ef627c834d86ee0e7c342834d004508361068e5d04ba3c521dac6451a490b7e1d28358848b0dfc1e541358a42144c2d290f681ab0a44642407b8a0201ec28d8513026a1914298800e80f70ddc1de8245073e47541cd85210a36172c16f83b50a4a46cc30c807b01aa06ac0ce886481ab149428d86190a42172c06a91c7102901ee3ea807b0b6e3f321dac877106e06748d987fe85bf0914435882d0a42146c289852503422202122c5210a2621a2101c30905223eba0a0c4cb085a120206ac80d105a16dc41b407b8c0a1f72010c477094100762738bcc802f005c00e82031d0d007617182451ddd005e79182451d25003e0078513003a146c2c2400f801e0e6c1ce801711560e7c46d888902820354326807b0a36144c29285fd004204d61d9854680430db40db81b51eb63c64217825f17d2194a00bc01701aa193403d800f073a0e6c1cf85210a36144c29285cb0c3217f420185210a2619342d3802110fe22e42cc8910804306dc3028698802f0354326807b001e0e6c1cf851b0a26149430c85fd1eb206dc77a801700420b8c16f8e911e420cac09a414181aa193403d800f073a0e6c1cf8385107a212443b884d1086050442688770a36144c29286190bfa18147ac41418522085c1b6854f0f920c2c0a08605076905063d4861f10b5035603d800f073a0e6c1cf8385002e008406a883d10e2212443b884d1086085c14883650a9e04d43e4830b028218141da8703056a03a40788b1f10050ed63208fdb0e121c4c17384af099905061cd884d06160e7c43b864105220e1428d85250c32181465d8e930e2605042b840d5801e0e7c06a892f0a9e003c1cf839d117e229410b88cf06ca01ec1da839f073a100e45f88a5050224b21dac39f0736236c3ff830b0236008400b8135052205f41c28c570e261c0c15a819d01d22c7c41b40d580f6003c1ce80d510fe22f42a7839b073a22ac4548291070a1f5408d830b076a1c2c8f143b587360e74455830b05220d9438282b501d203c458f880c81ab0ed420188c5034a068406a87d888071904007839b070a100c8d9800f0766147a201c17d080622c423043b5801e0e6c3dd83b51182486c46243b5801e0e6c1c287bb09ea05f424483b50342486c52c8814876b225c1da88d289131c2c3dd84031a76486c3f84461912e06943e7440391a606943ee420d8b621e1c130825f1c6501ee2f5800f067a146c28981b7036a01ec2718663076608321dac21706ca270203dc00f091242dc292839f0736146c30c839d0a5e0ed42cc807a876b24bc466887111b222f427a8365052205f442f40d594b2204203dc0610bde233c30288c0807713d410b89c0801f00d4007401d864a33ba007c07b098e003c00e8017037206ec1bb803b06b101ee28985250a5a01ec06a83b506e20dd42a785fd036a118406d840288c311842aa85990a5d1556418819d10e1153e195854e876b003c0dc8017037600741ac8183007702ec01d40d58a9e06e40dd80d5064e0dc4582835881ab153c03d852d0a2606dc00781b9002e14940dd83b506b200ec2fe80d504e6220c2448cb9192e097461643b5876a227428985250bfa12247ad85d304123f022a3c58519dd100e201823504663b0a201cdf1046237e203dc52d0806151c1df837506e201ea217cf5b04623bb203dc513001e008429281b500f641dc2fe842f091211842aa8e65046239a22aac5550462054c6c7455582a636b2217c1b51eb63bb42178e788a8f100c1de442f846210ba201c52d037206ec2a383590a8e0edc0c1800f002e008403d831f20ee2c1409a8c33080514b6000900b0aaa14b42a3c3b517e914b603d83bf060e0dd41b8835b0a2614942fe831f0a5a15742a385210a26169c7e4452d918a1fc42968827123e234c07884e1052219622aec55d1021151e23081ab0a8d15760d587d88aab0004805837106ea153c1da8307012a0c7c2aa85130a4a17f4000900b06b6) (ReplayFast.packedGroup 6 0x1fac26b84b70e86104a318d027014213b41e183c710ba135c3c8441987760aec3fd81a510e50eee20c807705760c0c08384ed0c820f241e38b1f11de458c43984d502fa0eea20cc2bb0606069c7e98872857701dc181811d121e0aec3f9841911d23f4c182c921120618cc92380a1016e0c143184419860601dc08e890f0d320aee15d89210d5623a483a889910ce19041e183c9078e05f427a89030c66167425b8743083217a6050914e8577409c0508b1f09ce0f0c43385e9015a22644818113010e231c38888d502660aec48d87bb0b361d1420a42bb899e19c448d85ff0b6216dc45a80d107da0aea388c6050df70d5c38687688d57068c433469994b21fca278c4b711321d0c3c443058b3a226203bc303023a01dc1828921121e249443384e705ba23a40d18fd30fe5122e19186fa83c318542458bba8227044c0f0801c860b04741818077060a13c4314c8ef034e21ca278c873034a29643fd4305860a0c0c27884e705ba296440081a510f113c618184f1034e06bc1c1869889e318a40d28852891710b42454305823a0c0c03b8917122a13c418288e289e30c0c231c4e70e2d01de03b891311fe165c36f907511290c160d3886080ef01dc26c863f07920f1c182817d09de069c38c87b3034a1cac23185e31185118e37481c120ea1aaa0c8c4e509b241d40c880a109e10c1642e886d0b2e1b7c83a883e828315f431d409b8d2219fa03bc92510ce01dc474838b09ca178c2f488c71132122448d40778c6613e41cf83750c8e060c27284330bc643240c99163205a134c46387f301d2026c2f78315010e47b4147829111aa18545dd8133060a01dc0a04337838209fc7e3430390520c0c26b8820860720a418184ed0c820f241e3880502fa0e6438c87c1034a19bc3e285ff023a20949078c73102d0c0e08e8825107213e419b881b0606196441943039072047441284f9066e206c1818829100a13bc0be83c9078e18fc1ddc4b70ebe13fa181c82909aa13641818832866f118c402411d866e201419b83bb023a1e0441c411d866e1c4440d839f02fa0eec41484eb023a0f241e3874d0232048c40b83210d6a20cc31f84a5096e17fc3d4914d0e56204a3a6c3370e22206c1dd882909d60474324863f10661a1435a8d2102d631a2388c3371052069c19b880488c7069c41443bb866e201419b88290776069c40d43bb866e20a41e483c507761d3475543bb866e20a426c883306ee04743a9871108c620e41cf868507763f0c402881307ee205a231c337078a118c402474d9052136441984d50c0620e438bc4fb060518c61e183c70c623d4219bc11d14b23f4c8259247066e18cc48484d7124118ce26c84dd12050cde05083c307920f1c19b89211206219c44c863f02fa13cc2ce84b70e86106219bc0a107920f1c275863302fa1c5c31f81a7096e1d0c19b4717834e23ba096c129025a06d2319c873014202dc278c3c3078e119641f863310b90cde1e183c711161e2446f411d823a1f143f9833709ae1faa19bc7f309d60f241e284650bfe3aac19b87fb078e0f24278874c866f0cdc40087f309ce13ec181875889e318fc27844658fe611943fd833710021c5c34287598fc6069c3e547178fe61f2c929839f034e1f8a232c7590fbe18fc3f984eb07920f1438b846502461f2a3acc63f0fe613ac1e483c70eb204643e5817d034e1c643f187b302b21cac3ed471787920f1c3a684f189e21c5a3acc7f309d61924278c17d0f9504763ac811d100a1d6408e84f10f3a1eae0d788528f3b047427583c3078e217427284d7205a02843c8c4ff1056104a3acc4f10eb206941e283c909d611943a68745035e1e4442e902701422c7c1c184e7078a0f2427584650e9a1d141e183c709ae10642ca8667217211246728ce10c911e461e183c710e6214c27284d920ea40b442e883f01421e262ce84188eb30694402465989c60c0a278c82909e22494433817d034613cc08e88e906ea0e7c48186590f3a248232cc63f0eb113c62788641078a219c0be811d08c6192219bc701066e19623c0c80502fa1c02252c3c9078a12923bfc41f08791dd61cd8bd68ed31ef4267475989ba192239ec5810c691ca624a80f48e0319041e483c5078e13c430187588dd329643f546df87860f1c26e91ad038119261e483c50c911ac616d85848d57178c44344a5894a44ca354c4f5096d1a660c987ca8c330f0c1e386188d2b10947cd46738b2e062c20c446989e2366c8d784688ccb0cc4217465987920f143018d9b09e23032324c4a50e9a1192319c1c10b3a18c63d88747083111a61e483c50c0611a2314c7e31fa6206a310c0e902ed187e2cb8be68c33165c319446388c640c43de91128b830b8c16a457589ca021c22a44a5878e0f2438b44a387424822231c4a50946180c23145558bb61e4433840778866010421e848b013601dc012454f81f206d21f8c06307e2153c878452586be44920cac4d9239a486a058c025022e02c40ca4501874a4072262d1f10aae0ea21e5c62f0f61077e12e805b03bd003e007855485f7003c17d43bd801e14921a6c00f09890c0e007834c85bb003c1de428d801e0f2a0e4c00f05b906e60078302836f003c0e441b5801e0a32008c00f002103fe00780fe832f003c0cb4179801e05e20b4c00f02d1056e007815a82a3003c0a8414f801e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b242cd82810f3a13fc25584170e8a1e343c8479d8eca1a8c3c8c5dd15811e264d6897d09ae04844aa91f109de25ac4d9859b05021e243ac84fe8f131d9435185dd13551e1e1d4855b0a8a192c2d44781850217623b6c63f071e41d42f1896b131a085c0e0836d21111da60d28ac28eb312644d5475395620c6624d804789da0c6200ec1d7008e010c00e474f83063b9a361c4f7207e41b481f86c28c97192c61b471186e62aca2b9c1cb0e2215ca268d05709a20932181c3030b09083610687868e9b390412f8e2c8e87162c5e547198aca0fa2388c22111f51c0619582108dfb03dc0bb42bd857a092a374c64509c6141236fc647161d1aae2ff85b10df91aa621988ec81cf14f463a407d869e039c03e469989f22eea340c50f202d112e85a844b0ccd19ce81f8c5b0cc308445e4820a8cab26540d28aaa8b23142c8bd4549873a08741b99029080216442d2448189b2135c4e5440184a2152412540df8702138c06f86630b4201c42e1840087fb138c1fe42f383720bca03ac433090201d483246498932295a306c4e30816103403880f708a1031e33380c709d106461c084e3086613dc30686110cea13a40c880710ccd06160c28c0a85bf191c10e82de8b83158c29d85c083c304cc27c81e08c671b5c8ef85ae8c6310cc836401982620062046c3290396023492645f5825e17d2035c12f090601ac0b845178a2e3c7a314c687236518662d885ff0a2117d609580248bcf126c372458f8496093c29e91468adf1814860921a8a8f1ef40ec90728a13072c801824f0cb622ba092c1251cb214b4287854689e3493c0c3852c840703a410144e98b46168403444b78d3a01e2252c38106360a4c3668af90bf217d40b44469874248aa17bc2f70bce30ea129c2530f7911962879156887f1a9c1f9c30f05850de61bc83f281730dfc05c442da1ae1e7a03bc077197906ce03b81b2883301dc284441380ee1db21fac5810c750f267ee863f1ea2420c2548234878f0f4c20943c5862a14c21e1c4db14d10a6e15a824181d22a4a11ed009049608f414d8240877717bc2b7433d8eae3fd4292430586c60a0c3dc411d8746185404d40df89f210cc27186450cc240dc2fb833d06860a342c7868080ef047403b80df035606b40d084db02f60f241e3885310f21f2c32084ed23ba1c643dd87b32436213c1828873200e3fac42585eb06e244da182c07701be06840d587cb035a214c08e887907920f1c8ee87bb2436213c19083772156211406c886c823b01dc06f81ad0342214c08e84e9060a1964439430580ee037c0d0886d0c32217208ec11d00ee037c0d081ad10a60e7c0d587cb09b605ec1e483c70e321ecc1828873200e3f5c425430580ee037c0d081ad10a605661cf83f4823b01dc06f81a1035a214c0d587cb0c7e040c43940df82b201dc06f84df1205037e06f88d500ee05ec1e383c9023a249443384f50c820c1206fc07702f60f1c1e4811d124a10643f983bb10ce13d432087190f820f0c3d4849f0642037c08688c7200e24841bb90ab116a14e448d43bb878a243c08e892500ee05ec1dd8700878b243c08e892500ee1384490842d078a2352216c377083245e43f9441980ee067443343c5872611a4091886687870474492846510cd0c16302871917a9047608e892109f619640ac4191881616843d2411d823a05664748077033e219a08ec11d121e0c1446a815909e6219a0acc07709c218fc0bd83c9078e12dc3d48191023205642ff84a50777125447b415980ee13840ac872b118d064603b84e1078e0f2431f817b096e1ea41b781910c92189432a43058c0e219c2798123032301dc270863f02f60f241e283c70e9d047648d839f00ee219c0ce87f3023a3f5c463411d80ee13841e183c7200e1ec43a38c8311aa0a4418689030ce631b203bc11d105201dc0c8890f092e1fcc52c88e907760c1204dc4fb0135064608e882909ca10644928647030601dc246843309f2134c27881070b5e1b5c2a5819107764344240843f067a10b434144f1823a01dc27887f288330474433811d09ea18a43f983bb083224821ddc11d0c520eec3f94629823a01dc278c49d11ed064608e882900ee12340c8446582fa0f241e386410d51106608e882902fa491c050863f023a20a41e183c9078e02dc481863309e10eee7e98828823b047403b8499103d06de33a81b6860714fc29e852c85770fb4836411d823a01dc15d849b0ff6296431442bb9fa601dc24c849b0fd1047603b811d0936178c26c863f07920f1c3ed872b0f521f2c0be9098823b01dc08e8a5911be04740d3885c823b13f426c863f07860f241e3811d096e1d0c181411d823a05f415d4303a492104a15dd04b107d06460828437140606d4097808902e104762ce86de80ef0474181807705760eec20c863108ca1a640c887d106fe47ba0c8c4650d321fac26c84ed0c820f241e381c10f5212dc0be81908d331364276864107920f1c0c8817d034e12dc3d4819306b60dfc1ba86571116167446f446588ca041c3ac446589b213b432083c9078e11940be84b70f521ba40e086ab0dae1a62355c44b0b5e1a6683a87d08c6318c40d2846589b20f0c1e3914f014202dc2324631834a1eaa20cc861034e06944718a590fdd0eee1dd807705760c0c20c84ed0c820f0c1e483c7204e0284318817d034a) (ReplayFast.packedGroup 6 0x4cc04e81e108221dd41ca817d073e0a6c4ee89a7132e0a4483a850d12ee0a042cd839502fa32d469b86238f1a200a14dc4d70c46165c83a829b12ce453c1b683e30142489214dd0750b2e135c1b4872b0bde1ebc3d887070de6215418385db12d20a4414d46238c7e26944ca836905220c3439585ef23da1ea4074871322da085c05b89748bb717a483e4411873e176c208895312c224cc4af838f0c7e05ec1b7861f0b2e1ea43d787b30e0e3f644a88291061a17bc1598c6d0e26062c10b86f11712126436244118bb6135c1cf81a10c4625243a7801f042e0db47ec84108e9f06844a48597073e0dcc1db8fd9060e08a40d0893b129213bc26b893906d20a4439585ef08221ebc3d887b3042a1c1c3a38749056613fc0de849904961b1405084148bb70e7c34c85b10e9e25842ed895e8e9f068431185db1291179e2f78a54882305f40d08395129224ec49c863f052247ea0f0c09d02660564099809d0822178c0d28133013a078420887f115e62ab483a87d715120d942f484578de21bd483e41e1826602740d2841103c2178c26b84570b2e126c83a85e703821ecc325c5e90de1179e53d824114f1115e55d8aab04830c4414885ef048247b20f0c69906ea060c1cf864720ea115c21984e5229e1b7c0f081b4882306940d589f713ea179c4f49117062227dc4fa85970936135c4f387dd0fb20a442f785310f5e1ec43d985ff0e0e1a843a387490a220acc31e84ff0b621604255876d0821179e1cf86990b62176e3b68ce3003d02762f385db013a26040d28a948bb7179c4e68113834a2b8a04ec1330bb6179c4ac81a1128205f4276864b23e2272406c87bb12de085c322837503060e5c3208113013a26441b289c11a6e48044cf464b8bb6179c4ac8133139606844a085e3132206543ba899e8bb7179c0d581a513de2b7c06c87bb1fba1d3c58f9027015a16dc8f88a81042e0e5c06c87bf0df20a0413681d90d4613b481085db0b2a15f4296887d0c96021a3a7cadf15c20f8c83a8a808bcf179c3a787cf13151d3e2f3874f0f02253c0d089370fa21914273921f204e47c44b2859b0faa13dc0d08937015a028427684d709fe1bc43b087c10e8a19c420b80d70b62101c92187ff830a00923e8c5e70f0213b44c487d112ca1f5491f47d18f02179c4a781a120ea24da3c0c5e70e9e06940d589e50f0247c453b859b204e02840c184ed09ae1f4427f87610e8a1f9e20b84070dd11e062f381a509da2a743c08a770fa248fa3c0c1a50bce06ac83a89e48e9f261c0d28a9a8bcf1e043ff89df0bce135c3f38645204e47c405089790b3620143c68745082e101c3a748058502166c40147e78f021ffc4ef85e7026627843f389790f3f085c140879f07c51ffe27684d7100a1ffc06c48058bce04cc3c084d7212e011c3ba89a48fd3425c91f47e7a0ea179a3c0c1a50f02179c09987e915ea179c8f88a8b0502166c81380a10fce1bc43ca88038bba03d2378c4d70e921c7437847e9834a2bd457b907515161fbc10b82810f3f1ec437985e90f3d1e063f484ed034a179c26b91f1100603642db87bf0f821a8c3a487811de613fa401c1330bce069426b83190eea2aea3f4c4ed034a179c26b87e901b216dc3df87c10d461d243c087fb89fe41d477947e9834a2bcc27685e70fd241d491f8a868bcf179c3fc84ed09ae1fec4a38933100326fc3ffc7c10ffb1d2484b84fe8ff7179c3fc84ed09ae06844af80d90f821d243f084fe8bcf06ac0d284d713ea27e406c84ed0bcd1fe64a581a112c51fde24c84fe8cd713b4372866a8feb166c8e247f3872e1904458464b8116083a04ec4e30dd2192c04e42dd89ce0b723f8c49b12c11fbe57b81c115151fae57981c1150d1fa624d895e8fb31f643ee8779035627d23f3c49b12c51f8e0238a8e8fc3126424d89568fbb0dbc3ee47df883e1d3a3eec36913cd1f6e88b86868fb306ac4fb47d78b2e166c54447d5893612644bf47d38b02177413085d48fa3126c4a747cf834a2a7a2b7c68519a1112e0d389588093012422544cb872615ba0f0c4cb03c113c602184f08f9714f480d47c9843a0a2a15ed155043a0e747868373057908b631f822c83b719040ed45138626144a291c35f0a45089e1c4838b1529027604e82268f8f165c7a847c583960bb23d5c4e70f0f1a3c3c34789a216292a3c0c59b0f0104ce09981af034e04844ac894f0f1225843e289630f5613b40e08337247e1ea43168c588f8b258408e8953061e0cdc3d5d07512991e264ac894f23e225343c4896309da257c144c59b05111e264a7878912a647c44a6827f042e0d7c81380a112b20c3c1dc895f0e42166c62543b986be0ee219bc363066d1e7635382c28edb0db414087b88eb3020c80141338eda0484099811d04f61d640d28ac31596126c91f8791a0ea29f23acc27b135a26d43ac923f20ea25aa099c76d0242409c58f80ad0f1209ec0998791034a2a445618acd09ae13fc3af8fdb0a722b223c8c78904f625f44db868f0f2104ce2468433010e04cc15d4791a3e225ac1d485950ee226ca3c4d1f1204e0e0c32284f7074618545dd8457036a0fb409990ee8edb1e243b68c05034a2ac4188869115862b2c564859720ea14348228f6e8edb26b44be899b136a04844aa817d0ed91e263c481a5180a409c8f88a911586028453e849b09ae)) (q (ReplayFast.packedGroup 6 0x139c01181a5158a124c275818314fa019426b8aa306ca2b242cd845709fe2a443b08745082e101c27d823d0f5506ae01181a50472061409080650bc62b145518acb09260f142ff860701360e8c558418580ca445c01180650356118c0118065030a13ac24981ab034a07bc24984eb034a135c27f923f0ebe1d84579874b0e8a166c8a7877501422af420b811f063107be26b8a8914f207bc5434185834a2a0c0c28ae70b36118c57481c10f66126c325409981321d4a11ec0d103ce129a11cc23920ea048211cc0650046445c83a81aa83df479467941ab82b206940d584d7030a27d44fb84eb09264794225409185260e8c18d86cd0122184c0f7905c81ff02dc18d81cb20060b3410f80ff011607b49084065835e0192099c34f06820b42032c133047a019426b802321fa1dd416e82df092613fc3af87610e961d147ee82390162069455f8a8b0fde047c2cd90270142105c18cc607180d08e687e84d70eea0b7416f849309fe1d847ee86ef0ebe1c243e781a5157e0e3c83a83191516409c2cd8217050202843328238863306943f742df834a2baa11ec023063208f427684d706a6124c0d284ff15622f743af423d863204cc01184ed09ae0cd41a98493034a13fc3af8fdb01b22a44068823d05be034411e862d8d1e156c1d485450b5208942014353834a2b1219ac1a515910c6609981a50c5a13b426b802306a60c6424984ff0ebe1d843b18fdb0dde1a8406c83e7151e0e740588a7b0b3648fc55e902701420cd47ec8aa08633008c26b831886a70d4c573851b0bc61952316c77502650c6618c8ab6866b0d943018d9b0eb60c547ae83350ba208e216ec1a515e904ce099802321fa061409084d7034a124c0d589f509fe1d7c7ed80d905ba2792225c7dd0ef106561a088c8830b069404ec1ab13e101960d28acc8047008c032809d089626b204ec1af00ca008c3b4406580460654032809d030a038c4e64195813a01940d28023030a038c571418580ca02741ce903d0cd21a1c3ec809d8cb2008e0118121013a06540c2895f12aa0194316902723e202844a6859b050a1f8437889570f2a1772316c95f12aa25843488363205616c42df87b908020a144a64195813a061401184d712c6065409080650fc21b7c3b7419592aa258c1c684ed12c206544a681c10f521ed47ed86a710ae257c292862d247d06564aa84ed09ae08a44af87c70f6604843a487fa8047061404e8065032a13e43c389610b92008a3c3c185013a01940ca895f0f0e25342cd83e30f22029c07189328f231ecc3f086f08f0f019490c81948edf011c4a94195813a06144b1819506ee0194855809d030a1f8426b8047063e254a0cac185013a06544a6896112c613b43f0923e832b33ec0324185834e13bc04e8065032a1e1c3c8812123e2139c813876f136625ac2cd80a109f2191c26b84ff0ec21d1420b8407030a172406981b48f230ddc34291be8f0f01940ca8351032a0194071809d032a068427789490fa21fa400f4195832a1e4409091f109ce060c3c3479180ca065415e87908fb30af40324791832a01941bb81a1013a135c3fc87911276425c0234791863e42aa0cac09d032a1e4409041f984ee07e406e4791834e26d4277907512d648fc3b7c4990edd0656032839d013a1e440d089490ff20e7405f8687237e0dc449c8195063e24ea3ead069191e09da3e8d21900c91e46343903c8b5b0c942d647538742427a04ec1af013910061bf80b7201216941bf821d016e10022a4c21d048902763c8809d034a2ac42a484d700ca126c1888ac90ea62b3490c8351225629f481385ff01ea166c05085810de21e8431d47ab81a211e23c8c1af0f22152404e806509361b7c26b869120e209ec27f4791835e1d840d28549013a3f7403287910dbe2b2a3c8c1c10f21044688d85a9044a09d2080c111020205123cfc0cd00491d3e0f48276847b0e840c1837f043a02dc11e841a8dbf060c0688cbf05f61eaa2a4c09d02410b7e565923f14f90276032809d057a0274032839d207a038c34342bd8c8a1aac0f480cd0fbe09da058c39d207a47c4058868681c7060c21984e50d561b7c0f480cd083e09da058c3750306087405b82bd05be09142a4916d01c6073406680b08d570dd48a790c903690af605b82bc813b027403281a5035627dc16e815913f10b7624d84d709da0c6427f89e90ebe3f6c06881e7063e0a2c13b86ab22a5078606882fa826706ac0d289f8813b1934032809d2432143424d81ab034a007c3fa81c10f661bc406884a7197e028406e89e903f207f41888558813b1934032868723ee126c0d581a5003e27e4276923e80cb04cc04e874f05ba078403289811392272c3e8879f12dd1f4683a874e80cb04cc04e874f05ba07840d28a9515be2b8483a8a8100ca16641f185db8f621bcc2ed4781a2e21caa3a7c1e10cb319644ac81a1128119660d581a513dd179e89384fe83c3027409981e10cb2253c0d089370bce0b744c445e7830610cc27285e320ea453c36f897b0bce259232cc1ab034a279432c82dd153919660c1843309ca178c83a914f0dbe2a3453b85e78142101c2f341e1813a13e4099865903c110461b580a70537166c22b41e183c2135c099809d08220a6c4b0895f0b2e178c83a914f12a2253405085ef042e0a04604429b826602740f084110bc6) (ReplayFast.packedGroup 6 0xc8c18983610506102c39186a1074613ec271844b0d06170c2de80c688973c940bc867508963c742e68f1e81bf47c4058801101be28ac298c09506521dcc44881d5242d037e8f889f3147228741ae840b0e3e1c241fb8a6501be47c451c89f3143a0d74205871f0e120fdc53284fb012a0644034849f20ca09540b2867280230e8c1c08531159e170c2de80108a6314c42e185bd0cea031e1c084e302d2031a298c4fb07460e04341817909c6199c3078168821302c4084851b95da3f4c278c19f14d9126e04a80dc82130424058849b09e2062402c819f0b9203442cd8285014e0e9428d86ef0f1a129224dc49b1fa629c224dc49b1fa6282224dc531093627cc1c585468937166c142849a8a8f1494187823d147114c62cd82850b9203441d285310dde188a298d0270142146e629821504f113c60cf8af0821304240c4819f00b22a64053859b24661bbc3c6859b050a12962ee8ad285f30be42ee4109894a04244f944a58162139c8138ff1014204245428a9915520d7c2cd92330dde1c84205c3130585042605881091fa628e450e8059010a0a141af830f09360b0a084c40b00b2021459784a5145503ee07d810900491296142838b0626149424dc7250d461774529440ba04e2c7c2a784e71fe213c4370408d811a1d6210fc21f013d01a627b849f09c610cc0c886a908a209542a5865b0be60fac0e4806908161e9212ac49f04a9124e1a4834706521f32243c75d16a9120e0cf8a9888f32c640538a468123024414982210f99112e1c085ff02f22c7221cc3690d7d10c68d8863a880313d439843fb9082366a19ac59d066a07021a9cbe103810cd63bd87b085e3444c30184950f7a1a8439e42d18b021752139c27320f90a76351880284fb0d7418983fa84e722b41dc425b83960c947ec82ed0ca20b3a120d075180907e61c5817d0522144a07fd0bf04b502c607f80e3138e07e4058894522aa0c1c8fb821d073a275c90c80d112ba276c862840f073216c40ec86710f761ef47ee870d0d42187c4ec82fb134609041a98605026e18ec27b82e702321234147829d066a0ed20fcc98513ae271c4ae81f913b613d413989d91a6a0da41b789930bc62512139c0ff01c647c44a2895d130a07e44ed84f513ae16dc1ca817d06e626fc3de87bf0e1a1a8c55989a3048215542ea859504b6264c3e28fd884b71814186834f0522479a120c581137907e607f895d072a05f407183730452275c4e3839f19a21a141db89d9060e18fc2cb9075128a0dbc30f87a90f5e1ec438387470d462acc7ec82d11346264c05082910bde0acc20a87130d8a16042ee825b0ba9038e4b989c7048225141b584df01c6276c0fc80ff073a275c2cd80d112ba09cc4ec86bf0b6206560ca827884e7038c4ed80ff12ba0e6427a81f901a225cc120894506d605ec1ce837721560c1c80f8ab31326268c14889c10c0a0854267854704e5090607f81f90882038c4ed89d7138e1a1c4ae84f502fa03441ce8855060e0dd44b9859b204e2c7c05080e904821dd480f89a3132618141b28291099e270456c87ba84830e6427a839d204216c413c8277042a076455989a30c0a2b5426740e392e6271c0718945014e07e407f815913b20db426e850d12ba0e744eb859b2256172406884a709f609e43bc83410f6242ac3a3841701ea101c2c0843103fe11fc51a40e392e607e407f815913b20db44e389d701fe05644ec87790f521c241ce8855060e44ac06884a703b20bc4071835283f325cc4eb8985138e166c07f81f9128a0dac053907d0dda1bcc7ed87b112ba09044df89da8483275c3ab815913b107e64b989d7130a271c2cd80ff03f2276c2db827d13b213741b6824084fb257427a90270142275c4e3859b0e620d9464441f9930a25cc23189d906da275c2cd85db0ef103fe60280ff04fa0dfc05b91f10a924024200858b01a207e21fdc79d0f85090635f895c81ff261413e83fb180a26c44ec836313ae0a0c4e382410f6a1a9c84384dd071209f44d8896d077603fc4c943fba3e2301213ec9b113ae271c4b9859b050a09f4602868f07f614347a943fb93ae271c4b9859b050a409c58f855b014203a42f58b87191109f61fd8c0513ae25cc4e3859b13ae26c44ae838b03060e9432382850b5644ac06885c90d2217fc1c19027014208f44d18bcf0a4a1c7c39087090dde09f44798c5287f7271c60289d7136226144b9835f050a166c1fd9027014241f4377878d0bba26f21fdc9d713620e244ec848919110f162468be486a7268c4e7888f19850d3e1b389c0869706f4681429d8906121c21c90bb183d09c610e81e904e20a740414335869a002410e834b069a160c902431b8702168c2ae4319a1da2ce41fd42d186e60edc183863f1fb20c7c4c989a30bde0a4415991d30e2509064eb89d90fca26c2089c2dd0482044c168846300ca0c6216fc6070a61090616f806505a206bc0d28ab5154e2b8484d824115850b7e1688065035e06943ba8ac282d317cc2fb816882270194089806505be0c660d7876885bf0194011831b063201940d282df0cb10c6e3ba82d08633069456d42df956a146c2f18aa685bb178c168c0650cb10b36379823a84730e8c25241ef95360a1453b4185849a31ec3334065835e08e40c281210bc601920d5c4fb047a11e2032c239030a04840d590270142))) (q (q (ReplayFast.packedGroup 6 0x2c45c98b3d008619a434789bf0f7e1a8c2db8381170a33fc1684043958e19a40428b3d1fa6291c26f847917262c642cd8001012a1a3c0218b690c0a133c3dd87bd0e8a1c3415f87e7171d010e000864507420c8c0f3843524aa082c2a181111c22004c021802503ae416c04c4085958e2c645c9859b09ea3f4c523847906d61cc2002c0690162001433480df0d1e0c6c1c080d109c6198c81b85f302b6171c27440058162146c03480b101be19a43478fd3010a095c04a8a8513e60a142cd80a71b5a3d4c6fd80d11c6e001402880f522921af479986ad07ae01fa042c6690d1e067c02c8085050a3d4c2ab80f50b0240947a640df81be47c42b880df070247c40cb86690d1e2a6404a8669050601ac0c88323198e2ae20c8cf25062606445544197833e28744df87c30d4e065a0dcc9bf0f7e1be42db826d03b208442be8554832f287414180950cd21a3c0358197060e0ca4161835d1455065e7928313145606462b9921081bf037c7e98aed176e0e3454c8a8513e60a0c2db859b014e41f437686ef1fb61c843c6866d1f6e149206fc19f01be3f4c53640df833e13d47e98a1d05120162046c08301b901b621b808c80d716dc1418f5680d302c40348b9701be01b40c88ac7243213ec04a8b69167a0e540be8b93172a165c26e863f032e0c1c1948b5506d20a442f78cf323da1ea43d780e90e121c4c38383f7042a340c5c781bd048a291c0c5849f086601ac0b8811902560b94041826504b2167c6fb41978d22065c7b78cad0396099c3b9853f0375065e3488b9508c216940dd851d039615345aa8cad079d0646191809507461a4404d814f159e073c2cf86e104160bd41de406d80d202c406f8b97002247c452384df00da121c56384fb16d247c45238381012a06e4183832916aa0d9c148819109c6199c2fb85f300e20724341834905da031c10281f70e0615ec38483eb03e906468f88a4706ce0c1c2438ac709f60e0427181970cce19dc0c885eb00e20b6c5c783f70e161c14829834b041d06e604a81b916aa072c13385f9037506e604a8487158e486427d8b6923e2291c1c08367061a06e40f184e30cce17ac038823f0bee40fc0dd8255037a2e3c6818b5b07ed08fe271830d05220844105823f018e1c0c2b5870904aa07d61fb8b8e83c713ec128859f168d06e65b4830d05220d9c04a9219167a2b1c1ca85ff037207640f181f505ce03740b7870b014203a48ac41b98422082c2b481cf0b0901b603480b101be2e5c2d18011012a01b419481cb037501b604a85a10b2a2b1c27d8b6923e2291c26f838116aa32b42a480a1016a02bc12484e3037201b41218b8f0bea438a121c4f30246181c1fb870b0e1e1d143a88417170a12c424a84668377084c90b820a80db19dc03685770ad2083a0dcc4e30492090c2ca80010b4616841c08647076a0a7c26981b9083e1a0a0dcc647037206ec17b820e8a930a442ca8001012a2b1c06e80bd08421b443748b8e82d31654271866702d2121e110859281bf2e5c06f850d06a22cf42438b69071e2c6410b8b9506da137431f8b930b361a4469e86570f521ec438986f3052241f45aa80a1140611e2243cb19167a2e4c5ca83a30d222b3c2d8876c81bf2e5c06f8b9316323f4c2cd85c901a20e94323849b0002129c5d282790176010402281eb044a138c03891670986115215fc3f7090d037e5c98b3d1fa6291c23c8b1906d6166c83e86ef0f1a0a0406f4109a0fa1bbc3c680df8bba2e12034c0b100d2042406f854b0b2e152457740df857e2bc483a80de8127079c21a87c90646024a15fc2bf0a9515c6536855d833e2bb22a5caed07e741d427842bfa4320fcc15f86911ea60a0c54c42bf812a1a4454c828315de13741b182bf0f2e237490542bf86462a645778389029e0afc29e877315510fce2a483f3050641d40cf8a1c87e70e2c0cf84dd06c6482c18387790f6a1a9c04a869120ea287415f8a2b0ee607541f9814f147115260cf907514dd0426034850d103a04245d9868d1656151e1428f5289070cf47a9410980d20d4408441f997621a447a983af1ede0c8c1948b7b03f22d82084c10915da04245938b4b00d22ec440e80b1089705f410b827f0712137431f835f066e3d442b8819f0f521ec453687130de60a8c919818516c10cf61d78f6e821301a41a88069103a143408480b08407067c53741858142280a084c6911a7a34fc04a8de5030a067c0848203060a0ca446e8f6e84071e5c1508cad04062bf419e8b4c8213067c0c48323153201645778389091204220c2cd3f1a7a06143cb8361195a0c141018afd09122d321b0c3291ede0c3c1758a38860b2d8c5848cad066e2cc2162c797054232b41018afd169a07e459b420386ba0a0c84387211fba1de459488b116f9061604a8de506463dbc18981099ede0e8c567814f0b6214a408481d31dd200b40e386dd0d5e0b142158e5a82132d8c1828b3080d304240348aed23e213c2034c10900d20612049c0cd0192024c012418595e247c406fc19f14e101a690c8068818f0e040c2408d843a0232034c0b101be01a406385311551031e0cf80de80d3031c24183610506102c39087250e0a1a8c0cf8ab908962b940348595094901a627183810cce065c2f5820300d1112e1b0840b0e461a841898607089618ec24a8ad28897160456940c78906) (ReplayFast.packedGroup 6 0x3c746f98461030e06ea09ac21703720724554411f9ffa2cac5b28b4f16fe29c410b836505220a041868c9f0e2a1bcc0cb8baa803b0074002901f003a047c2f1801e823f001400e8fd9070a0c9435a8181023e3ff466681f912ba26144a289a309ea26fc14082170b6e0dac30281350f7e1be413681db036d07e609283110c0a01c414085b7036f145c79141259572067451c411f8bc60072071c30b036d01c650e819d1531007600280e302b200745848b2b03022c4c30286fb15090076002801d06ee42ac183839d02b2038c0c0811f194a029409285b101a209e413b8ba5044a07ac0fe80dd01761b9c02080450a4e12842718071207504962cd8124837f06741cc8671147239d43de411f800a0ddc00e90ab03020c1c0ac80e3023e2aa45ae8b6516a20e6427a859b0236181433787bd0f821c34369813706aa076405e82770b6204960df80f4823f19140028377003a0e740c18b1f030204941ac821502b2038c1b2823f023e16c40fc411f823e03d211fcadd17562ddc0be84f51381047e002837721560c1c0ac859b037e047a0fcc0d30d5506fe1688581093a1e2c3c78fdb0d4219c431d86051571047e5788b7f023e0af45d74181800a05fe1bb8ab2828f2aa40ce8a2a814b2b740ce8a5c803b07e40718005003a2a145548a9915ba2bc45fc85b70b36085c1b2837715662ae41858291173a18144dd87bb0f7a1efc0a386ed0fe61c342f685f120fa12d40bf818105ce02942c481b2803b038c0fc800506ee2acc00e8b0915fa2cac5898b9d0c0a1ef43868356803b00141bb8ab301c606740be81f9003a28745158a71037e28e200ec1f901c6409c0508b1f000a0ddc5598125003a34e40be826f047e14b42f582430622094427a90590e7509465a78b6517560a041b282910b3632d40fa424396a22cdc5bb8b7f06ca166c200423fa04e060c1bb8ab30c8a155c888835907660c0c58841f9916e00120fbc131093e042604a8fec800b001408441a9812a0c8c0ba844902dd065e1b58a50821306144d88c0109ce04240d481f9032e155c5b48b970706139c5e7868f0c0a198c16381f683f326c45b48b5506162e5c1c184e70d1e0cb43028663098a07de2f08f7683eb0a044e141a98352061408489b10c5a30020d4c185158e04245cb84f5163226c46008b8b167a06a462e8b5483532e5c2cd902701420d943984109830a26c460085e3021206144d88c0103ea2f3c5b48189158e06a489585ff06ae2e143848581093a48da08fc39102fa13cc08f41f5830a042458c89b118022e2c2cd9027167a0a0410b85e3179e2b1c5b48391014205f40c48b1903520cb41b28291193e3db208fc3650522047a084c1851362300411e85e316322e2c59e82810b36409c050818903520d94084411f8c0e047c24b842f0e161c3c34987510966119a0f1c32717363f62002c13f0009073e04a801d163e409c10582130a9e07c418141c9957206fe3f98ca8836f0c545a841a996aa118c515419786fa12fa0c8c49507e900662ff8018830b06440c281a315b906461d38004830b06145768185150a0e9c0028185050a166c1af813f03222f3c3d383b10e4a1a8c2524191830a065c0c88aec832f061454241918b36065c1d3868f030a001409f8317180a0a14322818307060ea42ad8b1f204e17ac2a280e9014216a40c881bf0b1a2a643a98aa8832f06145768185150a166c0c283a7000a06a44f99027062e02840c8823d153106461af8272830b0e9c0d18004828306dc33f401d8706139c8da801c818f1c143498215018d030e0b7847702ed02160ba8211091a0502034c19f15510016058800500862b74034904b004d01ae1b1830907922e02034cb8b0716009c5918b8b174e2ea424482eb16b9010e00280b11fa6009a002c043158e01a40028043172a2e4c058806b0ef21ea47ed859709ba13d435f8d350b622cf4068808508360e840614085808601a45c984f5000a2e54058806b1a6a19a42cb84dd0d7e1de43d48fdb099e16cc2da85b10f621d1c346850d0109030e9078b68810b2cf40688e5b11ca025424d8de504ee2e14050805103ce105c20a8b6908120f5430480c30d821062035c36906de0db45aa8a4707b62c62021c0690cd2001434680b1008601ac576808515de0d8c26e87c70f521ecc7ed86a501a20254049811109362ae44f980a1016a02bc1f3818d15ca03a42fa849f02e10216286881d1ea60a14542406b80862bb402180690cd200143468aef0b2e2a64334828300d60b2c7a9404380d200140588043010a061408884f0830b143440e81f9164d02160428111040613743e387a91fb6133c049819f0c0a28e2088c37f017202dc0c7849b01f20512042c6690d1a143440e84f51ea60a141d783ad067a2ca4191832909ba1afc5898b090ba23ef2021c069000a02c40218b4b07e62ec440e844b164d010e27a80852096067c02140df819e0092042c6690d1a1904286881d010a067c0be82c506c20c12042c4f5033e010c04a83231ede0eac06f8313010a34d459840df9406041404cc12d02dd02165a68b2916c60614398404394de28741b18d34800b001403480b1008602143348ac701262da41c891f1148e0e0404a868f0c0a133c3dd87bd0e0a1c3415f8b8f00da2d54656836705220ba408c84e3093e198c6948170810b0014563800500d2)) (q (ReplayFast.packedGroup 6 0x250a032cae715b60194193827315060f6c7eb89f1068e0e7c57580d90f763f7430f846f15d109ce193859b04e627c4053841104e213f457487710d6a2baa139ce55140609cc574429f966618d2144c9e313f227d41cb81da820b04841218022816710dc0828a03015a02cc0da85f5011205ba121c327048509d634f83e284e70284138c217050210b41f1406580ca256a136c1131389095e24c8a4083ab06b44f841cb89b2136c4fb41af89b20f0a090c1cf024206bc0d381ad0396256c17589f0839704840d681a70396178c4fa41cb8242072c0d381ad0bc627dc1b184d905060e240138597243a482c4fc830f023a27a2090c121159206842f18a488243048456281a5034226bc1758a448243072c84b85e30242075427781a11496009c91f8531140107562f1812113d6009c208853114f9072e12b83fd024106ee04a81cb0ee607540dd4267822626ba12bce55004508ee11d828304fe2a1a11dcac9050229f20e7c1cf043a2a340d381a1165a29645084135820a280c0968134843b073c11d821d064e193489f425189b2092e8f283e28487127c11fc0951fd108760e7821d034e06b417589e4843b2a440d0821c8477073c11d81e3153a068452c8a208477073c11d81a703422cfc72a8a1484772a4454e81ad1caa27920e7c1cf12f6069454641cf8226253c0d081ce845b1b948894225a3ca187a10ec5e31429080e2488b8283b70a040ed41f187fa29120f6d07512cd076e27685b70b3640820e7c5e3126d06fe2f385d8837347943e3418d86ca0634155823a83030acc15a81bd01d2084c1e2817682b7127c37e414189c218fc1b280a7028207043d487b30e261a943db414785220e3c69b91808133491c0838098818b031413a41418b3a029c61181c0824b04a466e40ff842e166431f80ff054608b40fa40ff8c7e2a9415280fe80bf017c1dc40ff985608da078c33f22d5038e6d981531cd5022e6ed815f1f69010e1018aee800b010c3ae81810086001419280e3052a022a071c3250f9a0d247ec408b961617ec28486cd01060a5c04584e903e24842052c64505f63fe4066834c80e3130426481410bc9010e00291f1008604fc19d80a5030201c400291f100860e040dc8ca5024a181407f831b073a0edc10e80d1218a103c07a907909a216c40ad81fd0b0209c40e740a580e207840024071800a47c402181470372076c00291f100860e040f680e3037e01c45fe80f106ce3ff43208125014a067414889bb09be2bb43648703173a063463b82b083db010c0dc800523e232920dfca6d143a27cc2db81be83b700140c083811565045e0048116837300142b78180830b04fc602418180860604600411f83da020a021c0430162047c1df832704dd047e02180b103c600141c0804301622b5c0c28043016206e40ed800523e23ff41c091790c82410c1c2811f14da2bb45bd8b6106ce13d43028291061a08fa08fc005030a010c05881b903b6410c17681bd070a0cac05a80af01420e048bc91f11ffa19040028225143a2a6459b8b31023e0d9c27a8605052208fe11f866e844b3ff43208005044a2ae44f98aa9173a0d9c148830d047f1eec063c4e3018d089604a8005070226fc3dd87bd0e0a1a8411284e30c0a025400283810cce17ac11f82430bea05d4246873d16b1090e5af82f101e908fe148830d056e48e431c42258f7a1a843dd86cb16a22ddc51c836709be063427180e90cce05dc2f5848d093e2f8c0fcc73d01e9076e00285a304920cac04a81ba837300141c0804301622b5c02180b103721fb400241cf81ba10ac2138f8d1bba03ac7d341b9800a16542d1865f0cb600141c08043016245e40c2864503722bb45bd8b6105220c3464281cf175906e60588043030a00148f88ffd070245e40dc8a1d15322cdc08f8b3109ea0e64302836713820a443378215190a1eec12584d116921c140de8d07207506e6002838122f219140dc81cf89ee087c195809501ba06ec0678421039a1ffa0dcc5b7072e2f8c07a866d0b0218bc3df4185830a02c40028043037207261938fd709260efa0dcc00502b22bc40e480b5015e2ecc5bf838116ca138c0e7866716fe06e42fa849f086613dc83690e307d617820e7c00502b22d9427180b5015e2ecc137865b037217d424f8433182a0aec07b41b9861a06e20e4c005039e07243f641cf864e14241df41c982b22dfc0e480051e1a09bc32f865b093e10cc87d86e883932d941868bb3037331845d783f70e121e640c88ba2830b0014058838122f2010a0c0d1f1000904d604a816e807703245d2401d853203f48c24005800a007401d818503c62e4a01dc01d000a275c576819d0f0900760c28005172604d45938b6106ca00745d9837706562b5c55981cf16962dec5768ffd007504d60028b6113ae00745d9818517260ddc5598b7b0c0a03fe37d8aec803b00140c28b930d0a1d740028185116e2e4a002c00501fe0ddc56b801c81ff0074002837706560edc1a3846f01fd047e598830d166d03fe00e80050656073c1bb83b7070a1ad4559811f1ffa025409a818116122bf45428b13141213d407f89be83030a045988a99166e28745a28365052213d4186860509be029c642866f16921eec365849f0c42063209ac13516122bf458985b7061a18140db41359ffa04d45988b37143a2d14186859b014e) (q (ReplayFast.packedGroup 6 0x40c556909709b60f8c3d887470b32092c2558fd5154d040e0818aab155e06940e7839703b62a9a0d2c37715ad064e27781a481e316c407841818b0218d430c85d482df13bc27f4147861a0a440c0412d8b3606fa078c0d12379017e27680328077297c51b8a6314b6133450c40018076017c00084991629000601d801900be2c040008fd316362c843d9874914fa13bc58b84d709fd033e2a285fc80bf000402280cf00be00ec0658203247d033e02f803b00322b0c07a8b5316421ecc3a484ef09b21fda02fc05f0032000401d80cf09ae032c10184ff0ebe1c247e98acb16ae2e441fb8b6d003b041c869801d036a04b4044832302dd033e7e98b8c819713ac2778ac480b3123c91f403b834e016407a803b003229e45448b210f661d240008a8109ae126427f82e109da17fc5458ff3013500ee01d805f8002011608386d721a60114319403b834e017c000810721a6028402c80cf0a1a1a4401d833501962a6a067c0cf034e2b6a067c0590032033c0d3822721362a9c57081d11529033e02c80010032069c067405f80b20d4402f40cf820e426c5538ae1092204541708ab50bfe064c869801d025a06d40f980f0814f0e1c88a405f834e00047e9868d0a1a017c05387a91fb6032c57a852115cd032e14285991ea5029e1f182a280bf00ec57040599fa600060a3805f000201640d0822301a22a440658acb04e2029c09340cb8002017c0a381a10446034454880590196033c09380a70b3610440cb848d0dea03dc38e81ab0829051e02f8a43149200040688a1514020a042cd84d713d613bc07a8257056d04a60be8123028d0076094801c8477423411d4295812a495211ec499144d0006000805f0342095c02f80010342292400c805909de049c26b859b09fe1d94351823d142a0a04401423d834213bc26b84ff0ebe1c2415882950b9213ec11e8a3307220a4418687d4852b13bc27f875f1fb6068452684cf0bfe0a540e9849f086613dc63984851466046414e42958342444c526428987ee30fc15241ab87a61aa48464001a12e017c5648a7d13d600045488411024d000602f89eb09b62b2453e8289024e166c05386f10f660f8c0ea849b0002004c0d5876109fe44ac25384eb0aee0aac0e941ab8002138c26d8745082e101c0d5428980be27ac26d8ac914fa094c093859b014e48fc27f81d50ec219142718745082e025420380010a0a074c144829480bf425c02f428b89b6135c4f742898646079c92a828b04ed017e00c80590562069c0d68223024e0aec4f2828900be0af407a405f8712069c25684af09d6074c641804d05220c2402f42bd8b36135c14282b6857703d40d3805900320ac4093859b050a0aec129912b0bfe0c4c2ee858121aa1e3a15dc12709ae0ade27f87650d46177211dc4ff0ed61a9c20541ef847607ba158c2b11546068451241d383a606840d38a448563069c0d689e6855710cc24f860d0dd10a9618686070321051e1c7829109d60c342488607028e0ba42598eac8283085c0bd8140853b289414bc30d0522132a10ed1e10e1d074613f83ba822b124418682de8033178c00c81151809006600c84d51fe2135c85381e3024d006600c80c3219900662f1801880772bcc565859b0a8d006610e801901860a8401d806503e213ac0e88058843b0064061804d054200ec03281f109d6087402c8223024e10444f584ff06be10fc3b541f188b2423201dc1f10186016400c80f50446126401d404d956206b44f4403b8076074c275804d04a2075211fc23f15990a5612986e5052742940d691068517159c33041f1865207c2129c4ed04f608fe0d689f883e308fc061801900b2123424f90fd03e207460e88b2f03a9088e4fa81ad159107c624f80c300320164347875d21fa123415284fe83ab2b2c0d689f683a70754562413384a60f9a064c1130fc248fc4ac40c38542032488b81e30c5100662f18019018604cc02c41d1a47e049a099c1a70342292c52483e30f661d2427780fb84ae13fa00cd1170bc603ec0d381a1149a0e6402c80c314960a8400c806507f6049a00cc1a70342030c60280190f763f743c481268033483c88984cf1466006452240fb8542032431480c38bc604cc0e88059034e068415080c309222c2c2ca8a4901f6087414084ef09fe0a743b240fb826607440268c04818707440d081a703e2301201dc09506520e942e4912b0076034c07d80c283a30a8435a8685064e4754082413398ba078c08ac2a10193407c082402586520a4c0f384350eaa074401280c904460a2a026c329131e04342fd875d161611bc08a891902661a3c1a38297052a074c0a8804d00761e7a152c75f0ec23f6c7ee82a503822ad456d83e715c50a9655e8af707ce2ba2151c7eb15bd09ce1cc83911351096e2e286110a2108b626d84d71281072687683191672147c39b41af86e216b2082c065020a073a0d2c4910459041616e8105034a178c86683711566068424884590272186c49d84a102463a920d2c2dd020a178c4b183971b361f043a484eb092224cc26d84fe820b445c866409d813a06940d08942813b02744ad4065820a04840e78065034a0684151827307b63f5c533839f14d603643dd8fdd039206bc12d8a68854701940d281a104e6450403281a5034209cc19383951caa1ad45038a6714d6076c52d42738bc6) (ReplayFast.packedGroup 6 0x412c09384d700da29244f584ef0122003c5258cf301f61eca007c06d027a285404881271492029400080d9148a095c00783a30d3218542e180950646167c3308125023d003e048806d14660c340008127014a29244f5813d142a0364522803f09f213bc26b84ff0ec61a84219849f09c603d42c0863b0c7a17fc2f590e300ea003c22840d980020e044f584ef09ae124406384ff14661d7c3b286cf0d4613ec07a816909c60e8c1c0839505a21f4c2d8819b0d0604640bc81a90ccd031e2778491043a0fda048c06d000214c4512407187460244038823880db02940d380d913e2320c09384d7034e088c06c806d027a27941c48283077627dc07e87250d46051c25784ad0e420c4c1ae8001009a0a444f685dd0b2a031a0a3c0fd0ffa1c9a09ec13d014901b60d389f1000201b44f3411586c6483206cc127034e088c05284d700021164275921913ca0364158835d047503660d38223014a0004093921913ca0a0c27584d703e213fc08a876513ee1a8c17c80f4814b049c26b80a5149209ec5268177028e285406c87c101f71d2407d414789ae000412b84ff008e1d845198fdd028d05de052812713d605dc522800100da28920bbca4d02df135c0c9414799e6078452540a5824e069c11189f904a602940a389e504fa03620a3c1a7028e059624c89ec828f00041c681a709ae13fc08a875f13ee3f6c0f0866f0c0a0132052c001034e088c09389e7014a27c4036c06d024102960d3825313f2135c00081f109fe04543af89f71fb60a4c29c80a513c904f690c800080b313ac02c41338c1604ca08ac4dd0371044e0118266821f0e848fa410b8bde0cca053c35d014d0416011826c81fb0d7420540f1806608b2038c34300e102be24080b080df073c598406585420412027c2a100c900fe057821e806704fc089400d807e477a004c165009d000607a80330012000452c80fd003201bc07881a109de27f45028a0b141a003467940f181fa006453c89e315122a04543861f0fae1ebc3d887b30d421a8c3a484990bde13fc0c082c080df00cc004800114b203f400c80f1034213bc4fe8a05141e282c506859706d21afc69a85b113f6034403740f1806600240008a5901fa278c5448a8115162a1c30f84ed001900ce07a800109c61c5c1bb800914b203f407881a109de283c50584990066011c4fd90b313fd03c600084e30e2e0024545849909da03c2081c5b70cd503c600084e30e2e0ddc0048a5901fa2a2c543804701e103f626d84d7140903c60198a7b216629da037c39d0329002607881a1001100ee08c810e801303d4000806f01e213bc52c8019001229cc51684d90e56003624c91e48013000401d832b2366025403780f109de296400c81030012084c80c800d09320942006c0950656084c105856d0b0a14f452c8649001a127c6418a3d14c20c342cd8f68801b46cc52c8649012a0cac109820b0ada161429e839f076e05f45348289147a48b45108217072a0a048538a6102de166c3b08cb5046a3d3a004c0190002296407884ef02060e7c19583b706820cfc29b800904220034128848d02ea07242bc80fc801b192408a4009873e150c0fd901b20f2075c17e8511001a0024085813c822b160408a849f19063d9c1868a3c822b08442a98a6907ca0a241408a3d245a2882081ca2f047a0942037c00102b200ee0008629012a000419580f114b200641bb84e3017e2acc855838500de06f429b8177034200ec516834514ce04a450f403b82fa040c08a803b028e076c50b4177893e10cc0bb887d0899051e0be803b03b6286c1448a12822b0d945318a23147e166c10b8281061a0a4464f8aa4820728c40e781db145103f603983ef20a211ec64186c281e3040c1b2800114b205ec8d9832b012a1a140e580f115e617bc39587af0e0e1a840a38abb1906045457340f181e200040bd832b14b246cc34281cb012a040c07e81ab037a084c2be80f507c61ecc35287b10de61ebc350859904ea0a04117822b13ca06342f784990c7906ae1f187b10de61ebc3838365059217bc9148a8f19062a5c08ac4eb0d6503f6078800102f646cc3428a9d23661a1452c89f701ea12642088ae081e3000452c817b23661a140e5839f06560edc04a8103245a03c45798abb0bde0c3408a920715ce03a424f817681e300048d9817b073e0cac1db922d0682296434281cb012a040c07e8213041615f40f581ab0b320f8c3d886a301e217520d5cabd061a03d42c28499034a14f4574849f1d923c6c1188f6881fb00040bd810306ca06ac1f187af0f661c1c3a481bd000246cc1cf832b076e48b49288a590d0a072c04a81bf02ee042c07e80f703a305142e48ba4837f123424f84ff09d62adc2f79228835746cc1cf832b076e48b43428abd061a29640e580f5093216040d28ae9093e096c5e48f66834b12642759221054905ee00086290206000452c8377034a06ac4fa8af5153605ec2768217069e2acc55d41ab834a138c000837714b200640d5832b012a2acc03781d1091a06fc0bb406f812a084c105856d209e01bc00980dc83a300041bb8ab314b20a2c0da41bf821621f46228666836b13b401987e283570694000837702060d9452c89f9153e05ec10b828106562acc05f8abf070a0c341488c9f0e2a1bcc0cb8ae2834b069400041038002296400c8aab13ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2d540028b950bde026c2ff90070f5e1a845c98b85092a1cf2032c0010086291c5aa8005171e2b1c59e839500022e5c63c8b94809b048c36787090099011e2b3810e8087010c000800500ca01c40368001008e1572038c001000a29bc4f9838b091229b2023c313050a131c2cc810b0316148a021c00100ea000402f8043010a01940388001008e401c3da86a701fa067c5428af124322a62023c001141227cc00085ef14a600041898289008e28e43d186a701fa024c50e408580d200042ae407180be01c40328001010a01d2043c00114c90216000831306ba0e3430183c11b361eec3de8fdd0d420644042806d14ad02162f786530ba618da038c05f00ca0004038807594ca067c572407180020e340348c7900db067c5774069800229b2032c00100d228aa02fc001000901661d281d0809f1374903404d9afa32741724047892a2e62019c00118c9008e000826e803315b41804011842e1a4a000c0190002008c019804713a6041400884ef013a41d44b886bb247d011e00c801109de00cc0008059009a011c0278990808f030c023404f809e265a02cc047002206840008033003202bc277806d018624e2027c491247e07b2026c00100220064026800100660064057801109de1acc0008033003202bc0238011018e1dd44d3404d834200cc05784ef00d900660238159008e00040118033003204144ea817f1342013c07a4019808e00440198001009a47c400c877500b227344cc89a909ae031a02cc0010066011c02c8011009a1dd485e91f100320ddc8558307099e1ef4350805f032203d202fc0330caa03544d2405980b20004008803300be09cc0118983020a02744ea89d123e2076c4b8405980be0004032801102fa00cc02691f100b226044c889cd1392267c266896e80b300cc0328059006605bc4cc8979025226a202fc17f008d016626b8193131501360d0803301e2064c4a54047808e01341a88001006600440d38c05022641d400c898d135a135c02c80c7133501660088001180a409c0508033034e26b44d9804d008e41d4273921f163e25ac2cd84d70306191c02c8417080e172427d84d301ca058a02cc001006600440d389ad0226135c27787450ec21462026c001006600440d389ad1366044c60284ef00ca25f44c6907512d60d940269241136901362cd90270142124422b4047802200cc00081a7135a044c0b789b6802300040118033009a01644ad84eb002241d4355894d008e05640648960808f0334000803312c600cc4ac84d70046256c3f081e90c0609dc2d8866a80230004019802300b2256c275895f12b224cc02381590021011e0008059006624cc011895b09d6257c4ac8047002325843f08010808f00cc4b1895909ae0ddc3f080471566254a02cc04d0002008c019895912b6257c602895520ea2534142805f12c2016407a405f800200cc83a894d0046256c275895909ae409c58f80ad0202021c3f0812d0b621d3a026c001004600cc026895912b6257c4a784d709d601c402f803312b2135c011895b02b21f844b18603020501c60008033129e257c4ac804d180a255483a838906ba07bc4a6859b00e214344b08cb101fe0cda038c03312b2409c3f080a1053501b6359894880bf1acc4b0404d80ca2542024c17302ea022407b401189b60892007d02b0b7e0a32000c0f500be000490c805f00020f3424c800f09b60044150812109d613fc3b08fdd009a0b640248084809b13ac00784db093206840c48001044613fc3b186a1009a181c0c8830703750126008800100be0c740384011801e06840d6849900be062415882230b0200440ea85ef200e40cc3d780cb0d42047431e830d0099004600781a10312088c2c0800105620d9c24c84db0702049c008804d061a0a440d2804903a50046000801100bf03d4007800100be01d40368373225a263c46481a115ea2afc0488aae80db01b403ac05f00ea0f44000407589da017c00784db0932011c27f87611fba01d4042c189000206b40d081d51562401c7f582b1021a17ac1bc4075801e136c0238001001e06b40d081e11561017e02f86290002017c8968075001e02141b981a1157e02442988aae8123068457185810932136c1b3830d05220694575804989c6127c21980490bd618f43cd87a10e0a1d143a482b509fe03a40c584ab078e113a024c4e308a201242264085801e068457a407580be0004896800f0342126400784db036a2aec0278ade80bf01b4007849900bd01b60078189034208fa02fc4db035a0684564805f1521013e26b8499008d00ee06e80f9007e037a007c03b0002003c1e686288077000400791f102b244b4036803b068a29d41c8860524361ef438686a103c628b4148830d052e0b9c08c81d906560254042403b80da13bc000800f23e244b403a804f0122135c052832b012a00ec4008a1280770a5c01d8046814b003c0368075009e024426b8001007e47c40ac912d147e031c535832b012a127c8f4815a8123000400791f102b244b41b98a19146e298c4df8605061a1ef4350832b012a410c1a484d1149e43943398b750c75013e000807500da13bc8f881cf0122135c05289bf0f821d2427f823d0922013a052c001001e47c40ac81e3146102462988a2880eb00041e8800e80db000400791f102b244b44fc89e905160594023400f8002) (ReplayFast.packedGroup 6 0x254058404f809e064a044c5df011237bc1188e06811308bc1198eda80cb03f409e831500c9021622a85750a0d01a61d38690803b013c057801d0396065200ec04f015e17bc0568bbd01821ea438480950342007406383f703020c8c04c401d809e02bc0568001077606840be85ef177a1ebc38387a9062600741b4863f000a06943978713051e0a442458180809f00740278195000a06940448181007e131c3d491b3010a068438484f907ee031a027c2a1011201a40c085ef0342067406484e522c6032c074804e81130074052819501123122052c1a1033a1dd4064408989f6021200ec01d0192056c0618089003a032480387a91fb603140c0839b064245e419f81a116ce133c05280c6818b483c0d040c3803a030606480b3815e067c0d0401d8342022400e8375019613746388ab3030100760d080af003a068c0ca401d803a02b626e80ca803b0224638801d030102163428193073e3f6403785ef065600fc42a80c9000a06943ab87b10d461ebc350859901960ae40748225091a02142c0829f05a1029e0958192814b04c4817409386c60db407c407582fe181406c406983020c34037403b8076060a026c05b1fca07ea01fc1d7009a0304052812900ea00fc086830b033a01a41ba84e51fa202b407484dd245d01d60928129007e08aa026c075007e04340f58128807f0134194807500be0cac34881250252041c01f406b874a0544062404d809a024c01f404d809a01d40498125027e0624059816903d204a2026c093024a075c1b1863f018202941c3806b05220c24088806920ea03c40f087a90f5e1ed438386a7014e0ee406183a5025205f438982150e5e01342f585af02d104460c4803e812701ac06080a5073e1ad442a819100d20dbc7eb80750522401c2f7830d18da1ebc07487070d4248a40de8095044a0f14109406b83ae024c03581690182029400280f106a602b2035c0c1014a024c03580c30252076c01f811101e2342c0f0c1d7038202b20edc06b01860e7405f406b80d6017c00280f104fe2fbc092406b8282017c09280c1014a024c1c98191000a03c410b803f016601d40da806a828304d491d8022826b017c34340c18252075c0f0806903b604d41cd900f01e208740618395018201d40a080ac8183030409a41e183b604d41cd8854826b017c0ed81250d2204a401f81a3021a04d40f041db845a04940f1812900be1a340ed810d063a078401f41db845a076c092422d83c60c8408681290736017c343819d207a01a20f1c1e3063e04920f1c12900be0e9c11681db021a1a4483881e3008508b6094831d0457068c086422786ee2e7a112c32b1ffd088e0ce80b0843f04840e0811e843b0c7c1ce83b70682100a108c19d020901960328c26841f04f40ce80cc84070abc15641fb8abe44f20f9c29103e901ee02f807a83e30f2c5f3414382860bf20f7c4f51a6907b60028c0483d706742f1806883d30e2c1d38069021a017c348819103c6280c1ed80ad014203c41fd8335012616ac06141e380be0e9c34881e180ea041e02f819106c60e2c0be9075020e491c05681b50a1a03c473b80a10382144c3d88339054e0b320edc1a30251075e02f819083ab063c07c82830349074e03682830325063e1408285015d061602b807e82e3017c080416fa182133a0adc195033a0682071c0e302ba05546b9412f816202e618b8315023a178c0c2408f80be1a4201dc19f0139001605c803b209614c40b78004807f04a4034819f024900ee01d803f03a600ec01f812f0bea023c0ad40b986e600ec1db839f011b017c5f7403b865202340b780950656001405c80b706fe00ec0c7416f80be486408886870046010c09680df02de01b408e8b670135059e04e81650252187c0b1412b8186165c065408d89ee00fc0b8812f02ce17d4095808301ba023406881cd00be059c095812f010604c4127859104aa413c0ea4171812a00fc24f817103ae0fb407b41d7893e18c20eac7cb041d02361f68427011901f621d900d00fa0cfc12641d3893e01220e8c09d00da067c0c141cf86c6482a0e5c1a303410006000893c8163000405841c98002223a0dfc0011a1d06ee0008ffc8373000469c41b5800220720d6c001195906ae0008b78835300044ae41a7800225ca0d2c00115f906860008a98832b00044c2419380022d320c8c001176106360008ba883070004537418180022cda0bfc001147105ee0008b5082f300045bb417780022da20bac00116f905ce0008b2482df00045c7416980022eb20b2c00113e5058e0008adc828f000455c413d80022aa2096c001158d04a60008aec824f00045c5412580022e4a090c0011611047e0008b5c823b00045aa411380022d8a087c001139d043600089d6821700044a2410580022762081c001162504060008b2881fb000454240fb80022c8a07cc001163103c60008b2681cb000450440df8002291a06cc00114e103560008a5c819b000451540cb80022d12064c0011439031e0008b48818700045a540af80022cf2056c001174d02960008b7a813b0004577409b80022e5a049c001176502460008bb4811300045a7408580022d0203ac00116c101c606887c880db00045ca40658ab208c41198dec800b00040218a4700ca00045638005172a2d545c7806d16d20fdc808870a80db00045c780010746)) (q (ReplayFast.packedGroup 6 0x13dc008830708a6002483285ff033a050a03cc05f00f200fa010c05f007e029401080798b2e06d404e80e7016e00141118010804311640ff82090a86150429e805f01be13dc348832b016200846c48dcb1b4a365c031856507d21ce439f90550dd601e414086b88043035401a803101d605240a9811b1cde008421e841f22fd029602f803f0a86150429e850b0a1e029407786890c2e00ec0ff820901be37947898f531dd201847fd8f37084a034c757818f0b8103be05280ef007d035606a8dcb000e375a077c2090a8214f4285850f0d2203bc05883230c3a00ec06f8425084619ea01dc1b50b2e039c03680b7007503be348813f01de12847dc8f490b2e16ac0e940a5807e07fc10485430a8214f4285850f06560c7c058861d0272128407781c91d4e3a8473f8d770d0e0ecc2cd80eb09f61a0c21280a4823735e40758e9e822303fc085c5ef0f0103ce76f80eb1b1903b61678fd881cb052475440df9bca3ec40758f96819f13d406740d981b2372c6eb80071b79036606a8f8701d23df206ac10701d63e7a067c30f0c0a2dca066c807180903260758db4811b023401f401d803a064a046c1b50a1a07547a9407580be01b430f87b10de600140cb80f8808706740084025833e004600880e5000a0232008c043019a01d40bf808d004a0042062c50d010306d47a9401181920354008805f0102036406f816503060d7c0f7803e811b0044602408180220204064808780be0d42040c0110086033403a817f01020c7460240818086033402f8183007e166400880df04fe01d40bf83a304521a447928f53025e0254567814f20461dda021c07502fe00440b28c0503ee0a8400880df0086068c085407582b600fc00880df061e166400880df050a0e1c3d681ce8023033c0bf8075019a021c085830b002205640c1836905220204064838f007e059408d85ef011a086c10c815120f61ea43d787b10e121c1c35182e506ae0ad412c82650c0203cc07685d70afe06ca046c0cf02fe01d40668011007e02040648159030606ec1b482910c7e0e3c38d87b519e60352043c075019a00440ac808101920014072832b018901d688b801180220c1c046401182ca033c0bf80110522033404380750236090c0854075819e05fc04080c901b213d40088291019a46dc3e086d30f7a1c3403a813706aa09741348325036d021e067817f01b213d40088291019a46dc3e086d300ea020406480870c36048c0998d7d04ba0c94791401182b6036427a817d0c82033c0bf808101920e3c03a91b70f761ef438682e90236042c00280e502220042040c08102c20362040c0cf02fe059480f80cd0522056c04081550f5e1a8438387a90e120c342f783f7056a021c854803f02ce042c0ab90590c79059e0ad808102aa1ebc38380cf02fe407c0668291056606f40dd87b50c7e05941c8871b000a0394397832b012a3c848d4821282c30204067817f02b6055468581648103056c1ce80cf02fe0cbc198835b02220edc00283070216059408d9219010203620adc05f0305055601f877901a9033e02f80cf043a0322067c39b063e033c80780e482a3165c06a40cf863e0e6c0628fd90199031601f8281030616641148165072a06ec15080c51e3a11940678bde8287017c0b380ff086104ee05b858e823705fc08d816482633ccc7a080eb1b59029e70e8e1b01d6354204ccda101d63ca2044c131024d020603a816e80df0c8c0f392550cc215a42b384a2809f013c037407784ee3d4c10680a680cf00340d88077041207fc040806701d2041c79f80991de23c9c29f856308da14ac7a08df51e7646a428a912f1e72022429a81c50b0e0b5436a86010825019e6c88d9f1b560fc43128d9d1b5a36a42a0846d0a5646a46a68da70a2a019c8978da480cf159403181b10a6a07142c386d51fca019c30081e481031ca400687cb027636446cf8da500c615940038d9d08da353404081c4827715a4074810702763c9a04ccf3d0c4a3cfa03bc56b001a08240ff80991b22447c6ce80390a76109c6ab85850a7a14fc6d28da900ee10946d340778362157c06385870dc61bac03b918a81330264083911f0ad646a479786251e62328407f856b0b0a143c8d48035097a02c419583230c3a202c23e4099820e447c799400d82863aec0068d8105ae03a40838ebd1d72447c75b400d801a3af40a18ebb04123ad40b08098801b050c75d85331d6e00348ba414382863af482c803e82970c7c34741438286360404a80b102863604104813f1d6a05547308151029639ea0a8c4491d8600843138ec48287050c75c80eb1d6e111c73081530162050c75c80eb1d6e11b46f584471cc215040c5805f07be11148698ec3030617bc0ee80cc828715ac8128ebf1d8e04f602f8423084a06d4343800505da12842398682826303ec098907501a904c61d38189004d04ae095813104c2097474241319c2e097c710412b9d023a3c1348e18825317fc0fc412594b202c208bc1a301f9043e0778729021d04461b7836d01c904360028121200e296407240f5880a03d2083c3ff01e903fe24e80f481e30f5c07a40e987f203d202cc3a30285002e0058058818f016c0fd40c586da03fa00ac015022d007600e806e8187103407b40c18c56117422d8e92815b3a2c315845f1e7d029674e8f791b8e3e842e08f088133) (ReplayFast.packedGroup 6 0xe434b8096804300340018021005e019c003800d0a8600fc2e7802d084a3baa016c0070a8614f409e4021800e08242a1853d004204f46c740218006003404b86dd0e660082014c003005200bc0038427001a07fc104853d005a38c404191091c3e052405484251cad00b60018029005e041c0038427001a07fc2a1802d1c4638bc04b91090dba385c3578053225100b60018029005e041c0038427001a07fc2a1850b084a09dc0168f3708ea38a401e8e52805b015401b8e2b005a388201bc05504be173c05490df03462a6a016c149009900a60018007084e00340ff82090a8614f46aa8d531abe025c36a8783084a02646b040038076001c213800d03fe150c2a0853d0006389471f8e2d0462012c2128e40800700ec003800d03fe150c2a0853d00063b4c780802d006e057c0548028806f0f842be80f51f0e1d04884878f007e3a645dc85d4800700ec0288037000e00340ff85430a82142c0018057005a0134055813f02921b547f2805b08fe3cdc23a8f891dfe158c321405b9d063a5c32184a10ac611cc74d40579da2442473e805f02920664348832b0351000e01d8051000e00340ff85430a82057c0268eb1084a3b542af80030151013601683d9015500ee0038427001a07fc10485430a8214f46c18d931b7a3564118805b101e10946df4037841215046e28037000e00340ff85430a823c1c76b823100961a5201bc5410a7a3e5a014c4251f21001e00682090a86150429e850f000e00dc0148ecf1efa36dc016805501561b743578077007600a42a08007041236dc287853d0a86003401b8f7d1d9e00b405586d51fca16e47bf86dd0d5e01541048db7006a01fc0af8f7909421f7c602403b8052150400382091b6e143c29e8543001a00dc7be8ecf005a02ac36a8fe50b723dfc026831f21763e042b1877d0aa100a6006853d0a820824003803b1b7a150c6c1853f1b8201342878037007e173c6df80631b8600a43128db8805308246e08bd10aca00d4215841f0852356432186e320aa00a421e8d6c807700ec026853d0a1e15042a1800d000e00dc0ff805f0d221a1c195832500ae035c71f825d094e013a02bc5410a7a150c76980e71c06453c117801e8077017c006803f0b9e03a402680350a1e14f42a08543000e00dc0ff83070d221a1c192803b1daa018c215912b1c4a0974027403b8d0e00fc2e785410a7e15f4016823101561b5436e8fe50d5e1ae436d803b030a015c06b80e702020484327810a80af38f43a68c1d0cf2054c20f843d1c29013600382090a8237147c1853d0a82001c7cb80070a86150476b850f0a7a15042a1800d000e00dc01680ab0daa3f942dc86db1c8a10ac7cd403b9c8610ac7cc403783fe08247808d931d6200b405586d50dba42043578f0703fe3bf41048d9301d23bfc02b803f0b9e3c0c031842b1e0a38b42b08f9507d204fc22c84a0800f00340ff85430a7a001c075802f006e3acc0338f0a806f00dc003802f01d600342a1853d007e00ec37185b91f5601340344077827e01fa034c0970b9e3b7201bc0370dc600ee81a8007005e00ea01bc42b000e03ac006853d006e01a47d98fb11c9a09740ef805f00120b640da80cb24321a02034c5630efa393201bc007005e03ac00685430a7a143c03180370ac61df471380671c91018e85d8675029500de77080611c9608c404b825d0db21bfc02f8069050d001e00681ff0412150c29e850f000e36146ca8dcb014a025a003c00d03fe08242a1853d0a52001c01b80631afe365c01c8076806f00dc00682090a8614f439680211b12361c0b68bc304c600fc25085cf0886141420f8d8a804314a401c802080c7082400680070a823f9487c82d90aca190c03190e72102029c03c845909421b1c6ae4037801a07fc10485430a7a14fc05a803700fa03cc6e78d991bc202ac02e90a10daa358c7f290e70856379a05acd6f1ad635a46b98063007202ac02e86d51a9e3f94873842b1ae901f603e80b4814f15940318fe5210243e4873864300f211643c980a7085637646f4816b05c635ea053cd5d1aca05ac17180a6816b00340ff82090a8614f42878d851b2a372c01480a58daa3f943c180991b9a10ac6ad81df0c860b642b18dd12176374a04cc5cf0b0e097c2af85ba80fb00dc00681ff0412150c294800907ba1cb439a8fe50d3a00a46bf80630aca190c8738d530856362a03cc0630e3101de05586dd0e660082033c0ab009b1b74399803b8a52008600483dc801b150c00682090a8214f4010842700761234098808f06560c9402f80d70162039c03b81b51e5900ee03380991e69008601d83250656150c00681ff0412150429e802100be1a1c253804f01ba02c4026848d00ee367479681b50292054c05a80b71d1203847334077807e15f4294803900120f740c6811f0e6a14bc25b404d80ce38d46d08f29084a03ac79a403b83fe08242a0853d011e0086098842500be01da004c009064a14f402f82a1007e03c40ff82090a861504294869100763ba406f8f13038e109c21286d51cb601347e24009814a008402f8079001201f2041cd5f020e394203ec42703fe0fb427b842504ee01f4348917f0656013c831847f016204ac0a68e3480fb008c04640098a7a00c42a185410a7e15f415480e7016a02dc1f684f7083a001404180b10012442421e807c8013))) (q (q (ReplayFast.packedGroup 6 0x6a00cc2f30a22023a006c13909420032007c001001e005600182090031003e000809500be0054343808f0746000c1049079005a14440074015802a005e0008003041216140168046802b325402f808c801b005c00681aa801f0bf4005c29922b900062be803f00be002c0078001004a009c1ba8205063e0c9409d81b50a1a00ac04e8171002a05d4089817d072a32d414883650bd207d2015c05f036a0c9418f803f0c7e00ac26a84a909ba40b407d8163023e05e4050836d072a07ca015c32b01620c9418380ff00be06d401f810b0242087c8a78281042e0db42e540278002002c0078027063e0c940088037060e00d400280b0804f0044012857d0056009c018803780be027419582108063489c01f402b807e0a04013c32b01fa06740d3402580be0c9400e4015807e017c0b8828103250006007805f011e023402f800120ea0742000c00b001e00040f6853d040a00c2000c001016e08141274001860e004401f80150002009c059828300490056008803f015e049c03a8c04801f002c00a8205001e0bb491a400f802a00fc02f800f02e200ac0368285011e0202015c05f001e0274005832b020a0674008802b0881003e005805f006e003c015c1b50055003e07e8003060e15f401d81a723660c8c194810300360484004800f02e6181c1fb8c3f0c6d003e1d2800e807703f401d8441008500ee07e81a301f100de00582050006005401f8599006e3d4c774822f1c2216142b380d704ed00de01f85990057000c0058015026a023c1958585043a096c25081c9021e04e475040158a7a017c00a802b22961402015c05f05de119403540158a7a017c00a90230b4e16345a1803a802b017c0388cfb0035002e005853d041600ac01b80150082092412381cd008a037400d81450532028a020c05f05de0102022c0150a061982020c05f0d363084232858d00d600ee234801a802b00dc00a800b0e86017c346803b2422007401e8005025d005601b820b001614f401d82492422073406e90b5084e005201ecf711e4a097c77d4015811e161401680150ace19f40d6403b8016017c28640378016017c01c850c8063017c2d282210489002e005820a8043017c3ed83be8017017c00583bf0d0e0e7c27d80208017002c02f808f0062023409785ab00de006a005c543045200e4044808f007e017c908800b029e06b483a80371edd002e1148089011e00fc02f801b001601c426e8597003a3c4c7a9828304be04b408e8439013500e602f9139201d00de2cb81d0806b0044270819d041e47440a3403180be14340da8f6e804b137408a803e80370094058812f006a090400d800b012600c41d887211fba068c07e81c102c500d6012803f048202c40188033850a045a012c05f000a1a2c012803f0a1a06d40188f53050a03f40cf8045002100c60058177013604b40938fcf01f10096019805f0c36001428681b500c1002e02f806d013a02440df80250226002c018803f02ea068c082800502e20a14067403180be1a34036809d03460414002850d036a0c8c241402580be01b404e802500be1a3404e806d034604141ed850d036a0ca4241402f862a0c440bd4019805a00642c2402d8006406a014c3150221008600186b0803706e40df812c802b3d940648f60801b0304056400b86ba0da403640079f7e376c693803102ba03940a9808b1ed639c488684a10d0e1a44238877f0a21000e003800d0a7e150c001800a801b003400385430a8214f429f80151f2e3f247748039234a1b5436e8fe50d5e006c72d84270856037c7d88fc504023d4c8ca8f1280373d4c00d80df1f62080478985650c85006e2128fc5018e3c4c1008de501723e5200ac00d025e004e02f80050369003600380030a86150429e8f611ede3c9476680970daa1e0c00682011b6a03ac7b284251ee2173c01f400d9df602647b8842508560082005d1450045001e00380290006150c2a0853d0a7e142c047839f0016403c02f81b510aa11342298433001a036c009802c801712ec001808f00520e7c42a805f000e150c2a0853d0a7e142c80781b508a6003406d804101b2198405d84250aa6006c00586990d85003642a8011076e3f641a0809f005e02c404a804901ee01cc3304007807e00a400185430a7a14fc285808f0d0a0e7c42a900f036a005422182d3000e06d40188011006a003401780b0801b0254330803b01b9001e2a1853f08860b4c00885410a7a15f406d80d70026038c058849f1ff6001c006803d0971005604780030a8614fc076853d0052023c34281b500620e7c0018855002200d42a185410a7e15f428580370096127c219903b0a0a02c400a840d010a00ba025c1b500620e7c42a8011007e13ec01a84a1012a19842a9800d00760374009804b018610f2025c455098600f62d881f10406044a01dc4fb085610840688683087a491201bc0030a1600dc25080950cc2154c00340378a7a00c42a1846b093e001c05880db005f0674032402d9ff60362014c53d0a7e1a1c113868e80433d9477d8ecd00ba38e2006cedb1b1203ac76940098bde05c2003c53d0a7e3eb435b80eb1bc1000e0108029000e00340ff853d084a000c130825d1e1d000e003842703fe109413b80030012032a010c021001a000c00382090a8614a401f85cf001200b4017810722a100be2128ee2805b) (ReplayFast.packedGroup 4 0x172400d4009824a0024058400d980a002602f801522820054004800d06822b5a006c01500120e741958017017d00260088015000200fc02f804f00260254195800d2366084c0ec8687037a0e7c1db835b0012085c1408767013a05d40898291061a327c53f4009800a017c0808103024204341488009061a1972009c01522f20cfc02f81f707360c840278005000200fc04a82130032040407e8173024204341ca84f300121ea43d786cf0d42004c00e8119033602f406e850d20b2070c7dd401d807e042417f848d0251006600a800500020c8404a8213037a00340ec917906b6004401f805f0ece06d402f809d072a00fc1408217037a000411b86ed0dee09ac05e80dd20b2061c7a5401781a217248de4015802a001400d808f0b56002a00ac005011e000402f82950119003e2e886be801b000404a87008017017c001c08f01190006000856d00061612000c001040e02541048003001a017c2c2802d0ace002c3438027002e454c12280cd003a00f41df812e8017000c00085850ace145401680950412003400c84a1021e003c00a800b00b1003e0e481391d2a00e4097400d800200fc02f8095001e000c1048585005a14542b3856b05de00340138019039204e4250810f1d42173c751402780be009a006c05f001a0064013c687077e)) (q (ReplayFast.packedGroup 3 0x2001c00106f6003419280390003017c0da800900be001c3438001035e008a000c05f0a1a000c000803f00da04b4093868d0136024c26e8f53001e3efa003c00901a20e942e485ab094e09e41a0805f0a1a0024002813f000200fc04790ab03fa4164003400980160024000803f00be06d4286801320b23d2a009c03f00be0a04027802500410026002813f003e017c08080fb09ba001401f85e302424164014400380be0e9c0018009074e021a004c005007e00cc02f83a70d1a0312002c0b10012000401f805f002600140da850d011e3d4c7e285d11f7d004e002805f0a1a06d4004807b0012000401f81d5052a) (q (ReplayFast.packedGroup 1 0x4fc12040038006001409f8007180a1c4400040038002001409f8241073e000a003d0750001000e000907500220014001802f000e00d401b4007a01e) (ReplayFast.packedGroup 0 0xc0a08001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31180 : (runProg 6 (evenMask 217) (s31180,get4 s31180 0) p31180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h64 h72 h79 h80 h84 h88 h103 h104 h106 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31180 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4119,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1025 84),Z5091,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1834,Z6068,Z1834,Z1834⟩,⟨(R u60 Z3003 60),Z6994,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4315,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1205,(R (R Z5213 u79 79) u102 102),Z1205,Z1205⟩,⟨Z2236,(R Z6400 u64 64),Z2236,Z2236⟩,⟨Z3261,(R Z7320 u88 88),Z3261,Z3261⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4602 u102 102) u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1410,Z5432,Z1410,Z1410⟩,⟨(R u49 Z2490 49),Z6580,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3550,Z7592,Z3550,Z3550⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4970 u102 102),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1535 93),(R (R Z5708 u100 100) u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u60 Z2645 60),(R Z6794 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3816,Z7739,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4155 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),Z5113,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6142,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z3051,Z7064,Z3051,Z3051⟩⟩,⟨⟨Z247,Z4362,Z247,Z247⟩,⟨Z1307,(R Z5235 u79 79),Z1307,Z1307⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z6454 u88 88),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3333,Z7378,Z3333,Z3333⟩⟩,⟨⟨Z524,(R Z4703 u112 112),Z524,Z524⟩,⟨Z1445,(R (R Z5469 u100 100) u120 120),Z1445,Z1445⟩,⟨(R u113 Z2517 113),(R Z6651 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3615,(R Z7640 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u16 Z781 16),Z4996,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1590 93),(R (R Z5781 u100 100) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2769,(R Z6822 u88 88),Z2769,Z2769⟩,⟨Z3863,Z7780,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4196 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,(R Z5138 u100 100),Z1128,Z1128⟩,⟨(R u106 Z2174 106),Z6200,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7133,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4422,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1344,(R (R Z5258 u79 79) u100 100),Z1344,Z1344⟩,⟨(R u109 Z2317 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3390,(R Z7508 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u16 Z566 16),(R Z4912 u102 102),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1486 93),(R (R Z5546 u100 100) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2551 113),(R Z6688 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3654,(R (R Z7659 u64 64) u88 88),Z3654,Z3654⟩⟩,⟨⟨Z901,(R Z5019 u100 100),Z901,Z901⟩,⟨(R (R Z1658 u80 80) u88 88),Z5968,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u103 Z2829 103),Z6845,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3885,(R Z7841 u64 64),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4231 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1158,(R Z5163 u102 102),Z1158,Z1158⟩,⟨Z2209,Z6270,Z2209,Z2209⟩,⟨Z3205,(R Z7203 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z434 65),(R Z4520 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,(R (R Z5283 u79 79) u102 102),Z1370,Z1370⟩,⟨(R u45 Z2339 45),Z6541,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3498,Z7537,Z3498,Z3498⟩⟩,⟨⟨(R u16 Z584 16),(R Z4935 u79 79),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1503 29),(R (R Z5643 u112 112) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2589 49),Z6744,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3759,(R Z7696 u64 64),Z3759,Z3759⟩⟩,⟨⟨(R Z958 u20 20),Z5056,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1765,Z6010,Z1765,Z1765⟩,⟨(R u113 Z2921 113),Z6875,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4130,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1035 84),(R Z5097 u112 112),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u45 Z1880 45),Z6082,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z3012,Z7016,Z3012,Z3012⟩⟩,⟨⟨(R u72 Z172 72),Z4322,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5220 u79 79),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2240,Z6414,Z2240,Z2240⟩,⟨(R (R Z3312 u120 120) u124 124),(R Z7333 u88 88),(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨Z499,(R Z4615 u102 102),Z499,Z499⟩,⟨Z1414,(R Z5438 u112 112),Z1414,Z1414⟩,⟨(R u49 Z2505 49),Z6588,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3572,Z7598,Z3572,Z3572⟩⟩,⟨⟨Z671,Z4977,Z671,Z671⟩,⟨(R u29 Z1555 29),(R Z5716 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2705,Z6801,Z2705,Z2705⟩,⟨Z3825,Z7752,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4171 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,(R Z5118 u102 102),Z1095,Z1095⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6154,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u60 Z3060 60),Z7088,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z268 u8 8),Z4370,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1316,(R (R Z5242 u79 79) u112 112),Z1316,Z1316⟩,⟨(R u45 Z2301 45),(R Z6466 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3351,Z7383,Z3351,Z3351⟩⟩,⟨⟨Z541,(R Z4714 u120 120),Z541,Z541⟩,⟨(R u84 Z1453 84),(R Z5501 u112 112),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2522,Z6658,Z2522,Z2522⟩,⟨Z3619,(R Z7645 u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u16 Z789 16),Z5001,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u16 Z1614 16),(R (R Z5809 u102 102) u112 112),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6826 u88 88),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,⟨Z3873,Z7785,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4202 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,(R Z5144 u120 120),Z1140,Z1140⟩,⟨(R u106 Z2178 106),Z6214,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7140,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4452 u112 112),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1351,(R (R Z5264 u79 79) u120 120),Z1351,Z1351⟩,⟨(R u109 Z2321 109),Z6500,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3451,Z7515,Z3451,Z3451⟩⟩,⟨⟨(R u16 Z570 16),Z4919,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1490 93),(R Z5572 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2555 113),(R Z6708 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3677,(R (R Z7672 u64 64) u88 88),Z3677,Z3677⟩⟩,⟨⟨Z908,(R (R Z5025 u102 102) u120 120),Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5980,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u103 Z2833 103),Z6850,(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨(R Z4054 u79 79),(R Z7847 u64 64),(R Z4054 u79 79),(R Z4054 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4236 u79 79) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,Z5181,Z1167,Z1167⟩,⟨Z2215,(R Z6291 u64 64),Z2215,Z2215⟩,⟨Z3211,(R (R Z7237 u64 64) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z459,(R Z4535 u112 112),Z459,Z459⟩,⟨Z1383,(R Z5301 u79 79),Z1383,Z1383⟩,⟨Z2382,Z6546,Z2382,Z2382⟩,⟨Z3505,(R Z7560 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z600,Z4954,Z600,Z600⟩,⟨(R u29 Z1507 29),(R Z5658 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2603 113),Z6750,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3763,Z7713,Z3763,Z3763⟩⟩,⟨⟨(R u84 Z968 84),(R Z5061 u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1791 u39 39),Z6020,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2942,Z6879,Z2942,Z2942⟩,(R Z4083 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4138,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5102,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R Z1945 u40 40),(R Z6100 u64 64),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z3042,(R Z7030 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),(R Z4334 u102 102),(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨(R u29 Z1255 29),(R Z5224 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u60 Z2248 60),Z6428,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R (R Z3316 u112 112) u120 120) u124 124),(R Z7340 u88 88),(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4676 u112 112),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u60 Z1423 60),(R Z5445 u102 102),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u113 Z2509 113),Z6596,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3579,Z7625,Z3579,Z3579⟩⟩,⟨⟨(R Z719 u80 80),(R Z4982 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1565 29),Z5741,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2720 113),(R Z6806 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3829,Z7759,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4182,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,Z5126,Z1108,Z1108⟩,⟨(R u103 Z2029 103),(R Z6168 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u60 Z3067 60),Z7102,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z281,(R Z4387 u102 102),Z281,Z281⟩,⟨Z1328,(R Z5247 u79 79),Z1328,Z1328⟩,⟨(R u45 Z2306 45),(R Z6473 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3359,Z7491,Z3359,Z3359⟩⟩,⟨⟨Z548,Z4732,Z548,Z548⟩,⟨(R u29 Z1469 29),(R Z5516 u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2526 49),Z6668,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3637,(R Z7650 u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5007 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1628 u64 64),(R (R Z5864 u112 112) u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2787,Z6830,Z2787,Z2787⟩,⟨Z3877,(R Z7790 u64 64),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4210 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1145 u88 88),(R Z5151 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 Z2185 106),(R Z6232 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z3179 u64 64),Z7153,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z4474 u100 100),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1356,(R (R Z5271 u79 79) u100 100),Z1356,Z1356⟩,⟨(R u109 Z2326 109),Z6514,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3463,Z7524,Z3463,Z3463⟩⟩,⟨⟨Z574,(R Z4924 u79 79),Z574,Z574⟩,⟨(R u93 Z1494 93),(R Z5593 u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2575,Z6732,Z2575,Z2575⟩,⟨Z3722,(R Z7680 u88 88),Z3722,Z3722⟩⟩,⟨⟨(R u84 Z923 84),(R Z5043 u120 120),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5990,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2847,Z6854,Z2847,Z2847⟩,Z4063⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4246 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1192,(R Z5186 u112 112),Z1192,Z1192⟩,⟨Z2222,Z6358,Z2222,Z2222⟩,⟨(R Z3235 u64 64),Z7278,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z471,Z4548,Z471,Z471⟩,⟨Z1395,(R (R Z5306 u79 79) u112 112),Z1395,Z1395⟩,⟨(R u45 Z2394 45),Z6556,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3530,(R Z7569 u88 88),Z3530,Z3530⟩⟩,⟨⟨(R Z613 u80 80),Z4960,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5667 u100 100) u112 112),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2613 113),Z6757,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3773,(R Z7729 u64 64),Z3773,Z3773⟩⟩,⟨⟨(R u84 Z972 84),(R Z5067 u79 79),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1820,Z6034,Z1820,Z1820⟩,⟨(R u60 Z2961 60),Z6956,(R u60 Z2961 60),(R u60 Z2961 60)⟩,(R Z4102 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4146,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1056 29),(R Z5106 u102 102),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1949,Z6118,Z1949,Z1949⟩,⟨(R Z3047 u124 124),(R Z7056 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4351 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),(R (R Z5230 u79 79) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 Z2259 60),Z6440,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3320,Z7357,Z3320,Z3320⟩⟩,⟨⟨Z512,(R (R Z4694 u112 112) u120 120),Z512,Z512⟩,⟨Z1440,(R Z5459 u112 112),Z1440,Z1440⟩,⟨(R u113 Z2513 113),Z6634,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3594,(R Z7631 u64 64),Z3594,Z3594⟩⟩,⟨⟨(R u16 Z729 16),Z4990,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1569 29),(R (R (R Z5756 u100 100) u102 102) u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2749,Z6815,Z2749,Z2749⟩,⟨Z3858,Z7763,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4187,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1119,(R Z5133 u112 112),Z1119,Z1119⟩,⟨(R u109 Z2121 109),(R Z6186 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7127 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z290,(R Z4406 u120 120),Z290,Z290⟩,⟨Z1332,(R (R Z5253 u79 79) u112 112),Z1332,Z1332⟩,⟨(R u109 Z2313 109),(R Z6482 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3378,(R Z7503 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R Z561 u79 79),Z4908,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1477 29),Z5531,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2531 49),Z6682,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3644,(R Z7655 u88 88),Z3644,Z3644⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5012 u100 100) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u88 88),Z5954,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2805,Z6841,Z2805,Z2805⟩,⟨Z3881,(R Z7826 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4215 u79 79) u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1149,(R Z5156 u100 100),Z1149,Z1149⟩,⟨Z2189,Z6254,Z2189,Z2189⟩,⟨Z3183,Z7165,Z3183,Z3183⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4506,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1360,(R (R Z5276 u79 79) u100 100),Z1360,Z1360⟩,⟨(R u45 Z2332 45),Z6528,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3491,Z7532,Z3491,Z3491⟩⟩,⟨⟨Z579,(R (R Z4928 u79 79) u102 102),Z579,Z579⟩,⟨(R u93 Z1499 93),(R (R Z5612 u100 100) u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2579 49),Z6738,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3737,(R Z7685 u88 88),Z3737,Z3737⟩⟩,⟨⟨Z936,(R Z5049 u112 112),Z936,Z936⟩,⟨Z1735,Z6002,Z1735,Z1735⟩,⟨(R (R Z2864 u40 40) u64 64),Z6865,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,Z4070⟩⟩,⟨⟨⟨Z139,(R Z4251 u79 79),Z139,Z139⟩,⟨(R Z1198 u88 88),(R Z5209 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2229,Z6374,Z2229,Z2229⟩,⟨Z3245,(R Z7291 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z486,(R (R Z4572 u100 100) u112 112),Z486,Z486⟩,⟨Z1406,Z5418,Z1406,Z1406⟩,⟨(R u109 Z2420 109),(R Z6568 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3540,(R (R Z7577 u64 64) u88 88),Z3540,Z3540⟩⟩,⟨⟨Z618,Z4965,Z618,Z618⟩,⟨(R u93 Z1531 93),(R Z5693 u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2617 113),Z6774,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3799,Z7734,Z3799,Z3799⟩⟩,⟨⟨(R u84 Z1018 84),(R Z5072 u79 79),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1827,(R Z6054 u88 88),Z1827,Z1827⟩,⟨Z2990,(R Z6979 u88 88),Z2990,Z2990⟩,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4122 u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1029 84),(R Z5092 u100 100),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1838,Z6074,Z1838,Z1838⟩,⟨(R u60 Z3005 60),Z6996,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z165 u20 20),Z4316,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1210,(R Z5216 u79 79),Z1210,Z1210⟩,⟨Z2237,(R Z6402 u88 88),Z2237,Z2237⟩,⟨Z3263,Z7322,Z3263,Z3263⟩⟩,⟨⟨Z496,(R (R Z4603 u102 102) u112 112),Z496,Z496⟩,⟨Z1411,(R Z5433 u100 100),Z1411,Z1411⟩,⟨(R u49 Z2491 49),Z6582,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3563,Z7593,Z3563,Z3563⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4973,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1536 93),(R Z5711 u100 100),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2651 u20 20),Z6796,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3818,(R Z7740 u64 64),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4156 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),Z5114,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6146,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u60 Z3054 60),Z7082,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z256,Z4364,Z256,Z256⟩,⟨Z1309,(R Z5236 u79 79),Z1309,Z1309⟩,⟨(R u45 Z2297 45),(R Z6456 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3335,Z7379,Z3335,Z3335⟩⟩,⟨⟨Z531,(R Z4704 u112 112),Z531,Z531⟩,⟨(R u84 Z1447 84),(R (R Z5476 u102 102) u112 112),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u113 Z2518 113),(R Z6652 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3616,(R Z7641 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u16 Z783 16),(R Z4997 u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1592 93),(R (R Z5782 u100 100) u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2778,(R Z6823 u88 88),Z2778,Z2778⟩,⟨Z3864,(R Z7781 u64 64),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4198 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1131,(R Z5139 u102 102),Z1131,Z1131⟩,⟨(R u106 Z2175 106),Z6208,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7134,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4427,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1347,(R (R Z5259 u79 79) u102 102),Z1347,Z1347⟩,⟨(R u109 Z2318 109),Z6494,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3417,(R Z7509 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z567,Z4915,Z567,Z567⟩,⟨(R u93 Z1487 93),(R (R Z5547 u100 100) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2552 113),Z6692,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3671,(R Z7667 u88 88),Z3671,Z3671⟩⟩,⟨⟨(R Z904 u20 20),(R Z5020 u100 100),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5974,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u103 Z2830 103),Z6846,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3886,Z7844,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4232 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1160,(R Z5164 u102 102),Z1160,Z1160⟩,⟨Z2210,Z6272,Z2210,Z2210⟩,⟨Z3207,Z7210,Z3207,Z3207⟩⟩,⟨⟨(R u65 Z440 65),Z4531,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1380,(R (R Z5284 u79 79) u102 102),Z1380,Z1380⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6542,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3500,Z7548,Z3500,Z3500⟩⟩,⟨⟨Z585,(R Z4936 u79 79),Z585,Z585⟩,⟨(R u29 Z1504 29),(R Z5645 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2590 49),Z6745,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3760,Z7698,Z3760,Z3760⟩⟩,⟨⟨(R Z959 u20 20),(R Z5058 u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1787 u39 39),Z6014,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2928 113),Z6876,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4132,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z5098 u120 120),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6086,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z3018,Z7022,Z3018,Z3018⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z4327,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5221 u79 79),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2241,Z6416,Z2241,Z2241⟩,⟨(R (R Z3313 u112 112) u124 124),(R Z7334 u88 88),(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4616 u102 102),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1416,(R Z5439 u120 120),Z1416,Z1416⟩,⟨(R u113 Z2506 113),Z6590,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3574,Z7600,Z3574,Z3574⟩⟩,⟨⟨(R u16 Z682 16),Z4978,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1556 29),(R (R Z5720 u102 102) u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2708 113),Z6802,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3826,Z7754,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4172 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1096,(R Z5122 u112 112),Z1096,Z1096⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6156,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u60 Z3061 60),Z7091,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z270 u8 8),Z4374,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1321,(R (R Z5243 u79 79) u120 120),Z1321,Z1321⟩,⟨(R u45 Z2303 45),(R Z6468 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3352,(R Z7387 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z542,(R Z4716 u120 120),Z542,Z542⟩,⟨(R u84 Z1456 84),(R Z5502 u112 112),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u49 Z2523 49),Z6660,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3620,(R Z7646 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u16 Z790 16),(R Z5002 u100 100),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1618 16),(R (R Z5810 u102 102) u112 112),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z6827 u88 88),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,⟨Z3874,Z7787,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4203 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1142 u88 88),Z5146,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u106 Z2182 106),Z6218,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7143,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R Z4454 u120 120),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1353,(R Z5266 u79 79),Z1353,Z1353⟩,⟨(R u109 Z2322 109),Z6508,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3452,Z7517,Z3452,Z3452⟩⟩,⟨⟨(R u16 Z571 16),Z4920,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1491 93),(R (R Z5577 u112 112) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2556 113),(R Z6712 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3716,(R Z7673 u88 88),Z3716,Z3716⟩⟩,⟨⟨(R u84 Z920 84),(R Z5027 u102 102),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5982 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2835 u120 120),Z6851,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨(R Z4055 u79 79),Z7849,(R Z4055 u79 79),(R Z4055 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4238 u79 79) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1169,Z5182,Z1169,Z1169⟩,⟨Z2217,(R Z6292 u64 64),Z2217,Z2217⟩,⟨(R Z3232 u64 64),Z7243,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z460,(R Z4536 u112 112),Z460,Z460⟩,⟨Z1384,(R Z5302 u79 79),Z1384,Z1384⟩,⟨(R u45 Z2383 45),Z6548,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3506,(R Z7563 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z601,Z4955,Z601,Z601⟩,⟨(R u29 Z1508 29),(R Z5659 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2604 113),Z6751,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3764,Z7718,Z3764,Z3764⟩⟩,⟨⟨(R u84 Z969 84),(R Z5062 u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u103 Z1808 103),Z6024,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2946,(R Z6947 u88 88),Z2946,Z2946⟩,(R Z4087 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4139,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5103,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R Z1946 u40 40),Z6102,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z3043,(R Z7035 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u84 Z181 84),(R Z4336 u102 102),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1281 93),(R (R Z5225 u79 79) u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2249,Z6430,Z2249,Z2249⟩,⟨Z3317,(R Z7341 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u106 Z504 106),(R Z4679 u120 120),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u60 Z1426 60),(R Z5449 u112 112),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2510 113),(R Z6600 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3589,(R Z7626 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R Z720 u80 80),(R Z4986 u112 112),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1566 29),(R (R Z5743 u112 112) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2731,Z6808,Z2731,Z2731⟩,⟨Z3830,Z7760,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4183,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1111,Z5127,Z1111,Z1111⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6170,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z3072 60),(R Z7106 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4388 u102 102),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1329,(R (R Z5248 u79 79) u100 100),Z1329,Z1329⟩,⟨(R u45 Z2307 45),(R Z6474 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3372,Z7492,Z3372,Z3372⟩⟩,⟨⟨Z558,(R Z4904 u79 79),Z558,Z558⟩,⟨(R u29 Z1473 29),(R Z5523 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2528 49),(R Z6672 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3639,(R (R Z7651 u64 64) u88 88),Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5008 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1639,(R (R Z5865 u112 112) u120 120),Z1639,Z1639⟩,⟨Z2789,Z6834,Z2789,Z2789⟩,⟨Z3878,(R Z7796 u64 64),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4211 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1146,(R (R Z5152 u100 100) u112 112),Z1146,Z1146⟩,⟨(R u106 Z2186 106),Z6238,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z3180 u64 64),Z7154,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4494 u112 112),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1357,(R (R (R Z5272 u79 79) u100 100) u112 112),Z1357,Z1357⟩,⟨(R u109 Z2328 109),Z6516,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3465,Z7526,Z3465,Z3465⟩⟩,⟨⟨(R u16 Z576 16),(R Z4925 u79 79),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1495 93),(R Z5599 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2576 49),Z6734,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3724,(R (R Z7681 u64 64) u88 88),Z3724,Z3724⟩⟩,⟨⟨(R u84 Z924 84),Z5045,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1712,Z5992,Z1712,Z1712⟩,⟨Z2853,(R Z6855 u64 64),Z2853,Z2853⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4247 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1195 u88 88),(R Z5188 u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2223,Z6362,Z2223,Z2223⟩,⟨Z3237,Z7284,Z3237,Z3237⟩⟩,⟨⟨Z473,(R (R Z4556 u100 100) u102 102),Z473,Z473⟩,⟨Z1396,(R (R Z5308 u79 79) u120 120),Z1396,Z1396⟩,⟨(R u45 Z2395 45),Z6558,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3531,(R Z7571 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R Z614 u80 80),(R Z4961 u112 112),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5668 u100 100) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2614 113),Z6759,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3774,Z7730,Z3774,Z3774⟩⟩,⟨⟨Z979,(R (R Z5068 u79 79) u112 112),Z979,Z979⟩,⟨Z1821,Z6038,Z1821,Z1821⟩,⟨(R u106 Z2978 106),(R Z6971 u88 88),(R u106 Z2978 106),(R u106 Z2978 106)⟩,(R Z4103 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4147,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1057 29),Z5109,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1950 u40 40),(R Z6122 u88 88),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z3048 u124 124),Z7058,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4352 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),(R (R Z5231 u79 79) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u60 Z2261 60),(R Z6448 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3325,Z7360,Z3325,Z3325⟩⟩,⟨⟨Z518,(R (R Z4695 u112 112) u120 120),Z518,Z518⟩,⟨(R u84 Z1441 84),Z5462,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u113 Z2514 113),Z6636,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3596,(R Z7636 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z750,Z4991,Z750,Z750⟩,⟨(R u93 Z1580 93),(R (R Z5759 u100 100) u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2750,(R Z6818 u88 88),Z2750,Z2750⟩,⟨Z3859,(R Z7765 u64 64),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4188,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1120,(R Z5134 u120 120),Z1120,Z1120⟩,⟨(R u109 Z2122 109),Z6194,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7128,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4408 u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1333,(R (R Z5254 u79 79) u120 120),Z1333,Z1333⟩,⟨(R u109 Z2314 109),(R Z6485 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3382,(R Z7505 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R Z563 u79 79),Z4909,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1483 29),(R Z5532 u100 100),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2532 49),Z6684,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3645,(R Z7656 u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5015 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1655 u80 80),Z5958,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2810 u39 39),Z6842,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3882,Z7834,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4218 u79 79) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1152,(R Z5159 u102 102),Z1152,Z1152⟩,⟨Z2197,Z6256,Z2197,Z2197⟩,⟨Z3195,(R Z7166 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4510,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1362,(R (R Z5279 u79 79) u102 102),Z1362,Z1362⟩,⟨(R u45 Z2333 45),(R Z6532 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3493,Z7534,Z3493,Z3493⟩⟩,⟨⟨Z580,(R Z4931 u79 79),Z580,Z580⟩,⟨Z1500,(R (R Z5613 u100 100) u120 120),Z1500,Z1500⟩,⟨(R u49 Z2586 49),Z6739,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3739,(R (R Z7686 u64 64) u88 88),Z3739,Z3739⟩⟩,⟨⟨Z953,(R Z5050 u112 112),Z953,Z953⟩,⟨(R Z1736 u42 42),Z6004,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6869,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,Z4071⟩⟩,⟨⟨⟨Z141,(R Z4252 u79 79),Z141,Z141⟩,⟨(R Z1199 u88 88),(R Z5210 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2230,Z6378,Z2230,Z2230⟩,⟨Z3258,(R Z7308 u88 88),Z3258,Z3258⟩⟩,⟨⟨Z488,(R (R Z4576 u100 100) u120 120),Z488,Z488⟩,⟨Z1407,Z5420,Z1407,Z1407⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6574,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3545,(R Z7587 u64 64),Z3545,Z3545⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4966,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),(R (R Z5698 u112 112) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2626,Z6775,Z2626,Z2626⟩,⟨Z3800,Z7735,Z3800,Z3800⟩⟩,⟨⟨(R u84 Z1019 84),Z5088,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1828,Z6058,Z1828,Z1828⟩,⟨(R u106 Z2991 106),(R (R Z6981 u64 64) u88 88),(R u106 Z2991 106),(R u106 Z2991 106)⟩,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4123 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1030 84),(R Z5093 u102 102),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1839 u40 40),Z6076,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u60 Z3006 60),Z7002,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z4318,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1216,(R (R Z5217 u79 79) u112 112),Z1216,Z1216⟩,⟨Z2238,Z6410,Z2238,Z2238⟩,⟨Z3294,Z7328,Z3294,Z3294⟩⟩,⟨⟨Z497,(R (R Z4604 u102 102) u112 112),Z497,Z497⟩,⟨Z1412,(R Z5434 u102 102),Z1412,Z1412⟩,⟨(R u49 Z2493 49),Z6584,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3564,Z7595,Z3564,Z3564⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4974 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R (R Z5712 u100 100) u112 112),Z1553,Z1553⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6797,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,⟨Z3821,Z7748,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4167,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),Z5116,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6148,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u60 Z3055 60),Z7085,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z266,Z4366,Z266,Z266⟩,⟨Z1311,(R (R Z5237 u79 79) u100 100),Z1311,Z1311⟩,⟨(R u45 Z2298 45),(R Z6458 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3337,Z7381,Z3337,Z3337⟩⟩,⟨⟨Z534,(R Z4707 u112 112),Z534,Z534⟩,⟨(R u84 Z1450 84),(R Z5494 u112 112),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u113 Z2519 113),Z6654,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3617,(R (R Z7642 u64 64) u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u16 Z784 16),(R Z4998 u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1594 93),(R (R Z5785 u100 100) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z6824 u88 88),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,⟨Z3866,Z7782,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4199 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1138,Z5142,Z1138,Z1138⟩,⟨(R u106 Z2176 106),Z6210,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7136 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4450 u112 112),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1348,(R Z5262 u79 79),Z1348,Z1348⟩,⟨(R u109 Z2319 109),Z6496,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3422,(R Z7510 u88 88),Z3422,Z3422⟩⟩,⟨⟨Z568,(R Z4916 u112 112),Z568,Z568⟩,⟨(R u93 Z1488 93),(R (R Z5554 u102 102) u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2553 113),(R Z6700 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3672,(R Z7669 u88 88),Z3672,Z3672⟩⟩,⟨⟨(R Z906 u20 20),(R Z5023 u102 102),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5976,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2831,(R Z6847 u64 64),Z2831,Z2831⟩,⟨Z4051,(R Z7845 u64 64),Z4051,Z4051⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4234 u79 79) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1161,(R Z5178 u112 112),Z1161,Z1161⟩,⟨Z2211,Z6274,Z2211,Z2211⟩,⟨Z3208,(R Z7214 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z441 65),(R Z4533 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R (R Z5298 u79 79) u112 112),Z1381,Z1381⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6543,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3501,Z7558,Z3501,Z3501⟩⟩,⟨⟨Z594,Z4952,Z594,Z594⟩,⟨(R u29 Z1505 29),(R Z5646 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2591 49),Z6746,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3761,(R Z7704 u64 64),Z3761,Z3761⟩⟩,⟨⟨(R Z960 u20 20),(R Z5059 u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1788 u39 39),Z6016,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2933 113),(R Z6877 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4134,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5100,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6090,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z3037,Z7025,Z3037,Z3037⟩⟩,⟨⟨(R u84 Z175 84),Z4328,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5222 u79 79),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2242,Z6424,Z2242,Z2242⟩,⟨(R (R Z3314 u112 112) u120 120),(R Z7336 u88 88),(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4620 u102 102),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u60 Z1417 60),Z5442,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u113 Z2507 113),Z6592,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3575,Z7614,Z3575,Z3575⟩⟩,⟨⟨Z696,Z4980,Z696,Z696⟩,⟨(R u29 Z1557 29),(R Z5723 u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2714 113),Z6803,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3827,Z7755,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4174 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1101,(R Z5123 u120 120),Z1101,Z1101⟩,⟨(R u103 Z2015 103),Z6158,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u60 Z3062 60),Z7097,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4384 u100 100),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1322,(R Z5245 u79 79),Z1322,Z1322⟩,⟨(R u45 Z2304 45),(R Z6470 u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3353,Z7390,Z3353,Z3353⟩⟩,⟨⟨Z546,(R Z4718 u120 120),Z546,Z546⟩,⟨(R Z1462 u124 124),Z5510,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2524 49),Z6662,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3632,(R Z7647 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u16 Z793 16),(R Z5003 u102 102),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1620 16),(R (R Z5853 u112 112) u120 120),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2785 u102 102),(R (R Z6828 u64 64) u88 88),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3875,Z7788,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z87,(R Z4206 u79 79),Z87,Z87⟩,⟨(R Z1143 u88 88),Z5147,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u106 Z2183 106),Z6224,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3158,(R Z7144 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u72 Z332 72),Z4462,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1354,(R Z5267 u79 79),Z1354,Z1354⟩,⟨(R u109 Z2323 109),Z6510,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3456,(R Z7521 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u16 Z572 16),(R Z4922 u79 79),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1492 93),(R Z5579 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2557 113),(R Z6719 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3718,(R (R Z7677 u64 64) u88 88),Z3718,Z3718⟩⟩,⟨⟨(R u84 Z921 84),(R Z5028 u102 102),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5984 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2841,Z6852,Z2841,Z2841⟩,⟨(R Z4056 u79 79),(R Z7851 u64 64),(R Z4056 u79 79),(R Z4056 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4239 u79 79) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1170,(R (R Z5183 u112 112) u120 120),Z1170,Z1170⟩,⟨Z2219,Z6350,Z2219,Z2219⟩,⟨(R Z3233 u64 64),Z7244,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z462,(R Z4540 u120 120),Z462,Z462⟩,⟨Z1385,(R (R (R Z5303 u79 79) u112 112) u120 120),Z1385,Z1385⟩,⟨(R u45 Z2385 45),Z6550,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3527,(R Z7565 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z607,(R Z4956 u100 100),Z607,Z607⟩,⟨(R u29 Z1509 29),Z5661,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2605 113),Z6754,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3765,Z7725,Z3765,Z3765⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z5063 u79 79) u100 100),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u103 Z1809 103),(R Z6028 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 Z2950 60),Z6948,(R u60 Z2950 60),(R u60 Z2950 60)⟩,(R Z4088 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,Z5104,Z1042,Z1042⟩,⟨(R Z1947 u40 40),Z6106,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z3044,Z7043,Z3044,Z3044⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z4347,(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨(R u93 Z1286 93),(R (R Z5226 u79 79) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 Z2250 60),Z6434,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3318,Z7346,Z3318,Z3318⟩⟩,⟨⟨(R u106 Z505 106),Z4687,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u60 Z1429 60),(R Z5454 u100 100),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u113 Z2511 113),Z6630,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3591,(R Z7629 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R Z721 u80 80),(R Z4987 u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5745 u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2734,Z6809,Z2734,Z2734⟩,⟨Z3831,Z7761,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4184,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,(R Z5128 u100 100),Z1114,Z1114⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6172,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7111 u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4403 u112 112),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1330,(R (R Z5249 u79 79) u102 102),Z1330,Z1330⟩,⟨(R u45 Z2310 45),(R Z6475 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3373,(R Z7501 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R Z559 u79 79),Z4906,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1474 29),Z5526,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2529 49),Z6674,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3641,(R Z7653 u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5010,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1645,(R Z5868 u112 112),Z1645,Z1645⟩,⟨Z2792,(R Z6838 u64 64),Z2792,Z2792⟩,⟨Z3879,Z7818,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4212 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1147 u88 88),(R (R Z5153 u100 100) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2187 106),(R Z6246 u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3181 u64 64),Z7158,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4495 u112 112),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1358,(R (R (R Z5273 u79 79) u100 100) u120 120),Z1358,Z1358⟩,⟨Z2329,Z6518,Z2329,Z2329⟩,⟨Z3488,Z7527,Z3488,Z3488⟩⟩,⟨⟨(R u16 Z577 16),(R Z4926 u79 79),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1496 93),(R Z5603 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2577 49),Z6735,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3733,(R Z7683 u88 88),Z3733,Z3733⟩⟩,⟨⟨Z927,Z5046,Z927,Z927⟩,⟨Z1724,Z5994,Z1724,Z1724⟩,⟨(R (R Z2861 u40 40) u64 64),Z6863,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,Z4066⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4248 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1196 u88 88),(R Z5189 u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2224,Z6366,Z2224,Z2224⟩,⟨Z3242,Z7285,Z3242,Z3242⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4570 u100 100) u112 112),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1401,(R (R Z5309 u79 79) u120 120),Z1401,Z1401⟩,⟨(R u45 Z2398 45),Z6560,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3533,(R Z7575 u88 88),Z3533,Z3533⟩⟩,⟨⟨(R Z616 u80 80),(R Z4962 u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5671 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2615 113),Z6760,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3793,(R Z7731 u64 64),Z3793,Z3793⟩⟩,⟨⟨Z988,(R (R Z5069 u79 79) u120 120),Z988,Z988⟩,⟨Z1822,Z6046,Z1822,Z1822⟩,⟨Z2979,(R Z6973 u88 88),Z2979,Z2979⟩,(R Z4104 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4148,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),(R Z5110 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6130,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R Z3049 u124 124),Z7059,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4354 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1299 93),(R Z5233 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 Z2262 60),(R Z6450 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3328,Z7363,Z3328,Z3328⟩⟩,⟨⟨Z519,(R (R Z4696 u112 112) u120 120),Z519,Z519⟩,⟨Z1442,(R (R Z5464 u100 100) u102 102),Z1442,Z1442⟩,⟨(R u113 Z2515 113),Z6640,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3613,(R Z7638 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u16 Z778 16),(R Z4992 u100 100),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1581 93),(R (R Z5774 u100 100) u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2754,(R Z6819 u88 88),Z2754,Z2754⟩,⟨Z3860,Z7776,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4194 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1121,Z5136,Z1121,Z1121⟩,⟨(R u106 Z2166 106),Z6196,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7130,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z300,Z4414,Z300,Z300⟩,⟨Z1335,(R Z5256 u79 79),Z1335,Z1335⟩,⟨(R u109 Z2315 109),(R Z6486 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3385,(R Z7506 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R Z564 u79 79),Z4910,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1484 93),(R Z5537 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2549 113),(R Z6685 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3649,(R Z7657 u88 88),Z3649,Z3649⟩⟩,⟨⟨Z883,(R (R Z5016 u100 100) u112 112),Z883,Z883⟩,⟨(R (R Z1656 u80 80) u88 88),Z5962,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u103 Z2827 103),Z6843,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3883,Z7835,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4219 u79 79) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1154,(R (R Z5160 u102 102) u112 112),Z1154,Z1154⟩,⟨Z2198,Z6258,Z2198,Z2198⟩,⟨Z3196,(R Z7169 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4516 u100 100),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1368,(R (R (R Z5280 u79 79) u102 102) u112 112),Z1368,Z1368⟩,⟨(R u45 Z2337 45),Z6534,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3495,Z7535,Z3495,Z3495⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4932 u79 79) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1501 29),(R (R Z5620 u102 102) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2587 49),Z6741,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3756,(R (R Z7687 u64 64) u88 88),Z3756,Z3756⟩⟩,⟨⟨Z954,(R Z5052 u120 120),Z954,Z954⟩,⟨(R Z1737 u42 42),Z6006,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6870,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,Z4074⟩⟩,⟨⟨⟨Z150,Z4313,Z150,Z150⟩,⟨Z1200,(R Z5211 u79 79),Z1200,Z1200⟩,⟨Z2232,Z6382,Z2232,Z2232⟩,⟨Z3259,Z7310,Z3259,Z3259⟩⟩,⟨⟨(R u106 Z489 106),(R Z4586 u100 100),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1408,(R Z5426 u112 112),Z1408,Z1408⟩,⟨(R u16 Z2442 16),Z6576,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3546,Z7588,Z3546,Z3546⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4968,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1533 93),(R Z5700 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2628,Z6777,Z2628,Z2628⟩,⟨Z3806,Z7736,Z3806,Z3806⟩⟩,⟨⟨(R u84 Z1023 84),Z5089,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1832,Z6062,Z1832,Z1832⟩,⟨(R Z2994 u124 124),Z6987,(R Z2994 u124 124),(R Z2994 u124 124)⟩,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4124 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1031 84),Z5096,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1871,Z6078,Z1871,Z1871⟩,⟨(R u60 Z3009 60),Z7004,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z4319,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5218 u79 79) u120 120),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2239,Z6412,Z2239,Z2239⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R Z7332 u88 88),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4608 u102 102) u120 120),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1413,Z5437,Z1413,Z1413⟩,⟨(R u49 Z2497 49),Z6586,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3566,(R Z7596 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4975 u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),(R Z5715 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2682 49),Z6799,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3823,Z7749,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z35,(R Z4170 u112 112),Z35,Z35⟩,⟨Z1091,(R Z5117 u100 100),Z1091,Z1091⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6150,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u60 Z3056 60),Z7086,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z267,Z4368,Z267,Z267⟩,⟨Z1315,(R (R Z5238 u79 79) u102 102),Z1315,Z1315⟩,⟨(R u45 Z2299 45),(R Z6460 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3339,(R Z7382 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z536,(R Z4708 u112 112),Z536,Z536⟩,⟨Z1451,(R (R Z5499 u112 112) u120 120),Z1451,Z1451⟩,⟨(R u113 Z2521 113),Z6656,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3618,(R Z7643 u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u16 Z787 16),Z5000,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1606,(R (R (R Z5807 u102 102) u112 112) u120 120),Z1606,Z1606⟩,⟨(R Z2782 u120 120),(R Z6825 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3868,Z7783,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4200 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1139,(R Z5143 u112 112),Z1139,Z1139⟩,⟨(R u106 Z2177 106),Z6212,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7138,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4451 u112 112),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1349,(R (R Z5263 u79 79) u112 112),Z1349,Z1349⟩,⟨(R u109 Z2320 109),Z6498,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3427,(R (R Z7511 u64 64) u88 88),Z3427,Z3427⟩⟩,⟨⟨Z569,(R Z4917 u120 120),Z569,Z569⟩,⟨(R u93 Z1489 93),(R (R Z5555 u102 102) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2554 113),Z6704,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3675,(R Z7671 u88 88),Z3675,Z3675⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z5024 u102 102) u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5978,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u103 Z2832 103),Z6849,(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z4052,Z7846,Z4052,Z4052⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4235 u79 79) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1165,(R Z5179 u120 120),Z1165,Z1165⟩,⟨Z2212,Z6284,Z2212,Z2212⟩,⟨Z3209,(R Z7228 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z455,(R Z4534 u112 112),Z455,Z455⟩,⟨Z1382,(R (R Z5299 u79 79) u120 120),Z1382,Z1382⟩,⟨(R u109 Z2365 109),Z6544,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3503,Z7559,Z3503,Z3503⟩⟩,⟨⟨Z599,Z4953,Z599,Z599⟩,⟨(R u29 Z1506 29),(R Z5653 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2602 113),Z6748,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3762,Z7712,Z3762,Z3762⟩⟩,⟨⟨(R u84 Z967 84),(R Z5060 u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1789,Z6018,Z1789,Z1789⟩,⟨(R u113 Z2934 113),Z6878,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4082 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4136,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5101,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1943,Z6094,Z1943,Z1943⟩,⟨Z3038,Z7029,Z3038,Z3038⟩⟩,⟨⟨(R u72 Z178 72),(R Z4332 u100 100),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1254,(R Z5223 u79 79),Z1254,Z1254⟩,⟨Z2247,Z6426,Z2247,Z2247⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),(R Z7339 u88 88),(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z502,(R Z4675 u112 112),Z502,Z502⟩,⟨(R u60 Z1420 60),Z5443,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u113 Z2508 113),Z6594,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3578,Z7623,Z3578,Z3578⟩⟩,⟨⟨(R Z718 u80 80),(R Z4981 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5738 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2719 113),(R Z6805 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3828,Z7757,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4176 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,Z5125,Z1107,Z1107⟩,⟨(R u103 Z2022 103),Z6160,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z3066 60),Z7100,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4385 u102 102),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1327,(R Z5246 u79 79),Z1327,Z1327⟩,⟨(R u45 Z2305 45),(R Z6472 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3357,(R Z7391 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z547,Z4730,Z547,Z547⟩,⟨(R u29 Z1468 29),(R Z5512 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2525 49),Z6666,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3633,(R Z7649 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u16 Z796 16),Z5006,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1623 16),(R Z5856 u112 112),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R Z2786 u102 102) u120 120),Z6829,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,⟨Z3876,Z7789,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z88,(R Z4207 u79 79),Z88,Z88⟩,⟨(R Z1144 u88 88),(R (R Z5148 u100 100) u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 Z2184 106),Z6228,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3175,Z7152,Z3175,Z3175⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4466,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1355,(R (R (R Z5268 u79 79) u100 100) u102 102),Z1355,Z1355⟩,⟨(R u109 Z2324 109),Z6512,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3460,Z7522,Z3460,Z3460⟩⟩,⟨⟨Z573,(R Z4923 u79 79),Z573,Z573⟩,⟨(R u93 Z1493 93),(R Z5580 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2558 113),Z6731,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3719,(R Z7679 u88 88),Z3719,Z3719⟩⟩,⟨⟨(R u84 Z922 84),(R Z5042 u112 112),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5986,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2844,Z6853,Z2844,Z2844⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4240 u79 79) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1172,(R Z5185 u112 112),Z1172,Z1172⟩,⟨Z2220,(R Z6354 u88 88),Z2220,Z2220⟩,⟨(R Z3234 u64 64),Z7260,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z465,Z4547,Z465,Z465⟩,⟨Z1394,(R (R Z5305 u79 79) u112 112),Z1394,Z1394⟩,⟨(R u45 Z2386 45),Z6554,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3528,(R Z7567 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R Z612 u80 80),(R Z4957 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1510 29),(R Z5666 u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2612 113),Z6755,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3767,(R Z7726 u64 64),Z3767,Z3767⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z5064 u79 79) u102 102),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1815 u100 100),Z6030,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u60 Z2959 60),Z6950,(R u60 Z2959 60),(R u60 Z2959 60)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4143,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),(R Z5105 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1948 u40 40),Z6114,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z3046 u124 124),Z7055,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4350 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),(R Z5229 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 Z2252 60),Z6438,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3319,Z7355,Z3319,Z3319⟩⟩,⟨⟨Z506,Z4691,Z506,Z506⟩,⟨(R u60 Z1432 60),(R Z5455 u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u113 Z2512 113),Z6632,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3593,Z7630,Z3593,Z3593⟩⟩,⟨⟨Z722,Z4989,Z722,Z722⟩,⟨(R u29 Z1568 29),(R Z5746 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2748,Z6813,Z2748,Z2748⟩,⟨Z3854,(R Z7762 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4186,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1117,(R Z5129 u102 102),Z1117,Z1117⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6178,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7117 u64 64) u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4404 u112 112),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1331,(R Z5252 u79 79),Z1331,Z1331⟩,⟨(R u45 Z2312 45),(R Z6478 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3375,(R Z7502 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z560 u79 79),Z4907,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1475 29),(R Z5527 u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2530 49),Z6678,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3642,(R Z7654 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5011,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5939,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2796,Z6839,Z2796,Z2796⟩,⟨Z3880,Z7825,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4213 u79 79) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,(R Z5155 u100 100),Z1148,Z1148⟩,⟨(R u106 Z2188 106),(R Z6247 u88 88),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z3182 u64 64),Z7163,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R Z4496 u112 112),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1359,(R (R Z5275 u79 79) u100 100),Z1359,Z1359⟩,⟨(R u45 Z2331 45),Z6524,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3489,(R Z7530 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4927 u79 79) u100 100),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1497 93),Z5606,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2578 49),(R Z6736 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3735,(R (R Z7684 u64 64) u88 88),Z3735,Z3735⟩⟩,⟨⟨Z934,(R (R Z5047 u112 112) u120 120),Z934,Z934⟩,⟨Z1725,Z5996,Z1725,Z1725⟩,⟨(R Z2862 u64 64),Z6864,(R Z2862 u64 64),(R Z2862 u64 64)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4250 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1197 u88 88),(R Z5208 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2225,Z6368,Z2225,Z2225⟩,⟨Z3244,(R Z7286 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4571 u100 100) u112 112),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1404,(R Z5312 u79 79),Z1404,Z1404⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6564,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3536,(R Z7576 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R Z617 u80 80),Z4964,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1530 93),(R (R Z5675 u102 102) u112 112),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2616 113),Z6772,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3794,(R Z7732 u64 64),Z3794,Z3794⟩⟩,⟨⟨(R u84 Z1017 84),(R Z5071 u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1826,Z6050,Z1826,Z1826⟩,⟨(R u106 Z2989 106),(R Z6978 u88 88),(R u106 Z2989 106),(R u106 Z2989 106)⟩,(R Z4106 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4151 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),(R Z5111 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6134,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R Z3050 u124 124),Z7063,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z244,(R Z4356 u120 120),Z244,Z244⟩,⟨Z1304,(R Z5234 u79 79),Z1304,Z1304⟩,⟨(R u106 Z2272 106),(R Z6451 u88 88),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3331,Z7365,Z3331,Z3331⟩⟩,⟨⟨Z522,(R Z4702 u112 112),Z522,Z522⟩,⟨(R u84 Z1444 84),(R (R Z5468 u100 100) u112 112),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u113 Z2516 113),Z6648,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3614,(R Z7639 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u16 Z780 16),(R Z4993 u102 102),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1583 93),(R (R (R Z5779 u100 100) u112 112) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2757,(R Z6820 u88 88),Z2757,Z2757⟩,⟨Z3861,Z7777,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4195 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,Z5137,Z1127,Z1127⟩,⟨(R u106 Z2173 106),Z6198,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7132,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z321 u8 8),Z4418,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1343,(R Z5257 u79 79),Z1343,Z1343⟩,⟨(R u109 Z2316 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3388,(R Z7507 u88 88),Z3388,Z3388⟩⟩,⟨⟨Z565,(R Z4911 u100 100),Z565,Z565⟩,⟨(R u93 Z1485 93),Z5540,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2550 113),(R Z6687 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3651,(R Z7658 u88 88),Z3651,Z3651⟩⟩,⟨⟨Z900,(R (R Z5017 u100 100) u120 120),Z900,Z900⟩,⟨(R (R Z1657 u80 80) u88 88),Z5966,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2828,Z6844,Z2828,Z2828⟩,⟨Z3884,(R Z7836 u64 64),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4220 u79 79) u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1155,(R (R Z5161 u102 102) u120 120),Z1155,Z1155⟩,⟨Z2199,Z6260,Z2199,Z2199⟩,⟨Z3198,Z7181,Z3198,Z3198⟩⟩,⟨⟨(R u1 Z408 1),(R Z4519 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,(R (R (R Z5281 u79 79) u102 102) u120 120),Z1369,Z1369⟩,⟨(R u45 Z2338 45),Z6536,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3496,Z7536,Z3496,Z3496⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4933 u79 79) u120 120),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1502 29),(R Z5638 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2588 49),Z6743,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3758,Z7688,Z3758,Z3758⟩⟩,⟨⟨(R Z957 u20 20),(R Z5053 u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6008,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2893,Z6872,Z2893,Z2893⟩,Z4075⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4314,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1203,(R (R Z5212 u79 79) u100 100),Z1203,Z1203⟩,⟨Z2235,Z6386,Z2235,Z2235⟩,⟨Z3260,Z7313,Z3260,Z3260⟩⟩,⟨⟨Z491,(R Z4599 u102 102),Z491,Z491⟩,⟨Z1409,(R Z5427 u120 120),Z1409,Z1409⟩,⟨(R (R Z2456 u40 40) u64 64),Z6578,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3547,Z7590,Z3547,Z3547⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4969 u100 100),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1534 93),(R Z5701 u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u60 Z2639 60),Z6793,(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3811,Z7737,Z3811,Z3811⟩⟩,⟨⟨(R u84 Z1024 84),Z5090,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1833,Z6066,Z1833,Z1833⟩,⟨Z2999,Z6992,Z2999,Z2999⟩,Z4118⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31180 ok31180)
