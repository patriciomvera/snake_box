import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s40577 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408175) (lf 1044913185855307790) (lf 57349)) (node (lf 3154485291) (lf 13691543628) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035269) (lf 9371864818334892130348) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388489) (lf 1130517866820010022) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885787659) (lf 3228003) (lf 7674593222366639472676) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 95667175669776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418129) (lf 9371954894725486215220) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194287) (lf 1130531063778312272) (lf 16175194287) (lf 16175194287))) (node (node (lf 1225023080250834952) (lf 963859940119330832) (lf 891820490170613828) (lf 1225023080250834952)) (node (lf 65424633258023) (lf 8855247890182446678046) (lf 65424633258023) (lf 65424633258023)) (node (lf 190221820510282) (lf 131955086458956) (lf 190221820510282) (lf 190221820510282)) (node (lf 134706416615636) (lf 936838887815544840) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 55528357437477) (lf 1008913530458210348) (lf 1153035867104346182) (lf 55528357437477)) (node (lf 12953559217) (lf 7822230227550390878248) (lf 12953559217) (lf 12953559217)) (node (lf 1892515) (lf 140747891376140) (lf 1892515) (lf 1892515)) (node (lf 3482023) (lf 96766418665484) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335431) (lf 3506491) (lf 114354578456596) (lf 1335431)) (node (lf 1351139264859291684) (lf 1080987068958376032) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 59928820162573) (lf 100067235512366) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 114361021718608) (lf 15906726059) (lf 15906726059))) (node (node (lf 5167521805) (lf 3244399) (lf 1044925280483213348) (lf 5167521805)) (node (lf 132503030833297) (lf 9371810759746200797200) (lf 132503030833297) (lf 132503030833297)) (node (lf 16175079633) (lf 8855446061760190873654) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792662138960) (lf 140754334580840) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5704425491) (lf 783715955963707422) (lf 1108015262517346412) (lf 5704425491)) (node (lf 31339772813353) (lf 8855337962174994251806) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305037) (lf 9372026976508780085344) (lf 15101305037) (lf 15101305037)) (node (lf 140204310323383) (lf 127555160834056) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1368103) (lf 11677491246) (lf 1153055658985029712) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 7822320299542938452008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 16844505108) (lf 7852564517) (lf 7852564517)) (node (lf 3408145) (lf 1098975075497836556) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 96768163627030) (lf 2483200005)) (node (lf 103915460010125) (lf 6641539514444890226704) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629901) (lf 9371900848231422787630) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315497005) (lf 138002668585016) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891447050372) (lf 3187075) (lf 1153049058962374692) (lf 918828891447050372)) (node (lf 12282405043) (lf 131951059927056) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 8855392024062220468288) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347121) (lf 747674506507681800) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1269907) (lf 783718705078321192) (lf 140751447654456) (lf 1269907)) (node (lf 2056383) (lf 117658348077086) (lf 2056383) (lf 2056383)) (node (lf 1826975) (lf 138001863180296) (lf 1826975) (lf 1826975)) (node (lf 25502318700) (lf 1071964470836232200) (lf 25502318700) (lf 25502318700))) (node (node (lf 127004935774343) (lf 1008906383028650038) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630279) (lf 9371909852132142661672) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 137999849668630) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 1153051256375050252) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764917767) (lf 3539285) (lf 140750642249750) (lf 4764917767)) (node (lf 1360147563759878158) (lf 6420241635954756255760) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 16040681615) (lf 7822284277342989189172) (lf 16040681615) (lf 16040681615)) (node (lf 69826572574827) (lf 1130533261996294212) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671497359) (lf 92369916026920) (lf 140748628885542) (lf 10671497359)) (node (lf 11363716797751741530148) (lf 7822194193255813709854) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14967038151) (lf 8265096218100487585864) (lf 14967038151) (lf 14967038151)) (node (lf 16577896691) (lf 107756703088648) (lf 16577896691) (lf 16577896691))) (node (node (lf 1581201) (lf 1080956280485314600) (lf 8707800059272789360708) (lf 1581201)) (node (lf 12819292335) (lf 94569274638376) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 137998104690700) (lf 843877) (lf 843877)) (node (lf 141304291786944) (lf 1108013059601661960) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 31338833158153) (lf 12885426211) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874311) (lf 100067101294636) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 138000521789476) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 738668407972724750) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155655) (lf 3277107) (lf 1153035863346249742) (lf 155655)) (node (lf 11745468587) (lf 1144026468625399884) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 117659287601196) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 1130533259983028262) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11476770955) (lf 3178857) (lf 96768029556772) (lf 11476770955)) (node (lf 132503030849709) (lf 8855247882485865283600) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192721) (lf 7527136373262611120182) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718439) (lf 1130537660848177232) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940559) (lf 1080953530431176720) (lf 936857585956028486) (lf 14026940559)) (node (lf 11437512781245968695334) (lf 100066161770526) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 2056413) (lf 117661971955796) (lf 2056413) (lf 2056413)) (node (lf 134705476960436) (lf 140748494503944) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 99517413531813) (lf 13087637548) (lf 9076861042636729712710) (lf 99517413531813)) (node (lf 1153027620231151792) (lf 7379517376979811090472) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990851) (lf 747682759824424974) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 7231862344203410636812) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3408193) (lf 1044949469739221012) (lf 1597579)) (node (lf 97318390292645) (lf 15033983072) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 9371810776238875213870) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 129754184507500) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017446539126980612) (lf 3408241) (lf 8560172045895129923620) (lf 81000834017446539126980612)) (node (lf 132504104607889) (lf 109960827043856) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178579089) (lf 7527172407557188288576) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107217) (lf 1108015261108060268) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10182981059645083369476) (lf 918823944785068062) (lf 140753864360052) (lf 10182981059645083369476)) (node (lf 1405154423445291048) (lf 7896125284738862252062) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 6510338135) (lf 137998104625160) (lf 6510338135) (lf 6510338135)) (node (lf 1144050111280365750) (lf 17181310984) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 30239724199943) (lf 864790088797028387) (lf 1153056760107286632) (lf 30239724199943)) (node (lf 125907840344261) (lf 9371846801737359360040) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 16844783636) (lf 15638241477) (lf 15638241477)) (node (lf 3195157) (lf 936825693676175372) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 107763951239190) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 8855148803294062952464) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132620) (lf 9371909855430677545006) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 138004547862584) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25839664226315) (lf 3416479) (lf 1153055656032239652) (lf 25839664226315)) (node (lf 16308953267) (lf 6420223629252828135454) (lf 16308953267) (lf 16308953267)) (node (lf 16443416787) (lf 8855401031261475225664) (lf 16443416787) (lf 16443416787)) (node (lf 132506789224625) (lf 936825693675814920) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 19059081228) (lf 900812295390167080) (lf 1099008059235991608) (lf 19059081228)) (node (lf 1400987) (lf 9371954882630858309662) (lf 1400987) (lf 1400987)) (node (lf 23623114846) (lf 127553751547912) (lf 23623114846) (lf 23623114846)) (node (lf 210015244632158) (lf 936857579513495560) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 6715398561535624495238) (lf 12214362166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736550504384708614) (lf 131952670539816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927719) (lf 138001863180310) (lf 7449927719) (lf 7449927719)) (node (lf 3408159) (lf 747675606019391502) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 1071965570347876374) (lf 13356032135)) (node (lf 97318524477583) (lf 7527046280379342618640) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978771065159878) (lf 105565196386356) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 69826438324271) (lf 140750642962500) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10671480967) (lf 774708755769425936) (lf 9002947947960004640806) (lf 10671480967)) (node (lf 1098981675319574692) (lf 94568603549726) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101255893) (lf 123158724870216) (lf 15101255893) (lf 15101255893)) (node (lf 16577880243) (lf 130849265844232) (lf 16577880243) (lf 16577880243))) (node (node (lf 1335331) (lf 783720904101576748) (lf 8707908145663846449220) (lf 1335331)) (node (lf 17114325167) (lf 7084333443002902364200) (lf 17114325167) (lf 17114325167)) (node (lf 843811) (lf 138000521592844) (lf 843811) (lf 843811)) (node (lf 141303352131776) (lf 140753461166088) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10920724715757726105608) (lf 918844288233209928) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535120437257) (lf 7896071249239915102252) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454227529) (lf 1130531060825522212) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326247) (lf 792724803412082702) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 1153055654555844622) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 1144030864524427348) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 131952938975276) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110232232) (lf 140748629696550) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13624500363) (lf 3342697) (lf 1044931881579905060) (lf 13624500363)) (node (lf 106114751783057) (lf 7527091316375616405520) (lf 106114751783057) (lf 106114751783057)) (node (lf 12396716473473078722576) (lf 109963377180726) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9372026984762366017710) (lf 140754334384208) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 114910844559501) (lf 9664225296) (lf 1062963873080770640) (lf 114910844559501)) (node (lf 135802505322663) (lf 8265006123018195828766) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056415) (lf 9371954912317672259668) (lf 2056415) (lf 2056415)) (node (lf 65428660084791) (lf 936839987327189000) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 125906229469349) (lf 864786796906020910) (lf 9003056057440805912656) (lf 125906229469349)) (node (lf 680003) (lf 8855256902879259574312) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 1130511268139532302) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 9002749775282748817420) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3522881) (lf 140753863868436) (lf 1089541)) (node (lf 130303739125925) (lf 16107044931) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 7822338317239982850094) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742765) (lf 134152231018612) (lf 7315742765) (lf 7315742765))) (node (node (lf 95117487743109) (lf 3178869) (lf 7674737337554715590692) (lf 95117487743109)) (node (lf 8855301943827497320592) (lf 9371864802941729341456) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16309199059) (lf 109964048269376) (lf 16309199059) (lf 16309199059)) (node (lf 132507192074417) (lf 1130537662861443182) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 47830836371463) (lf 1008913529518686238) (lf 1044942872669356088) (lf 47830836371463)) (node (lf 1564861) (lf 9371864810638310735902) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 16844505096) (lf 6376054815) (lf 6376054815)) (node (lf 9372058511608756486326) (lf 127550328602632) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88859811084653856798556166) (lf 1008913530995081268) (lf 1153056760375722092) (lf 88859811084653856798556166)) (node (lf 117111747289221) (lf 8855355982071061905448) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 138004279394324) (lf 15906676901) (lf 15906676901)) (node (lf 3211543) (lf 7674728317161321299980) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1006706695) (lf 3244363) (lf 17181310998) (lf 1006706695)) (node (lf 8707709976289488437388) (lf 6420223621556246741008) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027415695) (lf 131953073193006) (lf 14027415695) (lf 14027415695)) (node (lf 130307497500845) (lf 138005219033144) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 25840603750411) (lf 3539325) (lf 936845490657034278) (lf 25840603750411)) (node (lf 31339638579237) (lf 7527028273677414498334) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364932) (lf 9371954901322555981888) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8892402629997261095088) (lf 140746883694600) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 157236471259150) (lf 918841537642201128) (lf 140753863868472) (lf 157236471259150)) (node (lf 12953559221) (lf 6420241649148895789096) (lf 12953559221) (lf 12953559221)) (node (lf 15101321425) (lf 138004682096648) (lf 15101321425) (lf 15101321425)) (node (lf 9445881521099734106302) (lf 140750776483848) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8486322024707295297670) (lf 918839888039215168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503909063) (lf 8264925065921484406828) (lf 15503909063) (lf 15503909063)) (node (lf 16040927463) (lf 138004547862550) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 891790796242731022) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40134926016521) (lf 3375457) (lf 1071971067906097174) (lf 40134926016521)) (node (lf 96218744414351) (lf 9371720687753653223440) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978771065127054) (lf 9371846808334429126708) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13503584176538450182190) (lf 1130531063107223622) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1187857) (lf 810737552788455440) (lf 9076861025044543668262) (lf 1187857)) (node (lf 134153036538020) (lf 8264925058224903012382) (lf 134153036538020) (lf 134153036538020)) (node (lf 1761481) (lf 116561923440716) (lf 1761481) (lf 1761481)) (node (lf 7852679253) (lf 108856348950536) (lf 7852679253) (lf 7852679253))) (node (node (lf 417827) (lf 864785697394393132) (lf 9076861041537218084932) (lf 417827)) (node (lf 21475369016) (lf 7895990182247599030312) (lf 21475369016) (lf 21475369016)) (node (lf 1892581) (lf 1130512367516958732) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 792711609138135052) (lf 3219847) (lf 3219847))) (node (node (lf 128104984289445) (lf 13423370312) (lf 128104984289445) (lf 128104984289445)) (node (lf 12101532530700077006856) (lf 9371810775139363586092) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13282160193960349040680) (lf 140748495478820) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3244331) (lf 1153012773601722382) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3309881) (lf 140748628738068) (lf 1335429)) (node (lf 59926403964965) (lf 14362001475) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 98967723868206) (lf 1679437) (lf 1679437)) (node (lf 7449960523) (lf 107763951951940) (lf 7449960523) (lf 7449960523))) (node (node (lf 3020005387) (lf 3244397) (lf 1107982276363206692) (lf 3020005387)) (node (lf 97318390276241) (lf 9371765723749927010320) (lf 97318390276241) (lf 97318390276241)) (node (lf 16174948557) (lf 8265096208204882935862) (lf 16174948557) (lf 16174948557)) (node (lf 62129856913489) (lf 1130534363923857512) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1543675923) (lf 756694358199435294) (lf 140751448440912) (lf 1543675923)) (node (lf 135252212596902) (lf 7527172388865490616350) (lf 135252212596902) (lf 135252212596902)) (node (lf 1728667) (lf 9371954913417183887446) (lf 1728667) (lf 1728667)) (node (lf 140204310421719) (lf 11811618824) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8412526040113757855906) (lf 1008901980485607470) (lf 9076861048134287851600) (lf 8412526040113757855906)) (node (lf 1728707) (lf 7822284270745919422504) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 1062934733740933134) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 1153012773467504652) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 891802890870751254) (lf 4630585349)) (node (lf 130304007577765) (lf 17046683715) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 112161863598126) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194605) (lf 17181311131) (lf 7584194605) (lf 7584194605))) (node (node (lf 774698310208405636) (lf 3252619) (lf 9002947946860493013028) (lf 774698310208405636)) (node (lf 3691421747) (lf 117657408552976) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 8265060184905422045248) (lf 16309182611) (lf 16309182611)) (node (lf 141303419347177) (lf 140754334679156) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10256777044239291965458) (lf 13087522846) (lf 140750776483896) (lf 10256777044239291965458)) (node (lf 2056381) (lf 116558836432926) (lf 2056381) (lf 2056381)) (node (lf 1827031) (lf 11812429832) (lf 1827031) (lf 1827031)) (node (lf 25502318700) (lf 891820483057057800) (lf 25502318700) (lf 25502318700))) (node (node (lf 96218610196615) (lf 1144013272338382900) (lf 96218610196615) (lf 96218610196615)) (node (lf 7822338331541218279556) (lf 8855392010868080934952) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 134150821412884) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326231) (lf 9002947933666353479692) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1543626759) (lf 3178833) (lf 936856480001851414) (lf 1543626759)) (node (lf 61026049810447) (lf 8264898028930557345808) (lf 61026049810447) (lf 61026049810447)) (node (lf 14966988943) (lf 8264961099116549947444) (lf 14966988943) (lf 14966988943)) (node (lf 1080994218401956012) (lf 936856485035114564) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 96216999387275) (lf 3473791) (lf 140749300875302) (lf 96216999387275)) (node (lf 31339638464533) (lf 92369580261406) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672326) (lf 8265060189303468556360) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1990771) (lf 78069083783176) (lf 1990771) (lf 1990771))) (node (node (lf 1581215) (lf 1008898681950502947) (lf 9002902928456405270596) (lf 1581215)) (node (lf 12953575607) (lf 7379472340983537303592) (lf 12953575607) (lf 12953575607)) (node (lf 17248821457) (lf 17181138952) (lf 17248821457) (lf 17248821457)) (node (lf 141304358904033) (lf 1107999865461932040) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 57727112241189) (lf 963875884313002048) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 8264952087519248678956) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 17181925398) (lf 16577847527) (lf 16577847527)) (node (lf 3260709) (lf 1071934784021905422) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205152082650513412) (lf 3514795) (lf 1108015258624950294) (lf 9740205152082650513412)) (node (lf 8781505959783715651750) (lf 7527055287578597376016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418185) (lf 117659824472116) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194343) (lf 1130537660177088582) (lf 16175194343) (lf 16175194343))) (node (node (lf 44531361882121) (lf 878307490117713936) (lf 127555160834104) (lf 44531361882121)) (node (lf 31339772698647) (lf 7379508364282998194206) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843401) (lf 9371909871923351961676) (lf 1843401) (lf 1843401)) (node (lf 7852433461) (lf 747687700647411720) (lf 7852433461) (lf 7852433461))) (node (node (lf 1466531) (lf 963864889196724268) (lf 8560226107782356140102) (lf 1466531)) (node (lf 21475369016) (lf 9371729708147047514152) (lf 21475369016) (lf 21475369016)) (node (lf 1876131) (lf 1130531059214909452) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 882782497342128140) (lf 3293443) (lf 3293443))) (node (node (lf 127554691580068) (lf 1008918477656555596) (lf 127554691580068) (lf 127554691580068)) (node (lf 14027399367) (lf 7822338316140471222316) (lf 14027399367) (lf 14027399367)) (node (lf 13282160193960214593576) (lf 91269867438118) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3391789) (lf 1098975075632054286) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 90117) (lf 3457327) (lf 140747018272782) (lf 90117)) (node (lf 3154468875) (lf 13690830915) (lf 3154468875) (lf 3154468875)) (node (lf 15638012101) (lf 8265096202707324796972) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388457) (lf 1044926383417786406) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5033271307) (lf 3260771) (lf 8560036937906308562980) (lf 5033271307)) (node (lf 97318524526761) (lf 9371729694952907980816) (lf 97318524526761) (lf 97318524526761)) (node (lf 62128917192777) (lf 131953475846196) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718443) (lf 1062963871671484496) (lf 17114718443) (lf 17114718443))) (node (node (lf 9731956877) (lf 963877532305375248) (lf 936856486444400708) (lf 9731956877)) (node (lf 65424633258007) (lf 98966650126366) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827037) (lf 9372026965513663807564) (lf 1827037) (lf 1827037)) (node (lf 134706416615604) (lf 1044925280483049480) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 88253503491431971867082756) (lf 1080958479508570156) (lf 9003056051943247773766) (lf 88253503491431971867082756)) (node (lf 141300197728433) (lf 8264952085320225423400) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990891) (lf 140754333827084) (lf 1990891) (lf 1990891)) (node (lf 3514795) (lf 882782497342144524) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 3522875) (lf 936857579513495572) (lf 1597575)) (node (lf 1351139264859291660) (lf 15033172003) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 59928551661581) (lf 7822284274044454305838) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 138002669371472) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217707533) (lf 3285391) (lf 1062939679261130788) (lf 42334217707533)) (node (lf 106114751733905) (lf 7527172381168909221904) (lf 106114751733905) (lf 106114751733905)) (node (lf 16174948497) (lf 123157516910646) (lf 16174948497) (lf 16174948497)) (node (lf 1657386792527921232) (lf 1071986464089030764) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 3556941829) (lf 878300893987373086) (lf 140753327489132) (lf 3556941829)) (node (lf 35737953558569) (lf 109961766567966) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832804045) (lf 139653010145376) (lf 14832804045) (lf 14832804045)) (node (lf 140204310192311) (lf 130853695766536) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30239724216359) (lf 13087653934) (lf 1153056758496673872) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 8265042157312772997160) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 137999715434516) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 1107982274752593932) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 891803990382395414) (lf 4630683653)) (node (lf 130304812884133) (lf 7379409277394614468624) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 8265105211006091182126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016382146554406048989228) (lf 127553751547960) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828891648401540) (lf 3219847) (lf 9076861023945032040484) (lf 918828891648401540)) (node (lf 12148170899) (lf 9372026932528314974224) (lf 12148170899) (lf 12148170899)) (node (lf 1531287650685304900) (lf 116561118134336) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 132507057660081) (lf 96766418583560) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269899) (lf 810740302842593320) (lf 1062977062656868408) (lf 1269899)) (node (lf 1466539) (lf 9371909846634584522782) (lf 1466539) (lf 1466539)) (node (lf 17114587295) (lf 138001997414408) (lf 17114587295) (lf 17114587295)) (node (lf 2089087) (lf 1098986069003108360) (lf 2089087) (lf 2089087))) (node (node (lf 100617059360903) (lf 1080963977066709046) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027664485213765386246) (lf 8855446054063609479208) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274535) (lf 11812429846) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 1153052355886694412) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 936857579513495574) (lf 4765048839)) (node (lf 1360147563759845390) (lf 6715389541134645952528) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 14966907023) (lf 7896071253637961613364) (lf 14966907023) (lf 14966907023)) (node (lf 62129856929839) (lf 1130534361507938372) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11745239183) (lf 112161125400643) (lf 1153029267886997542) (lf 11745239183)) (node (lf 11363716797751741530132) (lf 7895981169550786134046) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16577650887) (lf 116561655005256) (lf 16577650887) (lf 16577650887)) (node (lf 16443662547) (lf 108856348934152) (lf 16443662547) (lf 16443662547))) (node (node (lf 1843345) (lf 11275624488) (lf 9002947964452679057476) (lf 1843345)) (node (lf 12819292319) (lf 9371720700947792756776) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 738675560435449868) (lf 942181) (lf 942181)) (node (lf 141304291655872) (lf 140753058463752) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 57728185999397) (lf 12886237248) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453641) (lf 7379562415175108132908) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 90170355810340) (lf 15503777959) (lf 15503777959)) (node (lf 3227943) (lf 7674584203072756809742) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286727) (lf 3391797) (lf 1153049057485979662) (lf 286727)) (node (lf 11611234443) (lf 14228414548) (lf 11611234443) (lf 11611234443)) (node (lf 7181279307) (lf 8855446056262632734764) (lf 7181279307) (lf 7181279307)) (node (lf 1080992019110461608) (lf 1130534359494672422) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624254603) (lf 3211625) (lf 882802294994272292) (lf 13624254603)) (node (lf 106114751783081) (lf 98965710602256) (lf 106114751783081) (lf 106114751783081)) (node (lf 12396716473473078755400) (lf 7822284278442500816950) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203773452463) (lf 1107999867945271376) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 114910844559503) (lf 1080971122617221136) (lf 1044943977013116998) (lf 114910844559503)) (node (lf 11437512781245968695318) (lf 7527136360068471586846) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1810587) (lf 9371909876321398472788) (lf 1810587) (lf 1810587)) (node (lf 2023543) (lf 96768163627016) (lf 2023543) (lf 2023543))) (node (node (lf 95119098552453) (lf 1144008874291871788) (lf 1153051260267364422) (lf 95119098552453)) (node (lf 565315) (lf 7527091329569755938856) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1130494775464869902) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 7674584201973245181964) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3440961) (lf 1098992666072973332) (lf 1335443)) (node (lf 97318390292621) (lf 1144037459110920227) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 7527172397661583638574) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194667) (lf 138004548419692) (lf 7584194667) (lf 7584194667))) (node (node (lf 95117487743115) (lf 3457393) (lf 8707745998485074772004) (lf 95117487743115)) (node (lf 7084346957107568115856) (lf 8265060158517142978576) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8855446076609772716176) (lf 7822320312737077985344) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192107185) (lf 1130538762238869612) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 30238650327059) (lf 918841536971112478) (lf 140753998577782) (lf 30238650327059)) (node (lf 1405158271937331240) (lf 8265060166213724373022) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 8523620447) (lf 85221680726024) (lf 8523620447) (lf 8523620447)) (node (lf 1144050111280234678) (lf 107756703383560) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 56628540203047) (lf 878307492533633076) (lf 9076870070726705397868) (lf 56628540203047)) (node (lf 112713432342661) (lf 7822338313941447966760) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 138001863180308) (lf 15638241445) (lf 15638241445)) (node (lf 3277077) (lf 1044912086343680012) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 108863462883350) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 86871082516496) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 8855446057362144362542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823949) (lf 138004682096696) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 17043571204103) (lf 3441021) (lf 1153056755543883812) (lf 17043571204103)) (node (lf 16308920467) (lf 6641584558137745408030) (lf 16308920467) (lf 16308920467)) (node (lf 14832804037) (lf 117660629778496) (lf 14832804037) (lf 14832804037)) (node (lf 141303419117745) (lf 1044912086343319560) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1302559) (lf 900827139132686376) (lf 1108015258624950328) (lf 1302559)) (node (lf 2056363) (lf 131951999451166) (lf 2056363) (lf 2056363)) (node (lf 193520556818512) (lf 138004279394312) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304358953199) (lf 1044943972181000200) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8486322024707362447522) (lf 13087719478) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14430052551) (lf 139649252048936) (lf 14430052551) (lf 14430052551)) (node (lf 7986798663) (lf 138001997414422) (lf 7986798663) (lf 7986798663)) (node (lf 3440927) (lf 96766552883214) (lf 3440927) (lf 3440927)))) (node (node (node (lf 108862792384647) (lf 3391835) (lf 140750776483862) (lf 108862792384647)) (node (lf 131403519221927) (lf 8264916043329066860560) (lf 131403519221927) (lf 131403519221927)) (node (lf 999913480043151502) (lf 9371810779537410097204) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 69826438291503) (lf 140754334285892) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11745222791) (lf 878296495001272336) (lf 1153035864956862502) (lf 11745222791)) (node (lf 134153036538034) (lf 9371720695450234617886) (lf 134153036538034) (lf 134153036538034)) (node (lf 14430150857) (lf 131954818023496) (lf 14430150857) (lf 14430150857)) (node (lf 16309182643) (lf 91262015422472) (lf 16309182643) (lf 16309182643))) (node (node (lf 303139) (lf 878297596391964716) (lf 9076843027138708570180) (lf 303139)) (node (lf 17114325151) (lf 7379481348182792060968) (lf 17114325151) (lf 17114325151)) (node (lf 876611) (lf 85221546852364) (lf 876611) (lf 876611)) (node (lf 3162371) (lf 140753863868424) (lf 3162371) (lf 3162371))) (node (node (lf 97318121824421) (lf 963880284506996808) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259970569) (lf 8265006130714777223212) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731139051561) (lf 1062939682415673380) (lf 57731139051561) (lf 57731139051561)) (node (lf 3457321) (lf 747675607227482126) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 114354578178068) (lf 1106053)) (node (lf 8633859947400709554314) (lf 1008923975214694486) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 9372026947921477763116) (lf 13758980235) (lf 13758980235)) (node (lf 1080992018976014504) (lf 140754334040102) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7453250302387237781643) (lf 3359083) (lf 1062946280089419812) (lf 7453250302387237781643)) (node (lf 132504104607919) (lf 7896026197850478526480) (lf 132504104607919) (lf 132504104607919)) (node (lf 101553901350691461164236816) (lf 7896125297933001785398) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974385) (lf 1062977065811017832) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 13087408144) (lf 1071971072335528016) (lf 14027202705)) (node (lf 104465887019174) (lf 8855301933377975222302) (lf 104465887019174) (lf 104465887019174)) (node (lf 1826971) (lf 139652204838996) (lf 1826971) (lf 1826971)) (node (lf 69826975162455) (lf 1044926379994693640) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 99517413499013) (lf 878307492130979886) (lf 9076843033735778336848) (lf 99517413499013)) (node (lf 1614019) (lf 100066832859176) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 936833944174329870) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 1153011673955860492) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3547567) (lf 140753998102548) (lf 872488965)) (node (lf 130303739125901) (lf 16107724912) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724033677) (lf 7896125293534955274286) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194661) (lf 138005085290612) (lf 7584194661) (lf 7584194661))) (node (node (lf 112709673787525) (lf 3228021) (lf 8560226089090658467876) (lf 112709673787525)) (node (lf 8855301943827497287824) (lf 8855391997673941401616) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14295916691) (lf 9371846814931498893376) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363537) (lf 1130538762373087342) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 47832447049751) (lf 1080953531370700830) (lf 1098986069003108408) (lf 47832447049751)) (node (lf 1548467) (lf 7896161313535881281566) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 90170355646472) (lf 8523603999) (lf 8523603999)) (node (lf 2089211) (lf 129749620293640) (lf 2089211) (lf 2089211))) (node (node (lf 88859811120682653817520134) (lf 1080971125033140276) (lf 1153056760509939822) (lf 88859811120682653817520134)) (node (lf 125907840311429) (lf 112161460944936) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547845) (lf 129752774836244) (lf 16443547845) (lf 16443547845)) (node (lf 3227927) (lf 8560172032700990390284) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1543577607) (lf 3342667) (lf 114354578456598) (lf 1543577607)) (node (lf 1433647) (lf 7084306408210998558736) (lf 1433647) (lf 1433647)) (node (lf 14966988999) (lf 9372026949020989390894) (lf 14966988999) (lf 14966988999)) (node (lf 1080994218402152652) (lf 17181139000) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 25840603750407) (lf 3359103) (lf 1044931881714122790) (lf 25840603750407)) (node (lf 31339638579221) (lf 7822176178857304195102) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 131954281152576) (lf 1761367) (lf 1761367)) (node (lf 9445818464107209818288) (lf 738668406630367240) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12819095695) (lf 954855490918711336) (lf 140753998102584) (lf 12819095695)) (node (lf 12953559213) (lf 6641602578033813061672) (lf 12953559213) (lf 12953559213)) (node (lf 15101305041) (lf 138005084798984) (lf 15101305041) (lf 15101305041)) (node (lf 9445881521099733975230) (lf 1044949469739221000) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1384489) (lf 918841539252813888) (lf 1384489) (lf 1384489)) (node (lf 14430036103) (lf 95669054717996) (lf 14430036103) (lf 14430036103)) (node (lf 16577798375) (lf 138004682096662) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 936826793187524622) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740061023700435124228) (lf 3408225) (lf 1098992666072973334) (lf 9740061023700435124228)) (node (lf 131403384971407) (lf 6641611572038928285712) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770662473870) (lf 8265060178308352278580) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140203907735787) (lf 1062958374113345606) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9346855575561) (lf 878300893047848976) (lf 1153051258119880742) (lf 9346855575561)) (node (lf 1499191) (lf 95668115193886) (lf 1499191) (lf 1499191)) (node (lf 15101239497) (lf 8265105227498765598796) (lf 15101239497) (lf 15101239497)) (node (lf 7852679221) (lf 114354578178056) (lf 7852679221) (lf 7852679221))) (node (node (lf 1351843) (lf 878307491996762156) (lf 1153051260133146692) (lf 1351843)) (node (lf 21475369016) (lf 8264925063722461151272) (lf 21475369016) (lf 21475369016)) (node (lf 1925349) (lf 936833944040112140) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 639588116658765836) (lf 3227907) (lf 3227907))) (node (node (lf 96768366002340) (lf 1144024269602144328) (lf 96768366002340) (lf 96768366002340)) (node (lf 114912455614661) (lf 7527172396562072010796) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807456308923179341512744) (lf 140754334023716) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309867) (lf 96766553161742) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 11811618836) (lf 1597573)) (node (lf 59926403964941) (lf 1144031964036055126) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710733) (lf 9371756733043346669614) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960491) (lf 138001864065092) (lf 7449960491) (lf 7449960491))) (node (node (lf 5167489035) (lf 3342701) (lf 140749300858916) (lf 5167489035)) (node (lf 132503030833321) (lf 7527136352371890192400) (lf 132503030833321) (lf 132503030833321)) (node (lf 14027432081) (lf 116560447045686) (lf 14027432081) (lf 14027432081)) (node (lf 62129722695761) (lf 1130537662458789992) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3422724115) (lf 878294296917508126) (lf 1071984266475061352) (lf 3422724115)) (node (lf 135252682399910) (lf 7822320294045380313118) (lf 135252682399910) (lf 135252682399910)) (node (lf 2056395) (lf 131955757547606) (lf 2056395) (lf 2056395)) (node (lf 140204310421687) (lf 107763951239176) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412490009117514285188) (lf 1008913530592428078) (lf 1153051260938453072) (lf 8412490009117514285188)) (node (lf 1613893) (lf 8265006128515753967656) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1130533258372415502) (lf 7315693637) (lf 7315693637)) (node (lf 3162383) (lf 96766418944012) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 936838887815544854) (lf 1409392645)) (node (lf 103915728511117) (lf 17047249022) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960629957) (lf 9371864819434403758126) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722466349) (lf 17181925552) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918813498284261508) (lf 3277175) (lf 9076734923155465437220) (lf 918813498284261508)) (node (lf 3691405331) (lf 9371909838938003128336) (lf 3691405331) (lf 3691405331)) (node (lf 8929188018558074372242) (lf 8855355995265201438784) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057856721) (lf 140754334695542) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10256777044238822162438) (lf 1144003926154002462) (lf 1044949469739221048) (lf 10256777044238822162438)) (node (lf 1564851) (lf 9371900839435329765406) (lf 1564851) (lf 1564851)) (node (lf 17114587351) (lf 16845766664) (lf 17114587351) (lf 17114587351)) (node (lf 25502318700) (lf 936856480001851400) (lf 25502318700) (lf 25502318700))) (node (node (lf 127005338443943) (lf 864791194952532022) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412634141899923931268) (lf 116559507521576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 138005084798996) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 1153035863212032012) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3211601) (lf 1044942872669356054) (lf 2617368583)) (node (lf 61026049777679) (lf 8855193839290336739344) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040730767) (lf 100067638165556) (lf 16040730767) (lf 16040730767)) (node (lf 1067481769849749676) (lf 1130517868833275972) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731956875) (lf 3506559) (lf 936839987327336486) (lf 9731956875)) (node (lf 64325255864357) (lf 9371702681051725103134) (lf 64325255864357) (lf 64325255864357)) (node (lf 12617996332616565440534) (lf 8855355999663247949896) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986913395) (lf 1044913185854963720) (lf 7986913395) (lf 7986913395))) (node (node (lf 1843359) (lf 1008898686447255592) (lf 9076689904751377694788) (lf 1843359)) (node (lf 12953575599) (lf 7527046293573482151976) (lf 12953575599) (lf 12953575599)) (node (lf 1843409) (lf 17181925384) (lf 1843409) (lf 1843409)) (node (lf 141304358904001) (lf 140751447654408) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 31338833174537) (lf 1008911876090232867) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 98967589650476) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 747687708499165220) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 140747017994254) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152083120300038) (lf 3539297) (lf 140753863868438) (lf 9740205152083120300038)) (node (lf 8781442908838841073806) (lf 7822203192758487072784) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388905489) (lf 9371909858729212428340) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192058031) (lf 1130538759688732742) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1224988445433233416) (lf 918813493921341456) (lf 130853695766584) (lf 1224988445433233416)) (node (lf 65424767508519) (lf 7527082316872943042590) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159665344712) (lf 8855446073854818779212) (lf 123159665344712) (lf 123159665344712)) (node (lf 13724904574675183108148) (lf 96768029392904) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1351717) (lf 1008900880973791267) (lf 8707800060372300988486) (lf 1351717)) (node (lf 12953575601) (lf 7084360464600666636328) (lf 12953575601) (lf 12953575601)) (node (lf 1925351) (lf 1062934733606715404) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 1044912086343385100) (lf 3326211) (lf 3326211))) (node (node (lf 127555161366694) (lf 1008918479804039244) (lf 127555161366694) (lf 127555161366694)) (node (lf 128107132035271) (lf 8265060173910305767468) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 137999849816102) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457325) (lf 1107982274886811662) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3506479) (lf 1153029266276384782) (lf 155653)) (node (lf 7181033515) (lf 13691805772) (lf 7181033515) (lf 7181033515)) (node (lf 15638077641) (lf 116559775957036) (lf 15638077641) (lf 15638077641)) (node (lf 128108474212521) (lf 1130531060959739942) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5033287691) (lf 3309923) (lf 8707610890496253411364) (lf 5033287691)) (node (lf 106114751783085) (lf 7084360451406527102992) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750363153) (lf 139650057355316) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773485231) (lf 1130533262801600592) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 97316511015053) (lf 1008895936393117712) (lf 1044942877501489220) (lf 97316511015053)) (node (lf 65424633159703) (lf 9371756724247253647390) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 139651667968076) (lf 1810643) (lf 1810643)) (node (lf 134706416484532) (lf 1062939679260966920) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 88255274378863047984037892) (lf 11543085091) (lf 9076843028238220197958) (lf 88255274378863047984037892)) (node (lf 17248559293) (lf 98967321215016) (lf 17248559293) (lf 17248559293)) (node (lf 1925315) (lf 85221680791566) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 792723703766220812) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3350935) (lf 1044943972181000212) (lf 1204363)) (node (lf 11068532857727317475340) (lf 15033720928) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12249124497688531386436) (lf 8265006131814288850990) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040943787) (lf 127555161251944) (lf 16040943787) (lf 16040943787))) (node (node (lf 3020005381) (lf 3309935) (lf 140748494667812) (lf 3020005381)) (node (lf 132504104607913) (lf 7822320286348798918672) (lf 132504104607913) (lf 132504104607913)) (node (lf 132505178579145) (lf 9371954895824997842998) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107241) (lf 1130534364192292972) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5704425477) (lf 819744752982736926) (lf 140753461706862) (lf 5704425477)) (node (lf 35737953542185) (lf 9371846796239801221150) (lf 35737953542185) (lf 35737953542185)) (node (lf 123160135106764) (lf 139654083887216) (lf 123160135106764) (lf 123160135106764)) (node (lf 135805189939383) (lf 134152230699016) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 25841275035655) (lf 1144009973803499566) (lf 9076861061328427384936) (lf 25841275035655)) (node (lf 97926681115943859833552900) (lf 8855337967672552390696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 137999849668628) (lf 15906709733) (lf 15906709733)) (node (lf 3522833) (lf 140749300662284) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 936839987327189014) (lf 4630814725)) (node (lf 130303739076749) (lf 7526983229984559317008) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 8855401021365870575662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873101) (lf 138004279394360) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171471) (lf 3375485) (lf 1153051257985663012) (lf 1171471)) (node (lf 16308936883) (lf 139647641436176) (lf 16308936883) (lf 16308936883)) (node (lf 1531287650685304852) (lf 9371900858127027437632) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 141303419314385) (lf 76969572139016) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2326548) (lf 819747502097350696) (lf 1099005860212703288) (lf 2326548)) (node (lf 1466523) (lf 8855446048566051340318) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 114359611817992) (lf 1843297) (lf 1843297)) (node (lf 210015244697710) (lf 1107993268392067080) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 127005875364007) (lf 12214255651) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736542807803314182) (lf 123156577386536) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986864231) (lf 16845766678) (lf 7986864231) (lf 7986864231)) (node (lf 3522845) (lf 1153055654421626892) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 1044943972181000214) (lf 11208351879)) (node (lf 11142328842320922066958) (lf 7084324422609508073488) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16040648847) (lf 8265006135112823734324) (lf 16040648847) (lf 16040648847)) (node (lf 62129856897071) (lf 1130537660042870852) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10671480971) (lf 734173610343907344) (lf 1153030367398641702) (lf 10671480971)) (node (lf 134702322573477) (lf 8264916051025648255006) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164807) (lf 9371900862525073948744) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662515) (lf 114354578161672) (lf 16443662515) (lf 16443662515))) (node (node (lf 1843393) (lf 13087604776) (lf 9076734940747651481668) (lf 1843393)) (node (lf 17114325175) (lf 6641611585233067819048) (lf 17114325175) (lf 17114325175)) (node (lf 827459) (lf 1130494775330652172) (lf 827459) (lf 827459)) (node (lf 1157564758318907584) (lf 1108015258624950280) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 57727112224777) (lf 12885450816) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 7527136367765052981292) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 137999715598372) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260711) (lf 8560027918612425900046) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548871) (lf 3424565) (lf 9076861011850404134926) (lf 548871)) (node (lf 15772000427) (lf 14227767363) (lf 15772000427) (lf 15772000427)) (node (lf 12175328511995280900106) (lf 123156845821996) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 8855486620552901755048) (lf 1130537658029604902) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476787339) (lf 3260777) (lf 891809494249029668) (lf 11476787339)) (node (lf 97318524493969) (lf 9371756716550672252944) (lf 97318524493969) (lf 97318524493969)) (node (lf 12396716465226405969936) (lf 8265006136212335362102) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16040911023) (lf 1130538760359821392) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456909) (lf 9663963152) (lf 140750777352262) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 7822284265248361283614) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827027) (lf 8855446078252865290324) (lf 1827027) (lf 1827027)) (node (lf 69826975260759) (lf 91263223513096) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 125905692598437) (lf 878300895061114926) (lf 1153055658313941062) (lf 125905692598437)) (node (lf 581699) (lf 7896026211044618059816) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 96767426281486) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227913) (lf 8560027917512914272268) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3473729) (lf 140751447654420) (lf 1597587)) (node (lf 130304007577771) (lf 1144037463741677664) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871749) (lf 8265042160611307880494) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722712141) (lf 130853696135278) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 112709673787531) (lf 3482023) (lf 8781532974780047196196) (lf 112709673787531)) (node (lf 8855301943827497320616) (lf 8855355968876922372112) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5839167571) (lf 8265042170506912530496) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363561) (lf 140753327317100) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 47830836371475) (lf 963877533244899358) (lf 891820483057057848) (lf 47830836371475)) (node (lf 417835) (lf 8855355976573503766558) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 137998238859272) (lf 6510338079) (lf 6510338079)) (node (lf 1112522164304265398) (lf 108856349229064) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 56628003266567) (lf 918841538447507508) (lf 1153052362329145452) (lf 56628003266567)) (node (lf 125907571875973) (lf 7896125290236420390952) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 138001997414420) (lf 16443613413) (lf 16443613413)) (node (lf 3326229) (lf 1062926485121597452) (lf 3326229) (lf 3326229)))) (node (node (node (lf 107763146522757) (lf 3457353) (lf 114361021104150) (lf 107763146522757)) (node (lf 8707709976289488486540) (lf 9371657637358869921808) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898083468) (lf 123156980039726) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057823917) (lf 134150821412920) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 25839664226311) (lf 3473789) (lf 96768163774502) (lf 25839664226311)) (node (lf 8929043885775664726162) (lf 7084306415907579953182) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443482325) (lf 8855446067257749012544) (lf 16443482325) (lf 16443482325)) (node (lf 9445818464107210014928) (lf 1062926485121237000) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 157232243326990) (lf 918826688060915747) (lf 140753326932024) (lf 157232243326990)) (node (lf 2056347) (lf 9372026940224896368670) (lf 2056347) (lf 2056347)) (node (lf 23623114832) (lf 129752774836232) (lf 23623114832) (lf 23623114832)) (node (lf 141304358953151) (lf 1098987168514752520) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8486285992611741450374) (lf 1144014371850010678) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503794375) (lf 7084333445201925619756) (lf 15503794375) (lf 15503794375)) (node (lf 7986798631) (lf 138004279394326) (lf 7986798631) (lf 7986798631)) (node (lf 3473695) (lf 78069083848718) (lf 3473695) (lf 3473695)))) (node (node (node (lf 22541129293831) (lf 3539291) (lf 1044949469739221014) (lf 22541129293831)) (node (lf 105015240155279) (lf 8855211853688846254096) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071971074081079438) (lf 8265042163909842763828) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 13503584177088541573222) (lf 1130517868967493702) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 11745353871) (lf 783705503086960656) (lf 8707908129171172032550) (lf 11745353871)) (node (lf 134152566751396) (lf 7527055295275178770462) (lf 134152566751396) (lf 134152566751396)) (node (lf 1761493) (lf 139651399532616) (lf 1761493) (lf 1761493)) (node (lf 9224480056519836713138) (lf 11811340296) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 319523) (lf 810742501865848876) (lf 1153049061109858372) (lf 319523)) (node (lf 9371810785588483047582) (lf 7527055300772736909352) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942147) (lf 137998104985612) (lf 942147) (lf 942147)) (node (lf 3187075) (lf 140753998102536) (lf 3187075) (lf 3187075))) (node (node (lf 128104447402149) (lf 13422362659) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874249) (lf 8855301941074556616748) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 1098968479434702884) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162411) (lf 7674593210272011567118) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 96768029392916) (lf 1138821)) (node (lf 1417261) (lf 1080981571400237142) (lf 1417261) (lf 1417261)) (node (lf 1925323) (lf 139649520484396) (lf 1925323) (lf 1925323)) (node (lf 7449976939) (lf 11812429880) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 3178861) (lf 1071953479344177188) (lf 1155085)) (node (lf 132503030849681) (lf 8855256889685120040976) (lf 132503030849681) (lf 132503030849681)) (node (lf 14027432137) (lf 8265060179407863906358) (lf 14027432137) (lf 14027432137)) (node (lf 62129856946281) (lf 1130533264412213352) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 936845489248256140) (lf 1143993478645309456) (lf 1098992670099800144) (lf 936845489248256140)) (node (lf 1107989974220161190) (lf 105563719991326) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728715) (lf 8855446079352376918102) (lf 1728715) (lf 1728715)) (node (lf 69826975031351) (lf 1062940778772611080) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125906229502117) (lf 918829992434565166) (lf 1153049061915164752) (lf 125906229502117)) (node (lf 1630403) (lf 9371765736944066543656) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1044920335231418382) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 792724803277864972) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 96768029392918) (lf 1409359877)) (node (lf 103915728511141) (lf 1144046257687216240) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960662733) (lf 8265060175009817395246) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129722662957) (lf 135251742646390) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 112711552868493) (lf 3342709) (lf 8707800041680603316260) (lf 112711552868493)) (node (lf 8855301943827363070096) (lf 116557896908816) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16309215443) (lf 7822338327135587500096) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363505) (lf 140754334629998) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10256632915856606773254) (lf 1080971123556745246) (lf 140750642249784) (lf 10256632915856606773254)) (node (lf 1548459) (lf 8265096195010743402526) (lf 1548459) (lf 1548459)) (node (lf 1843423) (lf 91269867290632) (lf 1843423) (lf 1843423)) (node (lf 2056435) (lf 130849266139144) (lf 2056435) (lf 2056435))) (node (node (lf 88859811120685952352403462) (lf 12080930868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182341) (lf 9371864816135868874792) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547813) (lf 138004547862548) (lf 16443547813) (lf 16443547813)) (node (lf 3277079) (lf 8707745985290935238668) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617319431) (lf 3457357) (lf 17180327958) (lf 2617319431)) (node (lf 25841409253391) (lf 7379454313390888255504) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040730823) (lf 139649654702126) (lf 16040730823) (lf 16040730823)) (node (lf 1080994218402152620) (lf 17181925432) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9961376916589078724614) (lf 3383707) (lf 1098975077242667046) (lf 9961376916589078724614)) (node (lf 64324987412517) (lf 8264898036627138740254) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003799) (lf 9372026958916594040896) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445818464106941382832) (lf 747675606019325960) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 999903581552459918) (lf 954870334661230632) (lf 7674737355146901635140) (lf 999903581552459918)) (node (lf 12685058221) (lf 6715389554328785485864) (lf 12685058221) (lf 12685058221)) (node (lf 1843421) (lf 135250333057032) (lf 1843421) (lf 1843421)) (node (lf 9445881521099197104318) (lf 1062963868517138440) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 31338833174565) (lf 954868679756480547) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503777927) (lf 7084360466799689891884) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 138005084798998) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 1044913185855029262) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205138888510980100) (lf 3473761) (lf 140751447654422) (lf 9740205138888510980100)) (node (lf 131403384938639) (lf 6715398548333900709904) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 112162266251316) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 1130533262130511942) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361898509) (lf 819744752043212816) (lf 1153052357631524902) (lf 44531361898509)) (node (lf 31339772796967) (lf 9371729702649489375262) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843413) (lf 8855401037858544992332) (lf 1843413) (lf 1843413)) (node (lf 7852564565) (lf 127550328324104) (lf 7852564565) (lf 7852564565))) (node (node (lf 1368227) (lf 918828892922937388) (lf 1153052359644790852) (lf 1368227)) (node (lf 21475369016) (lf 8855220874082240544808) (lf 21475369016) (lf 21475369016)) (node (lf 1990885) (lf 1130517865075179532) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 9002650696090946486284) (lf 3260675) (lf 3260675))) (node (node (lf 1044931881915957412) (lf 954875284275494988) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13490512069) (lf 8265042159511796252716) (lf 13490512069) (lf 13490512069)) (node (lf 13282128667113555558440) (lf 96768164585510) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3326251) (lf 936845489046421518) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 134152230699028) (lf 1138823)) (node (lf 59926403915789) (lf 1144031966183538774) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 7527091332868290822190) (lf 59928820162629) (lf 59928820162629)) (node (lf 13355938164705535279146) (lf 108863463579718) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1140957189) (lf 3162479) (lf 891802890870915108) (lf 1140957189)) (node (lf 106114751766673) (lf 8855301925681393827856) (lf 106114751766673) (lf 106114751766673)) (node (lf 16174948553) (lf 8855401025763917086774) (lf 16174948553) (lf 16174948553)) (node (lf 1657386792662171752) (lf 1108013062084804712) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 115460667555987) (lf 774708756708950046) (lf 140753059053672) (lf 115460667555987)) (node (lf 1107989974220161190) (lf 7896107270340352737310) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1663131) (lf 139652339056726) (lf 1663131) (lf 1663131)) (node (lf 135805995245751) (lf 108863462883336) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8412526037914533249156) (lf 1080959579020197934) (lf 9003083079038570184784) (lf 8412526037914533249156)) (node (lf 46734412161093) (lf 105564391079976) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 140747891392526) (lf 7315693605) (lf 7315693605)) (node (lf 3244303) (lf 936845488912203788) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 1044925280483049494) (lf 2483134469)) (node (lf 130304812916909) (lf 6346391609265000529936) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793800333) (lf 8265096203806836424750) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 138001863180344) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046280383705464964) (lf 3342711) (lf 1153035864822644772) (lf 7527046280383705464964)) (node (lf 7717969971) (lf 8855446040869469945872) (lf 7717969971) (lf 7717969971)) (node (lf 1744981) (lf 112163071557696) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 76967156219912) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10256777044239291965446) (lf 774711497837576227) (lf 1062963868517138488) (lf 10256777044239291965446)) (node (lf 1564843) (lf 8265105202209998159902) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 10402332680) (lf 14967038111) (lf 14967038111)) (node (lf 3113076) (lf 1044942872669356040) (lf 3113076) (lf 3113076))) (node (node (lf 100616656707719) (lf 900827140072210486) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670170696942895236) (lf 8265105207707556298792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 138005219033108) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 8707908114877520871436) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3244369) (lf 1062957271447273494) (lf 4764852231)) (node (lf 1360112928808026126) (lf 92368640737296) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 16040681671) (lf 7379562419573154644020) (lf 16040681671) (lf 16040681671)) (node (lf 1080994217999302828) (lf 1130531062973005892) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 96216999387271) (lf 3539327) (lf 1044926379994841126) (lf 96216999387271)) (node (lf 64325255864341) (lf 7084324430306089467934) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134471) (lf 112163608428616) (lf 14430134471) (lf 14430134471)) (node (lf 7852679219) (lf 1098956382188716040) (lf 7852679219) (lf 7852679219))) (node (node (lf 12953313425) (lf 1008898681950724136) (lf 1153030369411907652) (lf 12953313425)) (node (lf 12953575583) (lf 7895981175048344272936) (lf 12953575583) (lf 12953575583)) (node (lf 2105569) (lf 698136016963354636) (lf 2105569) (lf 2105569)) (node (lf 141304358772929) (lf 1062977062656868360) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 57728185999399) (lf 1008911880586788928) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 7527091331768779194412) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 1130494776941264932) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 6125057700878335901710) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205152083120300036) (lf 3162467) (lf 792724804888477732) (lf 9740205152083120300036)) (node (lf 8781505959783715651726) (lf 7895990169053459496976) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192781) (lf 8855446060660679245876) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114734831) (lf 140750777180230) (lf 17114734831) (lf 17114734831))) (node (node (lf 1225023080250851340) (lf 918823943845543952) (lf 134152230699064) (lf 1225023080250851340)) (node (lf 65424767508503) (lf 7896017198347805163550) (lf 65424767508503) (lf 65424767508503)) (node (lf 778323) (lf 123158993305676) (lf 778323) (lf 778323)) (node (lf 134706483601589) (lf 90163711868936) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 29140078370853) (lf 1008900885470511148) (lf 9002947965552190685254) (lf 29140078370853)) (node (lf 141300197744817) (lf 7379508369780556333096) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990887) (lf 1130533258238197772) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 1062926485121302540) (lf 3350935) (lf 3350935))) (node (node (lf 127555161366692) (lf 1080976071694614604) (lf 127555161366692) (lf 127555161366692)) (node (lf 15638012103) (lf 8855355984270085161004) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404841) (lf 1130511269750145062) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506477) (lf 140749300678670) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 90119) (lf 3162419) (lf 9002947934765865107470) (lf 90119)) (node (lf 90068884478223274941366282) (lf 1144026466477916236) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249747652) (lf 8265105209906579554348) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132506789159081) (lf 1062940781927301158) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9597722763) (lf 3342691) (lf 1153012775078117412) (lf 9597722763)) (node (lf 97318524526737) (lf 7379508356586416799760) (lf 97318524526737) (lf 97318524526737)) (node (lf 62127843385361) (lf 7379562420672666271798) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943791) (lf 1130534362313244752) (lf 16040943791) (lf 16040943791))) (node (node (lf 11879456911) (lf 1008913528579162128) (lf 140750643134532) (lf 11879456911)) (node (lf 11437233557518980268054) (lf 8264961087021922041886) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1810635) (lf 8265105231896812109908) (lf 1810635) (lf 1810635)) (node (lf 1103514964915290292) (lf 1071946878649925640) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88255274414891845003001860) (lf 11544059948) (lf 1153049061244076102) (lf 88255274414891845003001860)) (node (lf 17248559281) (lf 9371756729744811786280) (lf 17248559281) (lf 17248559281)) (node (lf 1925283) (lf 137998238924814) (lf 1925283) (lf 1925283)) (node (lf 3383707) (lf 738667308461096972) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3375425) (lf 140750776483860) (lf 1335435)) (node (lf 1351139264859242508) (lf 15033172035) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 12248998395249496195084) (lf 105564793733166) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9224444023324234301610) (lf 138004279984232) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5167751181) (lf 3342703) (lf 7674728330355460833316) (lf 5167751181)) (node (lf 132503030800529) (lf 8855337954478412857360) (lf 132503030800529) (lf 132503030800529)) (node (lf 114912724066449) (lf 131953610063926) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419363565) (lf 1130537662727225452) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5704687637) (lf 864780749256523806) (lf 1108019660563857524) (lf 5704687637)) (node (lf 11511056563710617616424) (lf 7822338308443889827870) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1826911) (lf 85221546491912) (lf 1826911) (lf 1826911)) (node (lf 1144050111280365782) (lf 135251742343176) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 30239321546759) (lf 819754099167117364) (lf 1153051262549065832) (lf 30239321546759)) (node (lf 117111747322053) (lf 109962437656616) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 11812429844) (lf 16443580645) (lf 16443580645)) (node (lf 3178773) (lf 882782497342423052) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 140748628738070) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 7822131135164449013776) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 117659421818926) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873069) (lf 129752774836280) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 17043571204107) (lf 3391869) (lf 1153052357497307172) (lf 17043571204107)) (node (lf 12282388627) (lf 6346436652957855711262) (lf 12282388627) (lf 12282388627)) (node (lf 14295916741) (lf 8265105220901695832128) (lf 14295916741) (lf 14295916741)) (node (lf 141303419314353) (lf 882782497342062600) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2326540) (lf 864783498371137576) (lf 140753058463800) (lf 2326540)) (node (lf 2056371) (lf 123155906297886) (lf 2056371) (lf 2056371)) (node (lf 193520556818512) (lf 138002668584968) (lf 193520556818512) (lf 193520556818512)) (node (lf 210015244697694) (lf 140750642249736) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 127005338427527) (lf 12215148598) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217821732469624815622) (lf 9371954888128416448552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 16844783638) (lf 7449927751) (lf 7449927751)) (node (lf 3359007) (lf 738668406630432782) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3539287) (lf 1062958370958917654) (lf 13355835527)) (node (lf 105015240155303) (lf 7379472327789397770256) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040845455) (lf 8855301945472603127860) (lf 16040845455) (lf 16040845455)) (node (lf 69826572574767) (lf 1130538759554515012) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745222795) (lf 756694357259911184) (lf 8707800042780114944038) (lf 11745222795)) (node (lf 103366241173668) (lf 8855211861385427648542) (lf 103366241173668) (lf 103366241173668)) (node (lf 1108007568553951430) (lf 8855446071655795523656) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880275) (lf 127550328307720) (lf 16577880275) (lf 16577880275))) (node (node (lf 123158188507280) (lf 1144006675268616232) (lf 1153035866970128452) (lf 123158188507280)) (node (lf 12819226783) (lf 6715398561528040243240) (lf 12819226783) (lf 12819226783)) (node (lf 843843) (lf 96767426265100) (lf 843843) (lf 843843)) (node (lf 1157564758318907584) (lf 140753326931976) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 57728185999369) (lf 1144019869408149568) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 7822284272944942678060) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1044925283906158628) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 1153011674090078222) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286739) (lf 3506485) (lf 1153051256509267982) (lf 286739)) (node (lf 11745452171) (lf 14228676692) (lf 11745452171) (lf 11745452171)) (node (lf 1679563) (lf 9371954890327439704108) (lf 1679563) (lf 1679563)) (node (lf 1049465172316979368) (lf 1130538757541249062) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624270987) (lf 3309929) (lf 936845490522816548) (lf 13624270987)) (node (lf 132503030849705) (lf 7379517363785671557136) (lf 132503030849705) (lf 132503030849705)) (node (lf 12396716473473078755344) (lf 105565330604086) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 17114718383) (lf 140751448268880) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940557) (lf 10939924496) (lf 1044949474571255888) (lf 14026940557)) (node (lf 135801968418983) (lf 7896071241543333707806) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827019) (lf 123159530176596) (lf 1827019) (lf 1827019)) (node (lf 69826975260727) (lf 891803990382395400) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 99517145063557) (lf 819750800632234030) (lf 1153056757825585222) (lf 99517145063557)) (node (lf 614467) (lf 8264961092519480180776) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 138000521609230) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 8707601870102859120652) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 1108015258624950292) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 16107462768) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 109962840309806) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742797) (lf 138004682637422) (lf 7315742797) (lf 7315742797))) (node (node (lf 112711552835723) (lf 3424627) (lf 1153029267752779812) (lf 112711552835723)) (node (lf 8855234388183685070992) (lf 112159850332176) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430150867) (lf 8855337980866691924032) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074449) (lf 140754334613612) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 30238650327047) (lf 1008893184392585246) (lf 936856480001851448) (lf 30238650327047)) (node (lf 21072592938) (lf 112160789856286) (lf 21072592938) (lf 21072592938)) (node (lf 8523604055) (lf 16844488712) (lf 8523604055) (lf 8523604055)) (node (lf 1144050110474928310) (lf 114354578456584) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 88858040197222780681601030) (lf 1008905279020367907) (lf 9076897092324469669996) (lf 88858040197222780681601030)) (node (lf 125908377247941) (lf 8265060171711282511912) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 138002668584980) (lf 15906676933) (lf 15906676933)) (node (lf 3162391) (lf 140746884055052) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3162443) (lf 134152230699030) (lf 1105927)) (node (lf 8707709974640019669132) (lf 6346436645261274316816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027415751) (lf 9371954891426951331886) (lf 14027415751) (lf 14027415751)) (node (lf 132507057627309) (lf 138005084799032) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 25840603766799) (lf 3506557) (lf 882802295128490022) (lf 25840603766799)) (node (lf 1482805) (lf 7379454321087469649950) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 123158187999296) (lf 16443416773) (lf 16443416773)) (node (lf 9445818464107210014896) (lf 1098955282677071880) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 157236471259158) (lf 918826693899681832) (lf 140753461166136) (lf 157236471259158)) (node (lf 9224227824150015983770) (lf 139648580960286) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843423) (lf 138004547862536) (lf 1843423) (lf 1843423)) (node (lf 9445881521099734106334) (lf 1107994367903711240) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8486322021408760414342) (lf 900825483422728227) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490512007) (lf 7895990184446622285868) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 129752774836246) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 882783596853772302) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133315338247) (lf 3318163) (lf 1062963868517138454) (lf 40133315338247)) (node (lf 131403519221903) (lf 94567664025616) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065159822) (lf 109963242962996) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13503521126143666995246) (lf 1044943975603830854) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 6420178585566483398790) (lf 783715955024183312) (lf 1153049059096592422) (lf 6420178585566483398790)) (node (lf 1098981675319574692) (lf 7895990176750040891422) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1843415) (lf 8265096220299510841420) (lf 1843415) (lf 1843415)) (node (lf 2007157) (lf 107756703105032) (lf 2007157) (lf 2007157))) (node (node (lf 352291) (lf 819749701120606252) (lf 8781713136357328388164) (lf 352291)) (node (lf 1581121) (lf 7822203205952626606120) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 1130511268005314572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 6124958620587021942796) (lf 3195139) (lf 3195139))) (node (node (lf 128104984289447) (lf 13422362691) (lf 128104984289447) (lf 128104984289447)) (node (lf 12101532530700077023300) (lf 105564659515436) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13282160193960349040712) (lf 1130537657895387172) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195179) (lf 8560036925811680657422) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 936838887815544852) (lf 1204357)) (node (lf 24741897609229) (lf 14362632278) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663115) (lf 8264952088618760306734) (lf 1663115) (lf 1663115)) (node (lf 7315742763) (lf 16845766712) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140957195) (lf 3195245) (lf 1098975077108449316) (lf 1140957195)) (node (lf 106114751766697) (lf 100065222246416) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101206733) (lf 112162400469046) (lf 15101206733) (lf 15101206733)) (node (lf 62129856946257) (lf 1071984265065775208) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1204243) (lf 1144003925214478352) (lf 1107999869354557520) (lf 1204243)) (node (lf 135252682399922) (lf 9371810767442782191646) (lf 135252682399922) (lf 135252682399922)) (node (lf 2056403) (lf 123159664394326) (lf 2056403) (lf 2056403)) (node (lf 13798700558169410289718) (lf 140748628738056) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 6641602578041397330052) (lf 1008901984982138926) (lf 9003074071839315427408) (lf 6641602578041397330052)) (node (lf 1663171) (lf 7527136365566029725736) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1130531059349127182) (lf 7047258149) (lf 7047258149)) (node (lf 3195149) (lf 8707610877302113878028) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 882795691481792534) (lf 2483101701)) (node (lf 97318390243469) (lf 17046986878) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 8855355985369596788782) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194637) (lf 138005219508342) (lf 7584194637) (lf 7584194637))) (node (node (lf 112711552835717) (lf 3211639) (lf 8781587017975575740452) (lf 112711552835717)) (node (lf 1466419) (lf 9371900831738748370960) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 7896125303430559924288) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 1130538762775740532) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10256777031044682629126) (lf 10603749406) (lf 936857579513495608) (lf 10256777031044682629126)) (node (lf 1548443) (lf 8855392005370522796062) (lf 1548443) (lf 1548443)) (node (lf 17114603743) (lf 137999849668616) (lf 17114603743) (lf 17114603743)) (node (lf 2056427) (lf 17180327944) (lf 2056427) (lf 2056427))) (node (node (lf 100617059377319) (lf 12080144436) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670172896167502018) (lf 8265096200508301541416) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 138004682096660) (lf 15369543845) (lf 15369543845)) (node (lf 3293463) (lf 1153029266142167052) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4764803079) (lf 3490125) (lf 891820483057057814) (lf 4764803079)) (node (lf 61026049810471) (lf 7527028265980833103888) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027382927) (lf 7896026217641687826484) (lf 14027382927) (lf 14027382927)) (node (lf 8855504637150434525356) (lf 1130512371275055172) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961448974183116652550) (lf 3408255) (lf 1107982276497424422) (lf 9961448974183116652550)) (node (lf 64324987412501) (lf 8855193846986918133790) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426780905495) (lf 139650862661696) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445818463007429755056) (lf 96766552817672) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1302673) (lf 963862690173468712) (lf 8560181070686570725444) (lf 1302673)) (node (lf 105565801316524) (lf 7084324435803647606824) (lf 105565801316524) (lf 105565801316524)) (node (lf 15101305041) (lf 138005219033096) (lf 15101305041) (lf 15101305041)) (node (lf 9408965512754617893054) (lf 1098992666072973320) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 22542605918217) (lf 963875879145439267) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 7527082324569524437036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 138005219033110) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 1062927584632946702) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605864921497911300) (lf 3490145) (lf 140753058463766) (lf 79791760605864921497911300)) (node (lf 7010555477762724118670) (lf 7084333429808762830864) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395977) (lf 8265105214304626065460) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090799) (lf 1130534361642156102) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 44531361898505) (lf 864780748316999696) (lf 114361021104184) (lf 44531361898505)) (node (lf 31339772796951) (lf 7084360459103108497438) (lf 31339772796951) (lf 31339772796951)) (node (lf 1745097) (lf 117661435084876) (lf 1745097) (lf 1745097)) (node (lf 7852564533) (lf 17180049416) (lf 7852564533) (lf 7852564533))) (node (node (lf 1400995) (lf 918841537910636588) (lf 1153055658179723332) (lf 1400995)) (node (lf 2621505) (lf 95668786282536) (lf 2621505) (lf 2621505)) (node (lf 1876163) (lf 1044920335097200652) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 1152999579327774732) (lf 3285391) (lf 3285391))) (node (node (lf 1044931881915957412) (lf 963882476215304227) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128106595147973) (lf 109962706092076) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960348811304) (lf 138000521805862) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3375405) (lf 1044931880103510030) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 17181310996) (lf 1204359)) (node (lf 1351104630041640972) (lf 1080987066810892384) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388872717) (lf 8264961095818015064110) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 138001998282822) (lf 16040960235) (lf 16040960235))) (node (node (lf 3020038157) (lf 3211631) (lf 936838887815708708) (lf 3020038157)) (node (lf 132504104607917) (lf 105562780467216) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027399313) (lf 9371909859828724056118) (lf 14027399313) (lf 14027399313)) (node (lf 1657386792662171728) (lf 1130538761970434152) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3556941843) (lf 878296495940796446) (lf 1099008063262589036) (lf 3556941843)) (node (lf 35737953558581) (lf 8265042151815214858270) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 131956428636256) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310323415) (lf 114361021104136) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8412526040113556504708) (lf 11678277678) (lf 9076897076931306881104) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 7527172394363048755240) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 140754333843470) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 1071953477733564428) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 1071946878649925654) (lf 4630618117)) (node (lf 130304007577741) (lf 6420178585559972954128) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 116559910174766) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693613) (lf 138001997414456) (lf 7315693613) (lf 7315693613))) (node (node (lf 918828891648401546) (lf 3449251) (lf 8707908128071660404772) (lf 918828891648401546)) (node (lf 92487031301390908245950482) (lf 123154966773776) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158293) (lf 8265096213702441074752) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303419347153) (lf 738667307118723080) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1302683) (lf 774711505823563816) (lf 1098992666072973368) (lf 1302683)) (node (lf 1564827) (lf 8855401012569777553438) (lf 1564827) (lf 1564827)) (node (lf 2089183) (lf 16844783624) (lf 2089183) (lf 2089183)) (node (lf 3113068) (lf 1062957271447273480) (lf 3113068) (lf 3113068))) (node (node (lf 127005875314855) (lf 918834390481076278) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 117659019165736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 17181925396) (lf 7986815079) (lf 7986815079)) (node (lf 3440925) (lf 9076861010750892507148) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617434119) (lf 3424597) (lf 1071964470836232214) (lf 2617434119)) (node (lf 1360147563759878182) (lf 9371702673355143708688) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 13624729743) (lf 7527136372163099492404) (lf 13624729743) (lf 13624729743)) (node (lf 1957999) (lf 1062957274601717828) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 89619861889040) (lf 1062940778772758566) (lf 9731956871)) (node (lf 64324987297813) (lf 7527046288075924013086) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577650899) (lf 9371864833728054919240) (lf 16577650899) (lf 16577650899)) (node (lf 13651122103080490516530) (lf 140747017928712) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 15100797073) (lf 1008913530189774888) (lf 8560226106682844512324) (lf 15100797073)) (node (lf 17114341567) (lf 8264916056523206393896) (lf 17114341567) (lf 17114341567)) (node (lf 17248821457) (lf 1130481581190922252) (lf 17248821457) (lf 17248821457)) (node (lf 141304291786976) (lf 1099005860212703240) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 57727112241161) (lf 1080969474624847936) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 8264961094718503436332) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 96768030367780) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 792723703900438542) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006739467) (lf 3195235) (lf 747687701855387684) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 8855220860888101011472) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750395921) (lf 123157382692916) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735727) (lf 140754334302278) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1225023080250851336) (lf 918841536031588368) (lf 17181311032) (lf 1225023080250851336)) (node (lf 30239992635415) (lf 8264952079822667284510) (lf 30239992635415) (lf 30239992635415)) (node (lf 778315) (lf 9371954907919625748556) (lf 778315) (lf 778315)) (node (lf 134705544077493) (lf 882795691481792520) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 24741763391493) (lf 1008900880973979692) (lf 9076734941847163109446) (lf 24741763391493)) (node (lf 17248559295) (lf 7527082322370501181480) (lf 17248559295) (lf 17248559295)) (node (lf 1892547) (lf 1130537656284774412) (lf 1892547) (lf 1892547)) (node (lf 3416479) (lf 738667307118805004) (lf 3416479) (lf 3416479))) (node (node (lf 1400875) (lf 1080976073842098252) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 112161729380396) (lf 14027399365) (lf 14027399365)) (node (lf 128108608430249) (lf 1130512369261789222) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359023) (lf 936826793187803150) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p40577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8495452b3810e03ba958c08701794abe39987628e5f47fc1a786e905991cae395857d0e5d231e19788c711894ab60ba85e103a13f661ad8fd8a5572374411c32f1066208a409c8bf10254aa62ec874b0e514a9e1248251041602ea952c08701754a8e0a180baa54305dc105802ea50b015c942529f85f606ca94ec0210b194a6e2e79299871a0f1294bc38d00c60f1a94ac1750bba1632949c1b32523478c3c4528f82e61632946c0770fab1f54945c8c30f154a268f18888a50f49c442c5285871a0f1403b9283908223043c4528187da0f846a1527f9c9e0b646dd44c38986232c42fc8bf10bd49f62c687350dce147a93dc4030c1149e62e8860a918f235440d47398e721dfe463877f24ef21cc2a443a187160e8293ac03d008a3de2939c7d324e32304420526f8a161474222526d82d60612933c73524cd49ae1c5859507ce0e82934c7990fad499e371851ea4cb0b642cb8041030d205619487df11822052931c209011a03ba930c53d02a9497e2a1836b0ea902fe05f8015018549768098548a493148c1d38444a47f1ccc29d87230ea541c6320873ea09714a4822c54b20270ddc43b8879105d3f66104828504f93f5e31b91dc9fab0d7c3aa477180221dc43b74fd38a963f363a48fc991a621c27e3c3690ead205e2d483b68fbb16ac0f6860c8eef165c0c2400b80a6002c02b904b01f2418c835855b070e1b2c3b4455786ca1d42195c3870d960aca005c0f900da01bc029805500a2013c195904d1fa6411492481750bc6494c0e681eb2076002c2329070801741b42de859720a6002c00085f511161dc43ea818705b2404a195c05300aa01447e4832b00a6014422b84551fb10cae91f804f02ea178c2ab81cd03d6494c3ee806d00de03c402980510016000422b8fd51f8e3f342de85970bea222c44687710eee1f5440b81850656085410e836f05621b0c7eb525b8d920fec308521189c60f5a2abd23f04d201b40378557036e0fe45d34557a47e178c0ba806d00de03c40298051009e48442ab523f80a6015c028923ea4b315140b3525382ea175c0f781cca0cf07ac11a82aaa073023413880ee8ac71c5c2b185f49fa30b241a74fcf8a4611226c3c21505611d5e39987569b0b228c40b47dd85e603e4036806f00a6015402b8051009e002c00087dd1b0a418c7e890572096410c134817503a207242b8857b0b76175c0f590652072165c2fa888b0ee21f540c28215043a494c8334d8585e6014c02a8051009e36148269045249248926c2c2f301e2014c02a80511f92155e1ca805300ae014402781750bc648940e78fcf07e60f5c227845708a648fc6c38d85051e155c824c4dd0a3d3f3e7e79048a4a30e4c9285257872605cc025802ea4ab12bc28f525388621b0c32b5251877e12541de524f8a46147a44ec8c11139485e1a881668aaf155c21784aaa0d316dc02583ba907b21bc41e47dda42e0bcc07c805300aa015c02787dd20c6489482247dda42e0bcc036806f00a6015402b804f249e412c821817503a207242ee85d703d641a483287dd2071493e179921700a60154028804f244a3f2622b8fc8a49b157c0b3524191861f5290bc2f301f201b4037805300aa015c028804f2482492490b845708aa3f247ec81750bc648460e781ef03d63f547e387dd8b7a16540058001242217d40518891030a1df63be87dc8127050c049524b81e2059a920c0f900a6015c0289240a42f3f4413490428f8f485c3e352499fa609a482252478a42103c24b8444a48b062c017523d88ae48f2916d22d0f8d490e32f827c8f0f1f1c3c388710a954906826923fa096115c7e5523d88aa09f27e7c2691f9d48ee39981d10bba17843ab523982ea074291bc77f118e1cf291ac8c70efe48ce439854ca4631a3c917c0ed04f948b646a8870a457388422b8e1ca453082413e5219a432152a913c7330a7e1a3c3aa522582ea178c0e8479991721e62908c5bd24211eae3d58128a447228c3d5489991722262910c6e10e01487e4618836a43b178c0e7486391aa218a90dc7bd10e51fe646487f8a4334764439521791aa2312006c00d001600042d183a1030e485641e886f0fb5484e1a991fc8ea31ccc3a85211801a00042ca83a10bea483e41b88c3111547362b791cd1129483630f8654a417203445f88caa413082413c52078ba61822309c2090ca2063412446118c2215c430952058f06233a901c0950c5247f2455c5d90e511e063c088aaa403234c46251ff82ee05e41a751fd841209328fdc33504f147e63c087a301f947de41487bd91921ef23f6d1eb06e51db63b687ed040d47d60c48355048d202e464880aa3b70e5c1cc851e8d47476c35151f38c72088a8f8c6390e7d47be16091ed84120d541a751eba3b220a28f4c24d03120aca8f3c5b3077947963e991e391821f7a8f0c8dd10630dcc3c2c785106121f63b6887d0add236646c8803915a200a3ffc8d50ffd477e0c781f8a3bb1a7c39f91db9152476646488c6a3af0ddc0a891d5904e474e46a87c6a3a3236c3e7c8790f9d234e46a88d2a39f0d5412451cd918221f28e5c3772393234c46a8826a38f0ddc8e2c09f0f8720bc0a387838f061f0a8e1c09f2383051c07e91bf8f7a23243d051bda37a2ffc0508a6ea37b027c0538aaea37714b40a751b98822110a8dbc6270692147a8dac41508d1) (q (ReplayFast.packedGroup 6 0x21fc840903b2166000c1ef90a70b520e4c84f81db266a018c0b6838d07b24dcc3f087df118623043b787a90f120f0c03983bd0092405c7c58119018522d63f486fb104a22d243fd0b30bae000c1ec908f03de183c2d490a707be3c0240dc8d510360cba007c6150e2e22dc45e88c3104a21fc3dc856f001e04ea3dac7b511461e3a3d6c2fd099e0f0c85c87ad0db6209445e8716878712f42679017217204649874003a166000c1e1806900ce3f8c780804f00260074840909f2076423c9bc85cd0b9242ec85b86b126194d1e2ea9346a61b17541fe84e30c1215d49868726a6f3076c17c908f02da175494981b301e203cc3ef8f8b11821e2403c8039214e16a49a683f70c120a6c05c43c380060f0c85953778af6182a9bac35505dd4d2e3708726906f20dc9ab53058b4a187c35286569077158494c47ab8f262094425930a87873c04858903b0786100c27b90a7266a427c1c6804f202e04643d590bb09ae0bf498247aba02e427c9ba934b107642e445182dd09821eaa9bad017269642e42cf84c107454d2e2d39220878742c49a581d320763c0484f804f266a01e43c8886f0fce0f0c9b9c2f92679000e0018f00a43b05d490e535180fa1b6c38b93510fd14dc61a98246a6d70e4c1de483781ae4ba4422479d906e230c031879c8f5f20d4036c8c10f5d000e859806d00054d562ea858f03de4d549a6936aa6df0be40d9535f872601249af536ba6d642d29b6c2530cdd4dae2cd90a6a6b3103c237407d82da01f29a4c05726b94cde17c903aa66301542e692e6a65f185432152fb91861dbc061c097002101b6061806d2691229608c813a80db030c03681d3211e22941fe92fa914b4cb485b85d702ea074c0e6825321624cdc9ac85c7114a42d2061c0c300aa01449979080a5f70f1430840c3a66a030c97d90b0a65f423c4208fe2a5f74cbc03c484184d2494a061c0f126622104018803925f6429c847843f047e030a9b4c57f0b0200ba998c057266242ec85a9369210240ec9b1c38d060a4bdc99e9321a6422122420d3312176015c4209362a6d34cc485d85cb00ae423c929932d04a64d6485b88a59092185443788a50ce219bc3a18693217a4d9e1c3855d0ecd4d9602b8078a6c7172c94c5361872a169402483f726bf10fc1dd5331a6624d7a9a3c5a9268d4d6e29c851ea6634d6c840805526624d72993d29b10834c9c420535ba6b64d7e8589211872a174c1fe9210a6b7015c9ad935da66a01e29adc0570f262094425908f26b34cb485b93578b8e4a629aac1ef0d7a182a188c30f06220d3a989c56125090f0e9899080800742cc00183c2a6a70fdc3065351904a22f29a7c8c310fe15ba99bc5a503a64cda0e7c175039d4d362ea83f70b52183a001c00303a60ff49a5c611078a423a9a4d08103b6427a001c003213d1e76421929a878b1b1c85e4003a162015c1c681d303b6420484781750bae0734996826904a642dc7f185c7078a210442288c111721e243ce80d7000601d294fc16d00aa01f62e6929e80f701ec000807ca68f0fdc3045345871600e41d15343a1720b7480b53378c161ae485e43c3a1664cdc1e153418f7a1f2299fc211069d4a2e9458836a66f40ec029807b265f1e2446087af0baa0e541fe83d709c642ec81d932f05fa427a997c5d5072a0ff41eb903b00a6134c09d8119202d0f0e85890b300ae4cd403b879110de1f9c99782f3267a42042eb8793104a212c1c6903b25ee42ec99b85c7216e42f43a586ad267e06dc305857507854cfe1c686910b060f0e1e184d30e4d4cf60b685cf03654cbe02b933500ee1e4c412884b265e4a6c840533ba61a42da99cc5cb25094cde99a9284a65f175c0ba932ea66b00d480b529382da0be4949807aa6670e340b685cf03660f1c17984d30e594cc63c9882510964a6a997d313039d4cb61359252a5ff4bfc3f452e585f20b7440a92e4a657004c01185b3099e0ef2994d31100f14c9e460878900f14c9611d822b069d4c8e90f8842a64321bc3f3531fa56e20d2954c5d90e964aa498ec5830d214c6e2c885f4a6334a6498bd27111114c562c18700a62707bc84753118f2620944259298a61f0b74094530d8e9642f2985c38d07854c262df81e70e2e0ca436c82cf0e0d4c1e37085b30b194c1697b92f90275479e1c991e6800b014c09d800500f14c0e01c8078a6030c1497252ff904a22442f852fd87b20fd42fa8595214d4bee01b80331f154be696f8846a5ef172c26b83c6a5eb4b2c02b888f25e701e418dc86f0f210c6618c833b06354bc62d3860ea4cb05ac93252ef8e020b1432c52e582da4b92976c16d05f607740d992890bed4bae3f192e991721e72973c16d03b606c49488078a5cb170c02f81b2a5c705b408c82f903664b8609d87e525bf228c3da42f1831e0bb6178833305d94b76295874725b747440a7521d80d2487296cc53f0cfa1d3a913c369244d4b5e20085a90c111c260b98047032d1c16296925c8cbb103c23546598e1215d438245738cba15cc32c52d581464b4e838864125a3088c967c8cd0ff722b43fd52cd88e211a404780eea59717042fa52c984020982963c5b7033d4b1604380b8a5871b8438141d186c60d9c0e852c186c20c4a95fc58b005d4af62b885730d214aee4128890a57316bc90652b79182210494c418582d600f410e8184a56b) (ReplayFast.packedGroup 6 0x4bb617c92eca6c71ab4304535f8ba64d2a9aed2e90ee54d5e20784448bf3217441c45f78bf215842fb53558b5e42c29a8c6c70c214d26165811ca687150c0aa44138826024a99ec13525be004299dc41f074120ee41d83a0a667483c9835321a60e1654021888b243e0e8a983c5950be54bde2ed83d6a5eb4a1c24852eda5364c8498652eb883e49aa80bd01725354b9e01d8770a5271bb42c6527b8a1a1454235523b882e00ba8dbc0d725d606c280bc84b0fd206c27f1c26b11ab17740e648b98a0622e2464c5350cb9230e91180109183178c1eb48bf8baa0f5a45dc0d10ee122e6283846a916f018c99948af8b864bb2456c05525cd228e1f292f49143076c94948938b86405a443c055114122160ba923a91071cdc8db488187263f8a43cc055116d21de1c9930690df018c9b1486d871a4bda435c06326e51dde0b58776906716a493d432b82260caa0c1c16b0305061e0b58186873f0e2c1cf43a587160e920dac16d036906be0b681ae878f0e341e341b182da06c2309c2830c250f261c683c88fa320cc3e847c590661f123d2c8330f49215e43c8876904b21e442b4775904a1dd23bdc8250ef51e4e41287928ef321bc3bc484990de21223dbc86f0f6d21564568854909b22b442647eb915a1faa3d1c8ad0f451b7e45f86de901b22fc406481f9192207a3fac8c90fe9187646a861c90432354410481191aa20423f9c8a30fe521a645188ba903b22e440e47f191721fc242ec8b910b91fbe46187ee8f2f230c3cb48099182202215fc8c1057d1dae460876a8dbf22bc36f461d912618722b7c8870add214e442856e90a3220c2b7484f910215ba280c86d0a0120864348500903f21ac280440d90a6103240ec85108192026427840c865f20841974807903e0cba3fac81d065d0afe40382be8fe7202415f42078fe6081a3f8c7f1040d1fbe3f782068eeb1fd410340118eea00423b9c77300211dae3b580108ef31de4008477b8ef6004299bc05d26ad4c36031933c83a305d40e852c782e64b1a0c2c59d03094b6639992d8a537018c94d5275808249d2930c13f24c149960f192649fab1ccc7ea48178726205a3eec5d70fb940e60329038823b050408e46ed8e6a1bb2109c17704251d3e399874e8ea71ccc3a947558e661d520e6c1750399072e0ba81ca833f05cc0cf419d82e606720ccc1730331066e0b9819a839305d40e443b987260ee21dfc393077d189e39b862687af0e541eb42cd82f20b3225dc3990975065e0b9819682ab04fc0aa43bb87260eea1dbc393076d0f0e29f83c290830194420523f86ca48fa92fc73324bd48960349224a0d30e4c8344fe388660eea128c343067a0c520d9c5c302da3f8c0d9424b84960cd412853098a0e11ba97ec6810da14b9634a85eea51301fc06b51ef8b7e3f8c98050bb8c3e194a85cc5af26bd42de1b091ee8fd320943f450b383ba42da858c40f0891429e2ec9336a13f4a242f950818bb2187c2c6503b83ba4b9280bc1dd00fa3f8e94485f49e034c5c2f945638a2a139a001c0031e02158c0f3909e917b094c06b47b98a821eb620784688ac73c04840909f1e02405c01a856300060fac85383e5216240ec08c8fe309a6138c85d85bf05fa1eb409d87b90f6e209443788bd10321c5c36d90b90b664c227f1c56307b2000c78083e52162427c80b83eb214e40ec7f183930bce0f5c2f181f921654b8608380eea17b052c0b34791a3ee0dc22b1cf0100064c343c884d309c642ec81d909f05fa4b842df8562a11f05b412d81b087470e2c1d147918f2242047804791a13e1e449ae8f008f233c043c8908180a640ea448c16d03651e463c8886f0fce1e4c4128891261a0e54001903b216e420403485e3211e0f5c85d85bf25f942de0b685c326dd423e98685df0f2221bc40c8793104a22441ca908f000601a41eb92fd0b7a42dc135922505e60ca485e9342a61b4c3485850bda17a1b8499bc74b0e4d4c367808057261a20943c99348a66b03cc03b530f8b5a4882986c84b00064b8e2e092988ac7224445e8562a5c320943c987b900094aee01a8078a16b039c01750b3a13e0e5481d8fe307ae177c2f190bb06320bf45c94fe3800601a4995908125ca42e27e3c08b0a3d19c62e09318878b1e4c95d85f287871a3c7e343bd88c6147a061c05f25c5000e9709081213e3c0402a80c321660f1403380030b4e42e41de90bb116e405a1ded0b30b4a42d42ba909f20764b8484082f91fc6076c02a80c30baa138c3938743267605b42e4825b0c2a06cc1de86708007427c78080c3078a40ec970908105f2019c7f181db00aa05b485985d500060f64307860903e61a4c35886bd216e42d42e4825b0c2a0f0c0d943c5a5c2420484f8f012166030c2ea839500060f641eb84d3266e0f1485c930d242242ea986c1db00aa17349a843c58186000c1ec90b30baa4b842d3860f0c120f140f94fd38a563f4a970cf012166030c034909f0baa000c1ec839507ae134c90890bb20760bf4029908f26aa07bc996934d0c224bc485b90a70d7a42e41c590b50db6003e2e2800e9f170d6418b48b785ba228244bc8c3112d11c6207851e88db11b428784709143076c17d881500f921fe06b879b91821e6a3efc66d0f5322e4450476f80ae046418284d725c24cf2061c0c31e010f0e33783bd8fd2209445340c3a162))) (q (ReplayFast.packedGroup 6 0x7b49ea54078b5250121dec45f07791e3642e878ca5070b6c94153fd8b4e182292dc0731ec9099e43f91ab24b63efc13381f103de430c8a590f10b923d94019940d205e4ff4a048072a7fb0b64a038f6500661f4c04f8182a6a3168c1d0533b8b9200cc0799350a50716840c3426784ce4a0a1fdc3df2531099e13390c307f60f647b2925b1f7e00cca06887f235603e403b878b243e4ca4a0c9170a653168c99d42679eca496c7df803310fe502c13385bb0baa4624a0693291ec9099e2d5826723321b24306826707f74664a058f6524b63efc019940d10fe46ac1fd91890b8e4ca2133d3fd22e2099c2d58f6524b63efc43f847501f2107c2238a570542182a9fed40b04ce16ac92d8fbf10fe46ac7b293fd2826466407c941528330fdc8c494178b8e503aa0ac60d05422952a09c6c92823100430653fda816496c7df887f1eca16ec2ea85d7231243c4a07919908024ff2a07c03301f24a12a05c3d9250510462088626a7df175430642678b56066c0cc801327de43c42eb81cd039e099c9fbc2c1062d4fbe2d5819b009646ac2e4917124b63efca06887f1eca4fbc3c491e30362094c12d900d27ee466422380f92803107c0838a56a7ef1b24085c10b055d4fbe7b2803300f201cc1f483df01e646649299188a4b73d94a05925b006200dc9f790c2a4b74fdca0586c90222503443f91ab1eca496c87885c9281e1e2403c83d927ae46242ea84570c1a40342d5825b218650040d8540fa35617249fb940d10fe478c93881b104b6403422b918927ae4a6292dd3f728161b24a06887f23563d94420900d281e01e43c49271266e496c8c4540f87b21842a06cf6500aa0144878884120194f0e9e18128a81746ac0f790f10b923d9402a81f1218600dc9fb86c9022221fca0081b104b6403422b918927ae4c9aa00cf65006e1f843f39241063601e41ec93d7280246229ebcf6527ae0f7c0249170a8033d9401b8eab1d52156c2558453089e10dc219851f22e213742d188bf24da0074009821501714fde43f91ab1eca46649fb81f103de430c8a590f1006e1724a0083d907d245c402485a926d640bc25e907902320b649f4812924461f92a00d1ab27ee07bc87885c91eca01540f890c3006e452c43f940a9b0f361c0c153f7a3323d949fb90f11082403407b94011eca210480680510bae21fc8d5940d22e200e403b878924e24cdc8c483fd250550362d484030c1d50067b283e907c645c49a69188a7ef46ac2e48f6500aa452c43f93f727fa50048c483f722e200e4a05c07928131e24a03d1e327d241e2a00c87f25da41e29fec1a1229641e418c93fb85f22e229fbcf6507c64ff48c453f58b5245c29f9c5c900aa03dc9a8c25b00ee4a440d85283a6a246c243fcf6525064fcc8d293f510fe3efc02393f6a7eb004c00b80151eca44849fd917107d24fd43649198a7f73d9492b93f6a7eb0f640e98f6507be46242ea860d229616ac0f090c290ff44849f991a50062004c7b2887f27f5494e22b900c90ff3d944209253201a094c028807f01e601d443f8788a7e750047b25283a3563d949f98fbf2506500c9fa90c307b2074c7b28eab1d52452c0ed912121e24f543ee80690d9246241f19198a7eb4fd47b253fd9eca4d3492d917107d24662941cf6500664a0c8c493fd201a014407980750f161e243cb879b28063d94079807f00a2501c86181d721e2448403488bd24a5501e2ea8f650066074c2d5819b042a02a420c940522e2107c8cc83fb0c1a1b24890540587ee0eea9fecf65280a4ff48d2540580ce074c7b281df21e2448413493ff8bc60732941cf65250640349ff9403a34a50060f3914aa7ff3d949fed12110824fee87893f983b6452a941c03301e64a0a9f9cf6527e64fde86193f583c2452a9ebcf6507b20f8c1ef93d6a507014494153f3a2964fc60e98f6503ce44848d293ef846e4f7a941d337250601d29f6c76b0f2a02a2991c41925324c8c1d053eb80860b640c353e980be0be444853e78b6a06729f2c2c106c20c5a9f1c35523f94f8605a8446a7bf16ac0cd53dd895e4d6a9edc52321614f6641f877d030d4f5e8cc91710b5222029b1c5d126c54f562eb85ab039e07340ce90b703354f4e2db819ca7a30cf412653cfa5561d129e6c5b703354f2e11b819aa79314e49ac53c7870e46c29e2c6b523614f0e91187d8a78308dc05c53bf886612aa9dec3d907ea0fe48b891990d324c1a226c5c303be06c2223c4470a0e11329ddc5e301c607329dcc64f0da14ede9ab840f0a0611a29dac2750bba48e246ac27511a94cce99992eaa7670d8c18b53b189721ba408e4135823204d29d7c38702cd4eb643885488113188404453ab86b20e2241dc03f083e20ea9d4c7fb100d216e2a4881f10e520ee246885b10b2487c938883aa74f0b0417353a58bc207329d1c71710d222329d0c8d70e914e7e108858ca73b09f41a1820f005e04749cdc50d0a2a11ba9ccc1d127294e5e289851d08d54e562a08154a7271894044c08904254e462e885a50d4a182a9c7c41d24d54e363589278a717169c2e9860aa713103c22153878f7a05129c2c5910d3617ba9c1c5af077d4e0602f90b2a3df16548f7537f825a1dc2780d2990d323c029bec6e1214d4dee2c8869b0be54de62c985f4a5d700fc97553738b3e0e8a9b7c54106c605529aed35d01ad) (q (ReplayFast.packedGroup 6 0x2a141338f6508ca4c9c8c44ea984ce15947548f64a16715941338f6521663aa602b8ea8a16715941338ea91eca504c7b291a507ca170498890b2a18701949da50b3950a01e47b2444d8b2e00dc3c587892482478c3bb8187089a080483c445388a601e283cc5c300aa113444882b904c240be4018806a01b1744356860a9f7f1abc3064ea988ca46226c3c4c126e52a162b2826703a6235454290f091ab019446a4a85a7f23d9245dc2f9064d22b622a84488acb3aa48788f65201a014481780352296076c2b280f100e604d483c443d809210f41dd41af808e066a09ac78900da478c3c5816d27d20be408c8567035e22ec09a45658aca4f1c8904565a05e3d948a58ea921e2076c01a900d00a242cc2b08565233203dc039878b0f1249048f181b12242094c54282b1042a22b40c190c2950b4f1413348ad9eca40bc01a8ea921e2452c0ed900d00a203dc039878924e21e2c3cb8215046e3efc03f80a90832107c8b8906907b24a6c1fa91888acb42cc2b28561205e3d948a58ea921e2076c01a816d201a0144a0f91211b0e01e4456878b0f12094c12a924123c60acc1588891042a0bd40c190c3046e06247df807f01e61dc408f881b150a46be413837683070b640c14d87a24240bca0f90b30b1e3d948a58ea921e2076c01a900d04ce0f648d791a50ba2494c306878b0f1207c492091e32186508416c82531b0d46be1ec858f0b2a165c2c99171218646c48d750b3a05e3d948a58ea921e2076c01a900d00a250548cc941f24b64694859807300f203cc1f58fbf22e2156c9df50b39d5243c492d91a51eca452c80680510f12478c8599078a4b750548cc9121205e507c7b2914b1d5243c40ed8035201a494c3c587892482478ca0c82532841494e7b2805104ce496c03c80f31f7e4f5c92954219d5243c47b281db201a014413381b10b9e494aa0fc2670d6e4482a0ad02f1eca452c75490f103b600d4806805104ce03dc039831b111e505434991210d6246942e183ed0be550568909415234a3d9481780351d5243c48a581db201a014407b80730f12478c3c592412832094c0d782f920f1506615982b103e2085493690c2a82b3d9481780351d5243c48a581db201a014407b80730636223c2e183ed0be94efe1ff93be9d5716dc755540f80260672a06c1ed0339500e37282cca7eb073485b81cea7e301241dc4ea99d5244829dec03511454dfe2db804b077d4cde4148374a66b00cc94251ab84260d3a754c267201a3d9475491ab0d62500a996c625042546ae133826b0bba074c0e6806900263d94a019189071a41e40e98f6500a24cd48a581e121864fc47df803300fe03cc2b4c0750f161e24938879b25324c2c06a856926fd3aa613385dd201a3aa48d2932d03de1ac40349189266a46ac3c5924124f23d942c785ab0b4e430c01b9421030d4cd67b283d907be4fd43064ea984ce40347b28ea923560fb41f2919924a711548c451ab9eca014445e8fbf2356430c01b8078a3573d940f58237008e066c2db930322e13aa6133826b0bba3d9480680510f1249c48d590c303d63aa28d5c78b2482452c932902e9d530734034918907ca4b8a133c26720f1042e134810a917b00cc028933490ff041c1c382b288a7002c03d426788a63d94a068fbf006621fc02980791d52430c7b2805308a650347df91ab04ce46942de887f0f160c6c90f888f117a4664a0783c525d646242c7859322e246bc02593bd099e4daa45ec8bd224146c62678eab80964daa45ec7890f3649c48f18ea921863d940298453281a3efc43f91ab1d56403499b807f01e64cec8c490f12832178c0f588bd03993aae3c4927108a646ac13391a50b7a115c94c91889d533d940298453281a3efc8d58267234a16f443f8597078a46647549189262221fc2298f65281a3efc029803300f10f1601985bd01f21a641e280769d533d94a068fbf24a6099c8d285971eca014c229940d1f7e00cc8d585bd10fe01dc3c58789063649043cd888f0eee17cc10a91210d2646c422b900d00fe035c1298113070e0ac2229c267234a41e422990c30b2e5052229cf6507b2099c8d283ed23320f948c483eb22e23aac75485b720d2012c214842f26d6131c229851ea82b50347df8267234a3d941f6919907ca4624a0a803310fe014c0398f6504ce46941f5917107ca46241f6919907b250347df803310fe3aac754878b0f1249048f181872832507ca119425889e4122a11c42f09960edc2d99421a05e0b7c8d7541984ce46948d58f6500d2019ca0c541f9eca099c8d283e523120fb48cc83d92356230422b9419a1e25074806504989c24122a0acf6524a703cc929540d84ce469443f8f65281a0f641f683e507d646648c49171009210cca0d90690772163c2d990c3097a46bc01b902f20f20b7c08c93c3a786061aa06cf65281a014c83c540d84ce4694a0690c30b2e505443f8f6500f21e2c920818722960b64817540da82a21fc7b2940d201a014403c940d201a5064890540d8206011ca0654199eca01440238267234a46ac3c4831b23c6223ca0c90f1283b096c226541b87e62202a0cd1ab04ce46942de887f046e07ac0cd858f0be950567b29413806a40baa06d2c5046e4482780c5bd1e01099e1339120a817168c1d0926d0832085495852b7a56e1f4aa04c5a9080222060248880a7ab) (ReplayFast.packedGroup 6 0x175c2ea85d31bea1dbc70e4799828604fc07880f301de363236cc60d063b1ae471c4007915a0c7470c804b1bbe34e4003859d83c23852003c8ad1c52359c18e8e190096377c10e8d39006206143eb87db0f320c6c2ce8e250db2388421080f907da02a400380768db338946ef81850fb60c6c69c8c1d1c3a0f945fc459d8096377c7148d67030a1f6c18d8da71a7200c400c801b0db230742ce8e1d0bae174c6fa876f9c6a1dbc6e146d98806359c7148ddf043a369c19b8349049a147428583450892388440b8421099e38c417782df17ad16762d48ddf1c5206143ed831b0fa616740b58c1d1c3a1b6435792d68db30e34714851d0a26142c28c88831c5a163430a85c70db1307622b8dc31b1a03cca644bf9a98a061218ecd671c5222b419b8349049a1474285839b0b36108c2258bf9043a377c69c80312982532c1a4833f068a0fac1ef83e91c4a3874710900d08aa484422b81ed247a38b471a831d1b1a38546fa825b05f63072a60cd39066e0d140c794cd07d60f7c7128e1d0baa530417554cd9a7200c4a65c3a1107e1e4c04f8075297b014c6e14bf98a1614741cd844b1ace38a4211859b115a00c419b8349049a532c69c94bd1c2a2fe45eb818f16b6079c0ed8e251bea175ca608bf3074220fc3c983fd080a3874710805701f201d2a60c3d925e12fe66d394c1024e2fcc5fc83eb07be13b471288bf1c3952f66d3839b0a16146471884d12979532e1cd804d115953260298072a98f108c1f583a0a98b1f6c18d8452a987015c03954c1824e13dc5fc54bf87424a2c03b54bd89822fe236cc6d910f952e6296949aa96f014c45254b389c60c5a456d4b3115950461ca847292d7050c09f9410915b22b419b8349049a14740a0833f0a16050c09f8e291ace38b46ef94b7043a11242258393005e05d413c8df512d6096c6c69411893603ba456c3370692093428e81410a16050c7148d672966377c10e94b70892112c1c9802f02ea15e46fa941103a622b40c28e1d0fa6173c03191e3036204fc48e845b0936363406788e8a82305d46fa85810af224fc0ec8e250d5e5042a5bcddf043a05040a194b70842108c7108e19072600bc0ba85791bea0eec2008d3903ee075c49f54b39ace38a419b8349049a14740a0850b028605cc92b94b9005e112c70c81d3072a108c2cd803f1c3a25dc04f94bd074220fc69c8793296552f61ef8d38a97305040a194b8a977181c20354b9833605cc2bb802ea96f05040a1897512ee00ba456c51d0a1652dc45683baa96f0fdc0fb54b587be4a12a59c05700ed25ae0a0814312d625a401754b1814e051aa57c6450c961632a56c3751057204c41546238e6e188c28f54ab8a56207aa54c20f04f9529e1c98397088552967e485488e0f15f42b88706a947524ca50d21b0a91527ea49949da436152a3d2c54d01fa1e9443d549b82a248b69168548a9170a3ca45549991a6474ca3081510cbe031423954978a72158c239549589324d62a49c09f028d5246295852d162d45e6207844a9ea7457c7a983df22f13cb61ed83e91e59523e1f483e71ec552368b38f4707da45b2a45c1b704f5522606f83d308d942fe32d86d0a10b4bbc1734f059e0a42fc0ef9084a90f16d40cf427f837207ca13dc27f067a09eaa42c0e30d020a5413e5483a43241c2a40c75928eb19fca3a547f8e460c5aa3ecc6f063e3242a3dc659225151e61288278a8ef0d94396547586d21d52a39d1c90e8d51c63ff825ca8df17840e552d584024b52a36c4b7023951ae1e9865ca8d301940e45467840218ec0538222a8cb4874236485f90be232aa31c66728c314cc3a4545f85a2206aa2ec80d05c1024e20b8092a8b716c40cd531d8afa4c72a2cc6e70975490e06292428fef206c3fb8220a8af14fc7ea41998b620662a2ac1a304b9514e19682e0a8a3138c1eb544f8402231446687ff0ff61e0412f822103b21a72a26c2010445512e3208740a89306e4017544789461a04071846ea88b0f54236485f90be1312a21c41701b6024aa20c1c3258150fe3bc8852a87b1c6c390943b8c9a191c2c654398dde1cf2a1bc6f90e793f5e3338fd6a86b062416182e6a85705ec314824e816302c4a15543384120a1c071868f06d209f2a18c8d5063150be0c482e6a85b199c3a4542b815600baa14c18903e5509e16082ea8a1f143c22454238b5e4daaa10c7ed0e79507e1b98825a3d61cfa212c825084946c68d8873ca833204c3e5541583964894344846ca82717740e553f9896604729ebc1d721a521863e28860a78f091c9e2c5b103394efe314873ea76b0624174537387a216329a9c6ef05d54c9e0d18308a4b7019401750f18aea43c2929d2cf0441201e15c81a3100e200c12f480f8e8e47440a842e38df2049c171880f101a1e0c46581490e820254905c629049946c690582e2a34b0d0c1245199867a09228c4c35b04f945c6264851e90ab1c543a3422585aa0892213c855084d452e2eb81ca90ab21543e04825904a233a890c5b5033143c62c18652a1671c2c18b5043836e09da806c5ab03313d960cc81970ae2004c0e64f0f8f461f32775cf651e1e018c0308eea9e1f3d94787805f1de13d96029805500ae410a754c5a926a52a162d3900c8acb4fac3ea807a84cf3d94a0982670aca11948c48f6508b646641f191212166159442090f11d52)))) (q (q (ReplayFast.packedGroup 6 0x1e23a80950ace36641fb91b71b26381c032800703d6220a8dbc3f71a9a11d428e850b012a11241ec83e920d2397a6c9cd4d236e0fdc6a680f90ace366423a851d0a16025422481410286364c7499293000e495c0f894011cbd4a4e02a81a100ce53526c9cd4d01f200cc02a80770f16487c1fb84750a3a142c04a844925d6397c834844d89ee4dfa1fbcd4d006603e42b38deb07ee3a4c1f681e50b2e364c7038055078a113403b4d938ace366404a8143027e0194003826925c1220e13480651fc6364a1fbc5671b3202541fb8e071082019418e43f79bd6538472f88830692025419b824f1a9a075c1fb48838b520e4c6a684750a3a142c04a84490a260d1428c83d907c650141dd88171ce6220c00980190baa4844267929287ef353402a85a9006603e42b38d9908ea14742858095089201dc3c4927107ee0eeca678013020e001a1fbc3f7253639caa70cd4d006603e42b38d9907d24ca4714883f10821e4c7038055299b075c03b4569a9c253322b3cd4d018a11d428e80950a26159c2b4831d252301a42354569818a11d428e851308de391c2b3803301ea01fc04a94050ad2074c0f581ef117a37ac749878b248249946d9456984d601446a28e731b9e0e342b445679c0e159c8dbc1db1c8d159e703805101ea01fc04a91b71d46501445e92910acd501623a851d0a1611241f183ed07d239cc7498e5f0b52501400980070d624d1a2b3c07f00a2381c6e7816d006622f43c594e31122159c3b881191b65538e17c8e46a36f096c2e491b6a9c3027c5ad54df8a6605422fcc5f9074153762ef83d6a7ff16440ef85f29b2714742898d4508d135ce2f7920f25d535768ea83749a8b01a49ff4d2b87da165c0f283c49a4f34ac69380f301ea3512693cd2701ee35ca695cd2b1aba03e46c954db827e059aa6cc36f02cd535e06f8114a9ab381c6e78e731c8e3a0c2e783e311412f5e2d285d117ad493609f924c9187230c09454d38b4a183297dc31d1ace4bec6c680f31a714bee027806700ca34e470e8df51b86173c0b6838d0066369c70a811903b64fa497d87e0a9a30e5423454cf9546029c53354cd94ae029c52754cb8d0209e2a62c349067e050c09f80ef08ca09e2a60c0e302294c4e03b878b243e4c4c1d0480f8a66203a60ec3ff18394da62d2860d0af6194a98fc5c7250949a693480a8a3cb47940d84d63806e00cc6b14c1d899e0eda456c5830cb5114e01984528f33187c94a459d9c323884253c5af11590c7618e8e25094e41e469c44a7863a389425392bf0b3a00c46b380070f320f6469c83eb07da0f9470c8e211c3a012c2188ddf076e4da40c387db063630723ccc31d1c4a129c0188d671a72114c3cc8e14a57f16542cb8e190096377a3ccc31b111e1e2c920921f0f3238642ca92eb1c4217d42de85c11c5a115470e47998096377c9328da68b3b129c00385af0b620132253c1410286129c017857702860504253802f072a38742ce831d1c4a001c4b68e1907ba34e402b85c10b2a359c01f8799097a4c7c1d147998b3a0c74712800712da38640a18141094e00bc69c89e91ace1c04718879920f3079c70a4799872a38741ee8d39007e369c3cc8d86894f001c2ce896d1c320c747128d6706920cdc0b98247094e0fac69c44a79c4a05cc6ef81751bea07640fb8949127e027c05388e7094e253a4f4c1410286162495f496d8b5e0ffc456c4310775167618e8e251ace001c1a48141066e050c710859d005e05cc0ba85790b0e091c6ef8df5007a165c2e181d9115a25b44f485f311162224447924123c60c6c9368187042e4da4a1183f51a723874a0b88bd20f14da62678da705be38c24f4c3ed1a7125b600381430282167401785790b0e0cdc1a48173048e1a4c32a48ad9c42359c28e850b1c3211141f393330d26195a2cece21063a38946b3851d0a160e4c1ca8e19088a0f9c20f840713d10c766b3851d0282142c0a1859d063a00bc1c98e19115a3884222841f1a7203e447f8115018a359c1c98e19083e38e409f892b0aba52e44fd48ad8b3a1b6496b80068edf078403c431d800e16941a4833702e6161c123831d0d76195218ec337069205cc12385870b3a001c2d28d670a3a142c710876f088a0c7432b476f82e6377c01e81751bea0cdc1a284031b4e4dac2678e3105de0b7c4b6809f0ede250c0ea8e148edf05d46fa81d3115a34e236cc14102864da22cecd390ede074c2ce8e191ace001c28e85132982388407c83e90db20ff470e805710761744234483b8b4a20ec349860a8db334e4003876f2982074c2d286d90a3a144c2e885d508d153060e985a50d76101430694b59c2a175c0ed8df497f315ec32d4799907e1e4c229476f8b3a38640188d6706920cfc3b785bb0ba2175c2ea82791c3a34e43cc94b48faf0f641fe84051c3a505c710476f8b3a386401880070b4a359c6d3876f0d4a187c5fc83d907fa101470e8e2124de34e4026805701f2107c32b80770326062c3c58b7f243e049c1cf476f9b4e167470c8031000e16946b38e2d0ede34e496b8e2101f20fa4a0b8e1d07fa183c3eb81ed1be94b5e2d286bb080a18223b7c04d0b3b001c2d2804b1bbe34e42ce84030ede0c743044bf98b4a2f5e3528608915b1f5c70e85cf07c64a123ebc055117e48446e184d31c6a0464a6483050f6a04ea3b7cda71a72) (q (ReplayFast.packedGroup 6 0x36cc5b54deb800e10e408581410286366401780c101e205cc10a8ddb9d26377a21fcde707e6014421f877788aa388221fc3952522011c1a4833f087e09f40fe8d44887f0f04915405187e6379c7038051009210fc023810b1bbe386495f8da70aca385221fc10b000e03c407b8e191b1a119471685bd0d324c1c445921f248210fc6f580be80a3381c6f3839507e6042c00392910eee39bc0288ddb1c8e01da6edc1410286013c02a802f02e6376a028c3f31c0e1ddc7378de7072a4a44085817b03ee397c03b80511c8539be003814301e202e46f59215087d390e72180769cbf001c723c78b243e10fa721c1410286013c02a802f1b12040c47347779bce0e549488e0707e6042c0a180c1254608540788e430eee1f6c18d807700aa01440818d889c87001c0a180c1048a377a703c3f30ace001a6f3cde707e5380e98c93789bcf042c00381431c3a015c2e08de70ace01dc3c5831b243e49044478deb087e030495f85f30d2615ca21fc419087210fc710926b1c3137ae0858007042a09143bb8dde8acf050c2b34de780ae001c0a180f11bce00c401c80bb087e38626f3c0f10216001c0a18de70176366405c8419087e388410a82451c3249ac6ef883f0efa1dda6f3c0f10b82042c0238ddf1bce012470c92bf0b824c8a6f3c0bf042a4adc3bb4d95842a03022b3c0310acd35ae70e817500ca4a140a08143006200e401783931c31159e01c80371c32377c21f824501810fce1f98e1d063a013c97d810b1c4a0f942e093350b820f9498885671ad5358e2ca83a0917b187c3a586a70d210fce45e831d00d2365403380130216001c22a83f31ac637d21f9c3f3094d358e7168d63063a013c97d8dcf0fce0c6c03b8de39c4a0fac70c4dcf8b9206c46d9c25b1b19365618e806700d2013c0858007117a115469e8e2d1c3237d46c68e251ace0fac99d4d3d87e634f245ec33f063a019c1a4806904ee008408580071bea36347128d671b8638842e1803307da4fcc45e8e2d0f161e2418d861f0bb6487c8f1888f25d64c0470c8e3510ee38c42c985f30d261a443a58e389aef486439f4d3d886241a2085c007021634e469e8d49a0f2389269ecd39296a074c2d2851d0a264e4430792d707fa11a2441c0471b65168602585a08217042c00346579cbe34f46f58d488217074c28e850b021635dc2d885a10472011c02584450cae34d44418d948caf1af49bb86569a6b381c6a48d3503ba34f26cac51d021635dc0e985a10026144c7514d778216074c28e85131a66220c6ca8d3d1bd635dc6a44d958216074c69988830a3a144c6ca8d771c85365608581d31a66220c28e85131bce35de6e783fd08d534ce6f18d331a6a075469e410b8226042c09f855b02ce0e1c6ac410b8d86074c73985a10472011c00981d3055e094c15a8e831c0e042c7f18d77070e394a6bbc1e71aee365474b80f300fe014470183d907f220dc7374e038a3a144c70184729c0f381c7234e83880a1842739c1d31cbe10146e78de39bc607840ed8dda9bc737e40eb8de29cbf379c721ce4303ca378a6f3c1e71bcd391e72181df1bf1380e0e9833f068a079c0ed8e031c53178c90e806929660f5a703c1e703b6380a6f5c1e303ce34ca6f3cd4903c2379a6e7c6bd0bae534a6d9c5b1048a066a6ccc4392545195e35e85a50cad35ee0a081430b0a161c01745a18472516a09ac5a105be4f0a003ce29000e3a0c09f81130269353604f89688fab1f549324c1d8b6630721fbc349066e050c05d80bf008e092209ac55b02ce0e1c75640079c8e397c1c980071af601248f292911c0e35349468e731b32014407b83f71bd600dc6e78db3026a01ca948c141028605d4034802e9cbf397c8f2ce730a26147423a846a9cbf0fdc6f58e5f0b4647940788d4d07d24a346d985651c8d4a360e98e7307ee37ac23a851d0a26075c7148e0700d23a8a8f2c4750a1614742218e5f1ce636641fb8deb000e35ec1a483370a26228495182150492004c6a680f707d2014474981d303ae381c751cfe308dd3a4e2d18045251a49b2739c3f71bd6001c6bd8475028604fc71481051142085473980671d2603bc72f825304de09a402285a31d46381c2e48d4d03ae01548f2926c9ce7001c6bd8e29020a0fdc6f58475236e35340328e0703ae39cc6a683e31b9e4bb472351b78a3a144c0a1813f01de09bc2344e93800e35ec024839308ea38a408288a107ee37ac0a08143027e019c077802f0db209bc134828905063a8c7038ea91d26076434c8960914314742858143017e02e4024844287ef001c6bd84750a3a05042858143008e0fdc92b88a087ef0fdc23a851d0a2611ac0038d7b008e050c71481052781364e062846a9143110c45080c087ef019c6a6804f000e35ec23a83f71b26228611b8e2887ef366407b8dcf236e0fdc70392911d26170c4508e46a52307c471451b787ee381c0038d7b008e0f648db804f1a9a0f8c1f683e91ce63a4c72f8dcf00ce4cac6cc8db301ee00d494881d3299204d472352918b560cdc1a282eb033946de0038d7b008e05cc0a0814324ae00bc1ca8e5f07b639ca1fbc4750a3a144c1fb80652521364e023851d0a16050c06093cd0885159e0f3807a87ef001c6bd804702e611d428e81410a26050c017839508d6001c6bd8143008e11d4285851d0282495c22181032545) (ReplayFast.packedGroup 6 0x538609994d58a62053aa69d3130e79533e16092f2a98b145422154bd8c6e1cfaa5ac7bd2925514e0c881fc9ce70a6c739541da926303aa0dc65f04bd505e8f8940da40a524aa05d1d90e7d50161a1824ea8031ffc41353ff8cea19e42c653b385824eca9f5c29b27bb06240fe53cd8a7211ba33dc3550512065410482488cef19dc33d858c878b0fb41e251fb86b647ea031c3e100c54f0e2e193fe9177076c45d483780ba20da999c3e726654cee02d933aa527103c9494d958b7a36525ebc59317ad0fee02b83faa7830d94a3f53bb806a53229dac3552769060e0208182a6ef01a49dd536980aa5072994c03d26510afe0b882be8fe705c43f9420782de081a3bac16f0ee91db60b7876c8fe305bc3f847ef82de1fba40ec38f103910361c7840c90130e3c404533985064ce29b0c5330e8d4b9629a92e49c8f14847235351808a4d42754c5d51d51361e0218d86a6ab16aca06486d80c221b295fc541257d4a461ca9290a687012c9e648c180d22302963c04b258d42061af8fd521021d4a99cc3690d1606ec904533588fa152a991d453043d4c661ba91f72961157e2af84aaa6272344988c78506ed4c168ec93530e794bce0db92c090ab14bc42a52e98a2a1342972c40f092e11ba970c53323a6234c0a782fd0e8d4afe1b380ed02a94ade234851f255b177c27283d6a53b14ac2a45293a6aa1112946c2c31d2d4a260708de2a50b1da4913525b8ed2497a915c5290a910c0646987450602206a90cc32306f13c3e0a88f0f01fd230e03f803b118547ee14991fb071147960628150a13f152483ccfc90e8d410e1b09042a02f150c1b587529e030d8c1894ead8cfa497a751c343066606241244e9784f209f4043925a9d270d54741d1a505d139ce1aa8189234a4ed2737c33d06620a6c72fc64f0499391e20784970891390e24080fc9c6b051c716c7c511a21cfa712c065255937ae6f5846e8f0f1e1c0a84e218c9e381e24c90b09beb02840a34deba566019c2344de786d219fc3a84de386d64d0a6edc20106e20cbc6e7c2f504b9370e216843b0a3d369e03483f509c62302451c0370b2e228a6ccc5b10486066a6cac59125c93636291840f27b935ee2e9860e887f05040a1843e9ad7138c3954d678ab21d7a5ebc5bf0be927a62ef945080c7018c78048bda13e06c245bc4950cb906ce17c81b2907710c4329405180a234e23ebc5a30fad1f8e18b92248eef018c3bb47d7808a27a22cec64f0175159e03394c4894f008c94e4401892a194a028cda700a2042c00387e31c3a16742008e210ace22dc71687d7063a129c41d47d7800e1f5c2b38da70fc638742ce84010a3a144c85c8e19117a040c23548bd8216001c0a180bb0172106410a82451bbe168c4f448b7800e159c3eb84011c42369c3f18e1d0b3a015c08581430b8e505c94292991ace03c407b8843217202e46c6921f24823864122940b1bbd159e01985671acd1f5e2008e21000e369c3f18e1d0b3a014408584031c3200e43eb85d310761b623ebc7d700a2100c70c80390802001c6d387e31c3a167428e8513117a22dc23480210046001c2d2810b0c3e1a942c686e10ca619547188419042a09142cf8ddf13d30e8490a926c916f014445e87d70806386401c8401000e369c3f18e1d0b3a015c085851d0a2627a45eb80770f12478c93888b71bea11ac6d3810b0fc6001c70e859d08022f5c6bd8e2d0b8e35aa6bdc143027e09d408180ee97af388470e80570a3a144c09f80f101ee3634959846904a609d43bb8df4917b10043f1851d0a2611a408587e31c3a001c6d3859d0802388402884031c3200e441d88bd1c6a172c3eb9285027e03c407b8d8d04ea4aca45ec8bd1c6920ee71a883b01ee363403288bd9bea21bc6e1483ba67238d23ebc0510806386401c84011c42001c6d387e31c3a167402b85a5021614741a483370a160c7497d8d67088a008c01080770fae107c3c587891c5a487c8f1861f0ba24c141d0858d1076091c2cf81ed1c6238546fa86e100fa38d2253c5d11c72147428988bd01d611aa200c051080a001c0288da70802386401c87e31c3a167402b810b094e106421c92fb2625129e00387e300a21aec28e85130ab612ac0848bd708e5100620084a68b3b0f641ef83e30b391f8e6ca83d91af6019c6c683951b4e4a446fa805500a2042c0038bd71c5a373c12d87e325d2366497d92891acd36661ec83952522050c9b08e1907d2388435d843926d2030412281f29b2b35ec0338d8d072a369c9488df500aa0144085800707fa2f5c716933b1b9e359c3f3856706364fcc03b8e2101e236626bdc3951b4e4a446fa805500a2042c003814102860c740178d7b0ace4d840b98e191bbe168c6ed80790f16487c920935124da10646ca4ddb8b4a0fa471086bb0872194a6d3c051000e004c18e80491c32369c1ef83e91c3a38842ea92d69b4f004c18e8da7008e377c0248e190062042c70a94bd07e70fcc6d9d2f30fb51dde2e790168acb168c2b243f38b464faa028c00707e601441ec90b91bc501460288e24887f05cc023802e80a30fcc6f38051087e001c70c8e210b5e506a21fc05107e6042c0038143087e004c0278e210872366406080f1042a09146ed443f80a2379c3bb843f00a2379c1ca83f302160d2419f82791bea388471680551bd6011c0fb83f908ae))) (q (ReplayFast.packedGroup 6 0x143e281850e84af4afc12b430b86760b9a12bc2572aa60c2c4cdd55918950c2e12b830b06ee20a43de882711a61d940789553056243fcaae941d0cce266c3a295b505fa41428f4d1d90f7a0d5498281470e7a1cfc1a180950dde47a2aa9c25706ee20a4078956906ee20a48ec94390f7a0d541a1955284af0c2c12b956b2b8e0ddc41487bd2b6e266e1bb882723a656e441487bd2b760ddc41388d305820d8c78081a102ea0c5c38585e10e8e1d14293852f0cbe0554062806528e20734603871d1335571e1bb88290f7a5072ab5d56b04ad571639b820d069d0bfe8e987ff05fe206aadec539292956e6299951886030c0412f425784ae55e2ad5c33b06620baaaccc0cf1691538e970883084af492c1bb882923b2095c062835528720bac19d93948eeb1bbc17642578d26095c1bb8355042a20a4ad587bd23b2051c6fa873d0e7e02042cc877484af0ddc41491d929c60d5418582571a45538e1aa829b0312538a12bc3770ec65644801946920aa4384acc82572b55566641388d30e8a0c14651556f968a47cc572430b861655e2aadc63904020882185d56b0615496eab78c4aa3d318a48f4430ba496150c1b595b9061530b61a182ea86170dac2a180f10616496caad865f059e1d0c51095bd189630b42438377105a1e8c3c080ff0d4201c42f3959916e556f6185925b0cbe56f2ae0d575028956f61bb882710521ffc3de91d904c207fc1aa80f12872554e1768189056653c69df9552861719f4185540184c650041bb430b8616570416093c129e20ddc41495bd0f7a56daae1c53f0ea956f6413882923a61ef4ade54f18582541478087210e3606840ba8de32ac603144cd91c717a1266ea388377104e20a43ff91d9260a53c412e873d0e7e0cd45fd86ef0c521044176819113355706185924b06aa0b04a828721285e558a8fcd1f90f9956fe314874086170c2cabc55bdab765654a498c06ab77524c57255b9818a0552adbd49317a156d6a498bdeab670554ab3c0e92acd538e17382ed29c63a8aad8c1330a6256be1b891d5029d563e40887ff03460c8cac74bbd95aa56545de430b8616492aad6cdf516550c2ea828c4d06ee20a48ec870b0e7e0c2c65152b7812a3f3a44dd495081e03a495b430b86ee56b41018205065a05bc314882923b21ef44138811042a1a4c39e8145028e37d43778599013a39cc3219591112a0c2c993830900be04644ae876a8eeb185c3ba889b0c8556b61bb83552b5720a441395a9a60a0adc40d55a797d65696a0b8ccca16b03ac85a55a382820b0c8f655a1aafe0512186c25d065a0c32acfc2c50dc24ed2acec19305d9566e875907505f24502accc18903f1565e7f994692199565606794f4aac73c04ab181cca82b51a4a0a557fa40a1cf2a8fc7fb0f81538e314951e9443552c63f8a211a4655fc0b3957929c60ddc41487bd104e20443ff959106aa19f4a82870b0a865654a87958b2b1a068c993832d04ba03146f1559586ee20a424e840f08d2177c1e5872d058a4c12ac9d493181956465e283231945563e993832d04b956366fa8c94ab1737d461a5589894a4ee2ac3c19325495616a1d95410b19266e4c0858d0402266aac1c2ab21fd560612786c1048d55feab59578aafb0ddc9828828aaf74c143e4547186ee0804a388826aaf3471c60655778e020baaabad1f706ed55ce2919508aadb47541bb55418c021b42510cc7f1a46552c3b48a210a7e0ddc3aa882906760cc49824a218ed255b4aa083771052476468f94bd2ae60ac4510557386aa0ddc41493050bb20b14278872caae3187c12455418ed20b04ab8956b05624c4ca5e8a21aa820f642b9920d0b1e16c41d485a5144155ae160956aaae30ddc41487bd2ad25572ab7c0cf168955b63b4901702cd55ae1bb88292ad30d54982556781ca00baab2c8852ac701946f1556186ee20a4aafd1d90f7a4efcaab555da926302aaadd0c302a95566a0b8bd0aaaf554caaac3432609554ea7b824caaa30b04982554f8a7e1d4a8f4d1e905d9553668f9417181954965ef8c072a4a2b92aa5d2bf02cd55260ba858caa8f0d0c19a82e8a8230e5ca085545aa52550e1a1833505d55506891863918194f6616286ec930325f44c0858c9443426c87f9107223a4d4402281e327b1287e50f8a210b1954fe31c8bfaaa7b47ac90c553b882a189aa9ccb45297a2caaa9bc2c3005d0bfe12e82ff029954d67169492aa67190439f88cf0f0652c2a98c40f1bd554063909500aa5f1b9c396552d812a54ae3de8146aa5309e4a90827caa4f177c39655258266053a9cfc50b0a3a22842245393a3fe4e7c1a74091a726084c0488448aa47011c9ef4f9fa2263c8c07c8f9eaa4301940e7543d8cfa14fc1b2943d0ead547e377873aaa3b0da4914551b858a0d3aa8cc0cf02a1545e099814caa2b31340678b46aa2715d42b8872ca80b50141775511869e47fc106858ca9a30e5ca68550f9bea2ebaa86c1950495542e04a817b049d54261d38442aa0f023410955058a860dac3ab55038d161632a80c71b0b1920964128376a9ff083420854fd892a111a8e2d1c506f153ee33f94f98c0e0a3c36854f7812a051aa7ac53102a153ce1ba882929e31ef46fa54ef892a4922a76c495216153ae3428410a9d34c4c83854e78536062475182e6a9cb20a41bb54e38c0e4faa9e5c0472795) (q (ReplayFast.packedGroup 6 0xa02498c53325b65182095c9310256492a8f2c2c50e5104ae95f812a9a9303b41404a2d8a624792498c12b12620a14aae4931ad2604acb4d81c5038605641aa8285071205d46a4867b0eb61a047ec80c52c9624c4b4c8a2cac97592c39a87370b193526b49812b2d3607140e18355050a0e240ba875f0e661a3c85b964b1fb24bec2bb895f018a02543058d49237d5a6eb49812b02b20d54142838904125a5c3af86811fb20314b4d8d22ad3b34642768d10ad372d1cb4cd4df2aa61f22b4bc68f07865a562f09528acc7474cb314f4987ba3d22b49c35502560a141c492090d1e5a46340875ead1f068c785568daafe051ab45c8d10e81585eb0b8f288b3b167412356838582435eb4181cc825704acb294bbda1a6079c785412b8256557486b812b02b22ef2ad6ced71ee203e47fa4fcb8a06141c2394bbd989a0d541c48fcb05820c5c5de85e1039a01946a295ad2cda182cb37c6c50d5a11b2b36c3552cd956b638582c12cee033c98288d72cde14e439182eb16921bbc3a2873d0cbe233cb3e87832b5959de76b96771fe52ef638582c1177a577c56a8723101e2f1ab44cd491a715a1e3e4814ead0b34ec70b81e71c4d3f2e0d081cb28de51a42eb8fca9ff7525c6214fcb9f965454b3c4fcb971e577c7e5959705fa3feab41c5e1062d5a0676b8ec301ea3c7ab3fc70105d159f62078472acf7146c23956799dae565cb3bc1e71fed435e095942921ad55760c4835505ce0d0c75191f50c525572b3ac5fd0b19435eb2290d69fd33c2c7f480f31f2959c670b8df703b634eab37d57b2bf12ef6abd8bbca1af04ac86b8c4cacc70d543dd88c5028e50e439f809505d618a41a1824ca1af05641aa838921ae328ab2dc5d30ead435ea8a8bc503463c2c86681e703c2434c83e8b472082065417e880f21ae348c2e9875b0c15593e7f48ed703b63fca17ad2632566093212ac2f504a9591e1e5962d8a7211a2acdd62d1e2d04aeb279653053e04acacd82c12c8e596c1c383170bc2073403296629db73b4c76c81e31db5598e16083552cc6182cb36c1950b4e0ba26accd591b39598ea8a900a9ab335640798d80acaf395475081e71ab5591e16081a1053e0d545b98bc32cae577c56a9639178e1ccc1c3923f177a1f34401826304ba197c0ff96471fa9595e14f8bc303420d541c39657178e497cb2fc8d51bc5595e1608667260a2004131960b818a4dbaacdd64f02563514b29829f0396504ca3794690bae566cb05966d0ea246ce8d994972cc546ce805965f24b6033c5a494970cce2cf438a91b2ac1759741c38750ab3704acb279656a0173b7c80581e720054b9eb058fae8257591409550e583464382095d66f2cb6594c14f966d0256328a186c1e1237d04aeb38812b18990bde30592790ba61d42095c1a321c254545118a271a3e2d1c7f8853f0eaa0c3432f845b08ca04cc097812b05ee098cacd90e51002121c98587bd0fea210c0a2814704064b9ab38d671189959ce2e98728ace3347cb01cb472c72348a186c14d0f9a1f2c401881304c60c3432f9602acdf593c5e2566d870e594ab35d65f183d59a625d851eaccf197ca2b51bf828e46fc07d56658a6641540a782fb0f9e236c9b04d899b1636241a75663983e310c6278af12cc314c442a813325b5597e6508b072c723292b2ecb7317862b54b1c8bc6acb70564b2953cfaace0b0c1a7425585f609549e750818dc24202ad9c5412b6559668708f1703c2421ab2bd469272959563a3930511ad594eb1d8cceaca3197c3aa564fac760a5c667564d8bce07e2b25c0f1216e568c0a1805125f600bc31480b707ed59261ac8312ac8f144c1a7564585820c4a8e8c20904ee4824062865f23a2537ab21c0c50d0209f2b20d0d928d23ff2b1fd41328de1d42b1ec30b071158ee1b78256ac73199cadc91d1a3a25182b1bc52f285948be1448209245d19ee326867aa45f0d9c91756358a720d943919626ac670d94af3563188421cfab17c2050cd2097ab16cf0903b23d8ab15cb3d166a37d46c68b2aac531c8c3ab56278cfa1d5ab12c7fb0f99588e57295b917a158864138378ac3f3134adc8b46ac23204446993612c220c22b0ecdf529262feab0dc0c529bd48be340922eabcb197caf25619a70e20a2b0bcfa501e63ff2b0ad3412b71584ea798cfcac232bc40d18ad488231914208560fa6860bb2b06d6012c1703cc79b560983120a6c12556078c9e092a310c40f089653b475542138c42084aa22c68d005e42d4a225525980e14c4a925605842254eab01c70b0ead189e20a86830c4d5806801946921c157fe06782feabfb1f24aca55fbaaea37d2afccc4d168e565468b4bbd977a2dcaafbc3c32a52178413c55f5831e0b9aaf9cde302cd57c61b585432ac957be102866304c157b61aa824f2bd70d0c173466d8cda1f4aaf4d34d088d579e33e95c2913b14fca4a466d913a19b2af2c0c52929578e6fa8cfcabc314fc33e8deaabbf2dcc0678ad4abbb576457255dba82e3482aecd4171689575e1e5846ca51b0cec1a1928ca16742cc9b055c98a821a04ae455d59d56574e2828515089557467808166ab9f52a401755cd85864fe2ae5c21f02f60bb2ae4c0ed2929571e0bc9536a487518492194deaad703c4aa55569a3b24efaaaec0951c69554e8ec87bd028e1cfc04a862927c5095e078825702cd) (ReplayFast.packedGroup 6 0x2845fd408d811a4cb2ad6d6812b5a03cc07b8f9c913754142a1873311355b1e25b851ead8b14e4b3e56c38ffe57fe12e81a10625499e17596bb24ce1c02a3fcb4723a657fc40d95f919460adca3f56c182e605e4174537388de11b420a9372ad7f27e44fd802e835f5aec0d782e6ad7b231439e561fac3e348a859c8d3216510e621c8deaad770b9c2da82eaad7314fc33e840f093237aab5bc70b09cd088e11196b5a59e1d02b59c2e9069e05ec0ff8220ad6318dc3a056af8f9e0cbab56c21b0fe9089e0518641044d58ee4699360a87f068418a43018ffe0c02064d63b01914f6e31481ab89324f6a0d4c1ab035250fab52c09f2d47080410f562f8bae48e2064c0c9025658bc6128beb2926027c10087c10ff6572ab47cd8d18055946067900aabb313f4aec562f86a2313406495fd05d60adcaf755fd82563032af7c201103654963dd949281930324a92557fa566004c96251eba3d61cf2a92c6ef0256095c7f78beaa89710749a854398a46110a8d5cd4508d9435e2a09494a017474c3ff815104c2149cb284f8b85823e2a7b8c37b1f35397e1af95e6825f178439440c982b21bbc0958e5f1ee2032436f812e92ff0b049e048cb8402027ca4987bb0f82474c3fd959523e6345236fc6ef1fdd13f60678201013e524c3dd87c105fe1fec8f98ca0825f402c095835115ca04bc16093c1235504be0958ae5019e302c4bd897f06be1bbc5ef873d118a232c46791d30ffe0bfc3c19525029a0544af7832d040605140a3853b025e046427e809d0ef60e1c4bd897f0dde1d543a9865f0d061a2438586e104c6260436f81ab0b1e15ba805c12b1fbb3f74aee8201013e524c3dd87c123a61fecadc91f31a4103260958e5f0dde3dc4064835120161ccc1af95dd21ae0b049e08fef235704ac60393052bf9435e09586ef1ee257747f780cf0dde04ac5ef873d118a233c8e982ff0f0654940ff81472c3a025497d834f1b1a0b9497785a703f9402e09586ef1ee23fbc7eecc0f15ca58e46054e5f81920d4437782a51daa397c1608fdd1fdf55fca494ed586be1d6c1c44e5f9cbe1bbc09596a7181a3b5410095ff118a50e26e7d5b90f921f343fa88031b9d3f760958c0f2af6588a72fc6ef0256397a064c12b019255327b8cbd1189656dc31c8f6f8f8a5a2a064c15901913c4e04f91be9cbf55fcadb40c99cbe0d449d380c89e1b0d647b74ed79dae3fcc0f08fde9df35854a494ed5aafe56ea064c0c9125f0d7c7b74673aa0e0d3a066c51b011e10548d540c99cbe04ac06480c5125e5a9cb529469019a0e1cb5380c52d4a068cb2c417f9e1a3be40f18f1282d7027c57240c99cbe04ac064892f2d4e5a940b581cb0bae59dc1c3900a82d7068c7b88ed4819b068cb47907d03c24332064c12b2bbe05fcb5196a7019e0334064816a82ff2bc4063817e882319cc2084f7183463fac0f08fdc925f313c57895b72682537a0bfc12b2bbe3134b5196a7019e03340b5c16b03462b944978b492b7608040bf81810f76206c3ff82bb057a58bc12f877b0cd615ba72fc1591cbe16d4095819b002a004c023944b05ca435cb224e5f81e216d4095819b002a004c077804728964d0c0bd86ef03923dc41578e5f1edf1d6caf34e5f81e23dc41578bc51ede397c31496ac9edf5a8cb5381a31fd63dbc3648feead5b2f44adb96ab813e5aa63e087fb044d3b6607c8ed8ad4f56d46529615160d5a965af8ad52926080417f87ba9fdf068c7f781e71da95a8e06795bb15ca3fb63e0809f04021fec10f4f6f9ede3fb407c8ed4a89703c41ac835d039203bc1bd8f719fd23dc45b98bd1013e3e6c0ed8ec29ee33fa4a2581a316be577c04f8f70a8972e3c58380cf2c9d397e5e895b70f8a2344a258e5f1869596e2e8965aad4308241418248ac9b0684b265679a566004c95253d7acf242449eb8f20acf359e40ef81e520f9071e049868d005e071c140569f87a25952b4dc34305ca0922b4cc0f31e3146668cc8388acf33bec0ec8f0aac8302847d755998bba1a4258fccfd163e57e2aaec53f0eaa1d4c3419500a85f175c3054f238396504c2eb8f2321f6079c88d4b1f814212048fc412b82562c7c1ad836724953fee32f9460963f04ac58f835f06d6492a58fd63b163e333a72fc499088d2c7e095833b06aa50bc58f812b06b2397c912835d2cba072ca09946f28d2175c1bf91b2963f04ac19d8355285e04ac1ac8e5f244a0684aae83550396504ca3794690392175c00e801306b20d747fd833d06fe2c7a7fdcc1f171e2c1c0679678963f1b3c32786d501e202ec7fd8b1f2cf22b545e396152c812c7eaef80cf093a2cac58f80a100e23b0a7fdcc4f15e2592c29987bb23a6053c0998ffa9cbf5574a1496992aba04ac1ae8359067a0d54acc8c1f160e3294adc87c90f7a051c72f958cad0f193cb31c4990da55956a1d87f1aa7616323b9c7f10ee5592e0a38e5f2b1559060a3950f1cbf025472f559982560d74aae837f06760d54b4d96411ffa592cacc8c4eac9704ac1bf90d902560d7419d835503462bc42999655260a0c14b43564182560dfcaae8359018a5904b318c4eac830314095837f06ba0d64b2080c50346592ab4dcb7315aa2f1cabd95b8ad335574a14812b06ba5974aae837f2d2743fc86c81db1e51598e0d19640ac972bc4b3194deaabb0dec09552db8d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x36241598fe903462034064895f21c2257c0e581c90bae15c4009819d214a3cdc0f291469fdb032463283711052580479b87bd01e6051a7f4c0c9182e309415c8371104e20a440d87bd03fe562c0a281470c9e049c04a824f187a4ba466cc04b27a52036064880d19b231645ef8c1f1fda56d266cc80d19b20dec07882af205e056462681a32a2a580266cc38906be0d7466c90fe901b20346514f718f923c8e3de91d9028a0b7439e4f0f80e23c3a406c1590f7e43fc1bd829f101a58fc8728c4c901b31340d190e1244a51bc0e594691fd11efe064832118fd08b6377822d2d023dc411686ef01923c8c62c8bdf2b6a05f404f87c10f7e3dbc3fd880d0c724c8c650895f1fd70a4c1ad83889e4708b47b88feb0192257c3778f23057246cc5f5953d0e793c8e0648f229fd71bbc1ad83890526489c0ac95dd1fd60c8415c91b1236705f48d99492a3633fac15c8c0f2cc2394c72a91b12d1a5b84093968f26593fae0648c7d17b2027c31c8f6e9ee308b437780c901e2500c7b882ab12be3fac86693e72b6a1e4464653e78192068c60b82b927cd500e0648b8316be2dcc5c782b92bdd3dc611680f11ee20dec15795e7045a3dc41bd80f1055e40bc0ac94029fdb05f47f65403845a03246e78feb21020ae437790e527cf2f44adb817d236751743df50818192305c57f8bd91df23202817c1592bce33646e74f71845a03241c4835f06ba3fac6e78cd9219a068c60b8bd102fa027c84487091ee1373eb538c1e99b303241908c1715fe2f6464080cf0402373a116c0f1045a059c95f8cd89fe3169c3814cd9845a1bbc06480f119b20acc7f88b8317362e3c18f83710572209c414881b0f7a202c0ff950f028e0b84327950a9fe303241168feb0dde03244af8fd721ca50846464feb839615f42b887029faf50846124f23a842319266cc22d0192336476bc0c91b13257c87f4cd997062e6c5c7831f21fd257e4af8c59064a32324afc32106463192463c1a306420ae47f990cd1e46096440d4807864a43fa116c22d0dcb0d6c1428388845b056476b8389053e1bbc37281ff045a2dcc56a95df100e5972116c1ff053e1bbc4af963f03fe1bbc463822d160e033c403d00b2d7908b6115822d04520834105817703fe03c40d18807018a03bc033825d0a7e20043a987550f7a1b84344845b10ee129c22385a702fe101c0388df519b1201e6c49667100d36260d180c915fe033c7f848c78dde032460b88c7183d257e064966b12be068c6c48aff16922d1433388069b13033cb08825d057240ba4afcc17118f0ae4463873c8dcb3b5c1c4829f1fae46cc12785ad0dca256c4af965d0a7e42043a946e58b5a18a4064810b1b121ccc1a786e50e05362606480f12cd636240e493e7034659040679611064237ec7f5834f01de0094a01561181923204b1c8c7ca7cf1bbc60b8c4f15e20c8415c873d21c22314b3283052c213626b3580c9003e500c1a793e71b12068ca349658a7cf305c1908e54a3670254377968c9b1359ac064801f28063624912946f03963fa6a0985d723653f5e06480f1046e16d49f3804b0472005400b8013039203bca018fd71fd21ccc1a7850b0a3a112a7f4d65d019259ac7f48d89834659040678d88ac832bfc19090e09fd3305c1908e551ab335641a74fd7839203247eb8733069e144c96187529faf5974064966b1fd2068c6c4925b019e2cac5a484811fad3fa660b8c350642590276bc6ef01920cf41af835d06f63b5cb2e964f0c5259ac7f482472de702547b7cf6f028d3fa6078888327ce005400981c901de3fa4b4c81a30642305ab27c24d0492011c9f34ed781923b5c327824d049202dc9f34ed7819203c45e28ed7002a004c0e480ef2a2a593a76bc0f127ce091c95295151dad5bc6013801901755bbe02382e6addb328c69187151a2d58ee04f8bea9fff58ec4134fa99f523cbc0798ffead333e6ca81d6991fe548c61b392308d0b1a14a8156eb88e60f2c25556e99f2a0be47c051538e56454ab73c01b28915b96299814eadc712742fd83cd080d4ba629192e908955b8668a9417180d5b7e3409494adbb18e475746df83ba3c5a12bc64119f504ae2d585a705d90326095825701921b7c149812b2a99576eaed8c0eadb74d0c22356d98cbe031413d5465a8ca09ea2c1c5830af61cb2b6bc76521fd5b562d68654ada7178439656d182ee05d413c56cb8a761d5aa0cd419060d594e0f28f18a8930b9cb5d819a812742d413b8093289157f62d88654a6a732846908c2d16891b7e36f965284af03c412b8beb29261f1446880c902ce505c83896cb19994cfe39b933e8dbf1b7c16093532bf91a36343868d0b195b3eb6492c49ff715ec32a46df82561b7caa64c2d91a63fec8e988d329be0c0c0628c2d10355b364699460985b07fc13e46df819257f436f868106a203241ad8fef0dde0bc409580f1185a031496286ef0192027ca4995350f06470c31482eb08ea0adc1a186d104f207b47c28219065d1b7e1a880c906b657f436f8681292654d43e086290f46027c06482eb068609e413e9529018a175c07e84750da15b2eae48cb8a6a70d449a98fee860714cc9b08303029d30b61a8835b185a09f2a8dc7352a355b2602382ecad033fbc5af54a9ad0209f2107d2c50172007410794a92d0309dc2ee81cea4ab148c92a532d813e) (q (ReplayFast.packedGroup 6 0x28945148b1f1a1e16342078523075e19442254ce78f76474cafc4999841e4f9c6269603133132863dd91d32c3d26665a28d2124b614ccadc87c90f7a47646fa81470e7633ec04a8d0d0a464efc85894ed08ea3c3c67344fd82b2083caa681a706b20d4c10793e7189a266427e8b4692bb169c305857d0e0513f639984fd1c2a328404a80a112b936266f395f919fa36346874ca1819e3fcc07881471f361eec95991d300ca565418c87231a2d13f606787331a3e13f404a80a125f6257667e895d028a1cec6f38d0f1b1a57e24aec7bb0f8a51fc46881ff12b926664cc8e151c2e32840a281470e7602546f38d8916922d14b15963711ae476439f873d0c520b5c12681ff0fe9379e3e487cf23b21cfc39e862905ae09340ff832e99431eec3e291d311a250dc6c48b491bce2d124ccce21194202544cc4e2196922d146f381450e760b7459a873d118a234cb1b84ed1679379e3dd87c511a62344b1b9437167a13b459a49999332051439d82dd0e7a23148e98d89ab2a56e4b4e49998f761f144cc91d311a25654a1b969c9943051c3dd91d3019e56e427e8d2093331eec3e290b311a20d0c4aed20b0e7d1efe2d5824a89fb051c8df87bb0f821f140ed87ff0f46234413180fd045b1a5c39f420f841e0a7c1c381a706b20564af384fd04591dce0f08fe4845b032460b8bd921022bfc3df9492841f0564116820f21fe1d6c84084fd9a46313427e9592841f08b40d387730eb6083a3b9c35907120cccaf39081189a1dcc607941d169208043dd80cf2d851dce27e95bb292605140a3873b2c3a56e416e809518061f2429191d92b7e381a27ec7bb0f82474c3fd962302fa5a92116d3e702b20d4c76a961f0f921ef40a3873b2bc60254687864f0355083e0ac93e72a2a2d1c6918f7129bd069e064822d06660cc419b8339034e2e0c5c7820f17360d5c18f84fd264a08f41b888290f7a543c39d8bb72ad6148c0788e07056513f60d3820f019208b41ab80f102ce4afc5c78b9b01922e0c18f82b912ba25645b98371104e20a440d87bd23b2080c102950f028a051c39d811f024602545db85231c425b5caf8873d219a1bcc37b81a8841f069c0648b83045a0cd41988353070a0e045af9403013e083c5e186391ede439416f82db2035083e5af94930f76474c27e8bc7046a056456a41a7841e03c40b392bf034d083e1168381070a0d4c0d383350662083c3b98bdf02fa328487286290c823254463c6812cc51dce1168331066a069c1a983850702231c10744fd9bce19fcb4a91fa846b590ca6f420f819203c45ec809f29261eec8e982351f361c241079089002652a478c81e503ae43e486685d72a4108d60648d8902b22bfc91386811902586c13e41a7845a032427e835701e2059c11a81a705661ad49f38ca30192257c15c87632a0a1c2c6268ccf295a4c9a0d3c2150192257c76b81a7191a0dc441487bd23b256340a3873b0e7e1cf404a8c990c521bbc97491b10495069e76b80c912be0ae43b195f1219a05b40d381a3133230941b888271052206c3de91d9028a051c39f811f0246025c30b87729daf03249968c58846b08b406484fd06ae257c76b82351fda3f5c646837110521ef48ec91eb828a4294817c2df0e793f5e11684fd066203241ab8ed71fda08d419c833706664c944af8faf214a58340d18c251fae0dc416f96189fdb03244af8c59182e068c7f648c7864243fa27ec22d06a60e041c2833109fa43fa3dfc2012ca21eea27ec0c9205e05646508321182e2f6427e8afe845b08b45e2473b824e0512170c73b28560b82116c22d2ad61efa171c7bd23b2231a116cca3045a0e1c3df93e702b2480caa6920306420ae41ad82091fd20b8c991820923d54c8e8e993531c2a385c9918b491a22538468c8d8d19fe53c66fa920529794c8e4698c2d10aa2cd4b158b3d0f8a36344689538a4070d6c3ad93231a46480c3dd9592a6473fa46919203985a2d1a8f5d6970d1e48227f4c7bb118a231e0a392030e7d1efe06487bf12be03c40b3822d118e0acc15586c11fd231646468375104e20a43de91d92b1a05140a394370e7a0b5c04a8c990dde206c97481ff26453fa646380f105661ad415580c912be4f9c15c8fe9199e0dd44138811264e1c2ca8287629fd330947f483750dde47aa463c0c912be231c62c8c8d06ea471c413882917be1ef48ec8cad828a051c39e873f05ae0254314881b03fe0932463c0c912be4cb415c88c72dae57c486681a318963094aac8375104e20a440d87bd23b207fca7848c7a65a0ae4064895f01e2540c0d19597219a03140e581c92826231c78c96990bae0074009882700e202e405d83772b1232b2a81cc2506ea209c414881b0f7a07fcb2595b6a65b03244af8c65182e0dd40d188292b2e1ef40629503028d1efe6518159045a1efc1c3932ca8bb51bca098756a7cf032463f532d989a068ca8a95968f7f1efc6515323849e46c61d883af033908b65e291b101e2059c95f822ca367497c1378de2a36308b41ad8389050a3facaa650e5813e5aa4a49480d819220326c4cd891943032462c8ca117be56d431c817d2d5536260648321101b2f64a0b8c7c845b0324406895f01e208b462c8c8d06e220a43de95b52b1a05140a38127012a326429190ff1c420aca116c0c9101a257c0789583019220344af80f1045a) (ReplayFast.packedGroup 6 0x4e4170833101261d0c06480f1013a09846328a211d5a032463685430eaa31f4243920b22310986049809d20aa333a04ec0c9013a31fa09ec7bd23b23c8c8f5409d8126098417088c7053604e42a183310ea61c2c6738377104e20a440887bd23b23134064911b1946051c0a2873d0e7e0ae41848097013a047c37b86f31a3e289c511813ca40704fc24c867d0da2181c44d4cad8c0659d2170d3e719ce0b844638377105247643de8cad104d41561bb920321fd3fa62d8865299cf024c6674021804e00840774a2586ca14fca8186830ead0cb619682b72bfd202e3a594ff2a010b8604980f102ce032463f88c70126289414d87690272024c46380c9202e1c2c88d8c4d19ce051c0a28095012e027408f8ca30572333c1bb88271052204440d880b23b20c240b781ff040a0b8437b86f3144e06a2673c7bd10520dcc6674a25819231fc463829b01261da4130c2f30272052c049925f1bc6031432f8c4d144e288c66783772802209c41487ff0f7a3c8c1308147028a4154101809d023e017c99e4093918e04e4673950f178a54541af8353050a3b540498d1f29e233f2049c6132672082439980c91fd2474c51288cf0f06051c04a92fb23fa091c8ff834f0c92062ca0180930b19289639f8629168e28a45128ca329d653842c68d170e320f0aa8ac68f29b1543e4638ce70272082414292309b130d4c14b838899cf339c09c88c7019231fc0ac829706a61ccca878df5028e051404a92fb272a3622a87d3950f76474cafc84ed1a1d542e314824aaa0714fc2c695010d121d5aa15c0b7048d32861718828827304e469146eb8dd612dc1664139994204e446380f12856059c56a82af850a0d6c1a982ae99433284a15924aa237333c88d8ca2a9db0b2418a53098a064c22a6cc283036e0d8490454ada72a32faa3fc4b9023951e6996874881275074049542ba57e04e2a0ec73505960d3aa01c589005a0b327f2c025002e02ea650c139118e05641418ca09bcf474c469924299430d4c1ad82af168d04e65e28139118e03c49f394d9199e0a5c1a98ca1028e051404a8de72c3d04e609c8bc4827b18ac0d4413982b21d8c7f24009827a002409c46cf8dae116c3674fe582b2313469180c918fe333c1bb88290f7a231c39d8f2321fe0a6cb098d0f199e0ddc4148f23104e234c09f8e551a3e58dc7f253a98f7a1cea9cac73b240a50da8fbc37723ee1cea9a9c18b03f94cb646b88dd26473c8c418525b82e605d40fa520b88b64e52901cf23105147ee79194e4a37f062c05b824aa36323143dd814505ae1cf288dc31f18fd406e8e988d329be5184062901aa1cb086c40d50818a62346280dc65f05013f966c68d169fbb0d94b144fd7837e0c62786c5d50b191f0e3e1837685a70b6416993a9043d373e2e9831899f75134616d51f2961266e1b081b70516266c3e788db26c25184385865f28f1266e14594df018a3f9482148cb89da300a463cc0d1fae231c07894d8918f3f5c5e288c71196266c4978cce9337232cad2899b19f6489a4cdd5d91335232e07888cb02ce524c1528dcf168e0d6c3dd8ca3185a348a6e7d0811b9e0ae4af78c4c91973f74ad3899b06b60a2ca4987bb282e4d4a463cfd7118e232c7868cce9fcb0d0c97948cbab4e33ec91f88cb244e266a465d4930f821fec04f8201119655ba463d4930f76474c7eb8bc51fca231c5888cd129be03140678c251fdb1a04a4548c7978a3f5ca4987bb1fca0d641528fed1a46231c5a34fed9942524a7f2cfdd2bba266cad3828b06c2231caed4fd782b255e46674f71a38e2f62789c2b9191909ce16392f2811b09cc0464f0f8f761f0440d87fb1c4133ee67d875e9daf068412f4e21865a0b4410f477b823e048c3bd4e1590465a2a67dc75b2a99339e5e280fd82b203f258fc1c304ed08d6124820f808e069e2d5819c82d70b1c9fc40fd846a55340b58387070a08d410781a706b22c7c68f80c901fa1ccc104810b0e7e47fc1a788cf05921e0c0a3809523fa091c2d8819d00361a1413c8311078503f617187a10412032431491fd04920254023819d0b5616dc67391bf01fa01c423a869b0d2e59dc674840708ca446a673c0c517eb1a3ca8e4b1f82d608d43af499982fa3e94384909a82d708d4107816b050a553227ed1d329bd05ae11a820f034e0d641c48333066a0d4c87f81a7244e57744cc816b03c22c7c60790b309f92c7ea4990e50f7618e48e994df1a4105ae0b591d309f92666062827d0cbe13f4b6695da846b069c10782350526032458f875b1c2a33ec038899919ce524c0a3961d17ea03e425290f699cf1eec8e98ce69333031407b969921ee1c24362899899f7069c107823519f538563ad838505260b8c3e48cfb19ce0a4c06280f71fb21acc87b4cfb85263c62673cd2329be2d1a58fc1a7041e0a4c11a90fe933343e40f29088846b08d43ad9226846b0a4c1ac8235070a2d1c69182af09fa231e8e988d321660d0c92144fd81921eec4629493028a1cf416e8bd8855f082417188d70f92490a11ac29306b20e2419a8353046a30340be90e50c5219044638cfc82d705aca6f8f13181d05ae0b591be846b03245ec8aff1902524c3dd91d30469083e0ac81a7041e13f41c393e701e20abc4cc923f189a347c67381470e7602545a38387019e48fc1ac853f1faa1d4c34486830e36))) (q (ReplayFast.packedGroup 6 0x3bfc79f8f4124ca18542de866c9dd34ccc97585bd107e3c1c79a8ee90efa499207ecf3d1eba03f478144418eb6110492c4f018cfa14fcb1a836507ae1c843ab4d99832a169c74949738d72180c9b58446888314fc33e8973081e11a4a8284e30cfa14fc4b9840f08d254142ef836b027e019ca68873307ae550422083550c9e47fcac7880b0e5a549c16286e1045e0bba220c67d12e614fc207846900ce54142ef83d72a8203b41b5813f29a21d6c39986931e0255942c1872d2a0e162c373952714c2567c35c8dc3088207ec2ef872d0dc2019c1eb83d9177a18a41768d99006243ec7cf8f812082433c8698f0b1f2a4344029859507893e067cf85c91f023c847618f1b26663c7a7c0c05500f243343c491e31f0143ee4128a529f033e7c2e493e9209a03e47c050cda1f243dc87d8f9b21fa164c1e24bbdab6a2ef486655b5ab6a3c840ee8f18ab6b077c0ed90f8ab3f0ff43684f01aa8254142ef871b1e01550632595409e030b0438096cf2b1e52bc0ba8f00ab1f1b442238607269925ce3ad897324b156361eb857d09753e7603385df063a13941eb4e838b1a5b440104a938ace0ef24b9c5450a4a14fc33e94d10e6604fc1b5950515260d548ff89730e3e1c64272943b236a1b442c685ab0b4e3a0a4b9c36b0e6604fc549835523fe25cc29f958d01d2039433e95050a8a1494a6885832a262984234851506d61ccc09f835523fe54147ce86d1261e5674ac2c02f2adf0b0c08e4f9daa26596c396959f0c1d324eab78b9e952725cc29f958d01da19f4a8280e901ca04fc2a2852529a21ccc549871f0e3213948da8bad02561b4498785b105d92eb62c6870102e60bb2272c4e507792a4e1b595652a0a160ca89865b0da2596c307872d0b160b143738f71023a00ba4b9c67d2a0a0dac09f958d0a7e5344399897306aa47fc54983cb0e3e1c648da958495270dac399813f06aa47fc33e95050a7e5344a8983552a420b0c977959d2b65298622f8a2092e713c429f958d01da19f4a82858306d6544c32d86d10eb6181cab2870b018a100cac7897314c229dca748a7892e702fc5d68973152620946498f9c95274974412852908422a4cb748f9aab1f44445d68c38a22311fcab791111927108c8814bad92e649741bb8529104e2eb4ac78c92ab1b1d6cac69258ab4f0194b22558d8cfa14fc1b287570e421c6c16094d1027e569c05f92a52de20d54ae2819328765404ac682eeab4f04fc33e853f06ca1d5c390871b0582534439995a706aa57148ff943b2a021efc36855a781da19f429f83650eae1c84160963529a2558cb2281752b4e23048da95010c06514aad3c3650eb603b433e853f0eae1c841609563018a181c36886292b4a2a7cad380a12add569ea9a8be4ab4b18a4412423384660b9c19d95278eae546ca935537aa6e0d3aabcc369078655e413e5593adde5b2497785ad2b1b169c368558b8afa15c4380555982e605e4aac55838a0e11a2abcc3432a41445e88b8f1f21a2221c87b556f88fe1e92aacc58b0af259fa8ebc52d23ad55361918b089857121423f8c2aaa7f1274b23952708d154f623f8b9e906320c443d549b8a62526aa9cc51508e5548617586e12a39547eae69566aa3b5aecabb551590ae15324e9c2c32acd264e5f49071196d25ce3ad8bef153e309c96a8cbc91f3264c4b989d325aa23e2921c8d323a6082414383612485543e39d934129c1542e20780b509363f3aa1fc0a70c7633eaa15d3430332500e3848446a803556ca8f8144a7cf126c9ab533982c24ce299ec7bd23b2051c39f80952a154ce60498abea40350b490094bca5cf06dc0718276a4fb480439f520d8b4a4832918c5b50e05482e1b295c29db740e41884b8f881e1254221402180423b6c2c6495f8b1a006c0cf47d781e63eea184c95f171e2e0c18f8b9a85a34b9c80140fd843a1f5a049c0f105a2059c04981d301fa0c2492f836b2cbe436487f81d303aa077484d82f72239415686690552111480e1a9835f07110bde2d582f685a303f4184835f05a20d4c1c451b3804a007c07750dd881e125422184470a164c92800d0dd03ae3cc276dc4a7005203ba3b9cedb03ce1dca7f0cfe12002079476d40fd861203c404981d301fa0acc8d98166a3d70b341a7505583ae3c627b8c18f03e53c3e37482cc81fb024c0e980fc9c2b05f45cd4999863e23663f6943685a7236413141499e1e0b4c0a44309819231fc82a80f102ce4afc049905501e20c2415996d7100f0c9466742d181920b444038f70901b44840cc8709258e4ba2403c2d1061203c41b782b5100e024a168c9991019085e10b82db05a238524ccc309019203c40499055056a2facb1d8998a0ab024c07e830983a60c22817c25b21b11d162e485cd0e89339e1e9806a9443177c93e40918c4a0242463c2010fe9095e29c96eb279904e63e487cd0fea200c15b943f04b9027604e86372a7d027612b8c0a81272f1404980f102ce231c09c809d04120a0c9184811831650aa184c139244e027604e8bc485c3116c858409d812603c404e816684c340bc0a2409d819231fc049809d118e0b84198833302720324130829b0612446c67396130c9e032488d837510521ef439d8d0f0a46480a184cf01062e05d4667829b29ca1ef48ec8df5028e1cfc04a8cfd145218a4125818d101509860498769013b) (q (ReplayFast.packedGroup 6 0x45443186d1110636cc1aa8ec706161d5a763c64d0e9a177c7634db38cfa1b4432d80c10b5a5b22431c6b90baa183c2d585a71b6500ae33e853f001a128c177846f082a00ac15386070da24faca29865a805719f400684a305de11b41e5853f08de14543ad88630eae541419d833106ca00ac37793d92a3900ae0158b151e0f14b44c9c3c50a91218e006867d09460bbc23683cb079e0f043ad870b0e9a3c1c14a82a11dfe59140ab802b162a14b42a4887110e6474c43191d913261364a7084ad19153cd664794e1199500ae3828bad0e0a00aa783c74d001a19f425182ef08da0f3c29f846f082e105428e94d10e660ff4368930f1d9a0bb2649cf01244929867b8942901810bbe177800d0a8a149429f867d09461ccc5308757067e13ec7748aed8ac611a2530c2ef001a298415380df01c614fc33e84a329a215143a684fb2c6a138c38f8719110a46d40fd81f30c064a3a373c17503e50bbe0068a61054e037c071867d0a7e1b9c1b282ef0ead1b9e30381fd03f64dfcb71923885df003453082a7094619f430386d10c52014406d80df0a7e5344399874d05de46d476681fc85df0034251867d14c20a9c30386d1261e038c314805101c203142a285250eb61ccc22f83cb19260ef416086e7276a068457694b905dd3c0e3de94b085df3c0c56e80a705dd3c0e92e94e90a522b8a576d4b915be2bb4a388b0a9dff14fca0a93a506ca1d5a530c00d020e2982774c45f1d793b360b985b11d9a196a770c01901813af682484fa99270ef42ef84e52a5d298600684a30cfa29843688ebd1d7e036c06f853f29a215140818c9308d246d428a8ee10cb60d5427d955909ce1c6438f943a9dc315e42d8804d2b093b361aa8231032654da763c3550e661d5c8ff92212876546c11895469927151433e86d10c520144292853f0e66117c7ce8c929d7f16bc1db4ebd801a29842a284a30cfa1b4407185250a7e3af48da840726fe16bc32d82ed06aa421275ec67d0da218a4028853f0e66117c6a283bd0dce324e3ab833b0662499a530ca61192536ceb648e930181324e29f812b0c1e15f4b2d87012b55298635c800d0cfa128c3ad85fb0c020ff45304bad962a553456c4a618a7e11a428a91b501be036c07080c529a2040c5d6824b14c12eb60b9858d058a0474017819314c352e44e98b1494af0d9438d94ec93a72cbca748ae88dcf19f429f874d0dce5914a9f400d8eb600346f1925890ef113c82483d307ee0c72405c7b324391f7e1aa960903125a84b3c400d801a11442a284990a4a12743ad867d0a7e1ccc0b3924d2a0a147c26f84fa8e73190439c400d801a1f562a2875b2be51eceb1a88c08cdb14b4916814e801b1d6c2a2800d02cd1106a80875685df19b4587406da97200ae1bc882f10ae48ac5a0400d88821b1c360853f0cfa1d6c1b580ed001a11a4036802b05de1eccab281f88f671514b1a84fa85df145429f94d102e6063cab7956680571ccc29f867d29a20dac07682ab05de01b4234840f018a00aca0a95ed012a05fc3d784110f4a29723d7cc9314a905fe3d787d50f6607640f2817e8fab1ebc0f381dd02fd1ece77e81df20fd1ebe3d7900103aa07840bf47afa142420c0ed8f028823121423b8a5685df04fc1aa91ff0452064c9e7406d8cfa14fc234840f236a03b4a82836b29a201b420384112aca477c1774411a6fe1c6c39082ed0b662eb2036c67d0a7e11a420791b52a0a0aac1aa840726fe01b4208877d8dc216cc3804411a6fe03f4177c3bf09e2544a07ec35500925012036c13f0e660dac8ff82c10e4203f2015c67d2a0a0b043909562801b03a433e950506d6110436386c10eb614fc39987430bbe0034015945105361d0c399853f0cfa0daca82800d0bbe117c076806d07520eac910867d2a0a14fca6882ef2a7e162c9d8956685df0dac38d82ef2a8e07e4208954885df07acb22406d87b2074c20c950506d6052c3a18693059e111c04a92c50062011cb6481f90dc2559438082f30b1e19b417781870fa61f6c920806d107a222c004935120b601ec82f42ef8efa0bbc6b190ab206e42b400486150b7a1f7c3d942ef906a487c036888b00120bba3bed0a9207a0e843d780088cdb14a42a48565aa5621ca177d03d207e01ee2de85f2805719f4a8285df01da0dac09f86c10a7e53443ad873305560d548ff802b00f6111c755824f0686083407ec87705d101ee09f835523fe02dc4e99324805704fc399836b06aa47fc22f867d2a0a1b0429f94d12c8e00ac1d483ab1016559ca9f952705861b8411482ee805704fc1aa91ff088e437405b89d2801b177c22f80e901ca03b409f80c529a21a4c16785450a4a0ef427286e707ae54fc25d83d90582005c01580bb2a42591419a90671a8a54ec17681d314c21bbc43b858f001a03f403d83f38a9a0f1691b887280f70f141f985651d8e3e9c7c48f790faa01ea2b2c41d1f1e3df476685651f590fce7c68f7b1d963ecc2b28faa878b108420f916f20ba45a479f8053078903f6a698a9a801b00342a687a5000621d493a81870f461f6c07f831b08a5003623f80fd001a0fcc7638f831f4e3e247bc805324ca00dc6d943f387e63b3475e8ec51d7e499490a944a87e700e4935883f0f261df403c818700a63dfa006cf8d1ef63b2c7d98fab006e00341f940fd81f203f47748ee11e56) (ReplayFast.packedGroup 6 0x64c1ae8f79080d0d76015819306aa1b1c35c80cdabd60922015c545001a12bc24e80cd080e0eb4025876306a200aa066c545001a12bc00c801b093a1ae42fd8601019a58142c682c50ec60d441ae804b05cd0d7624e84af0a8a003435c85fb0c0203345b196050ec60d4400d80190b1a0b1407686c7018a0bac17395930dde18841ae47399d923d542118f3a86bb0d7439c8db38a561524438887323a61ef4a6f83f28e7329345388ab10a5a1ce21aed11106ba324e2958549172f4c14439435d9fde3002066c0190036005409f854108d246d42c682c50ec60d441ae80cc96c7140cac14b5d96aa2d8c5ae9661158d12be257800d0a8a1f525b4ca5d159b2b342958992959b3fbc5b14a618a56427a3eac3870ec5159e17d8b92895f0f2c231845f093a151425789e906a2159c3ea86b904661494ac495410447066c11147d58ace0f2c033846308be0e5424e86d1269a1f522b3d2910acd1f561a8837f02b208cc2848525088e021c96292b32b8e47b2119c23324cd12be1e583cd00ce118c22f8395093a0f64349854513d20d44ac9831d095e1b443ea95212a3a019c18e835100620b3c1bf81592a3600541388253177a445c52e8a611e163bb47908f191e4e017c4574a6181f23e6c7ca93311f4512be35c84ae93d300342a2876284670b0c11948ad8aea22b23eac019002e0b1411994af0a4912be00b959305de14949338233868e0b14b344223a8924bbc176402ba10a0bb2006c00d044600ac119867d0a7e128c2378417082a11b41539411292a045427b89e914c21b9c29f867d282201a44608c93095e55bc1b495ce84671f54015c223001a00ac36086cb054e0a6c119840f0a4650e42248a9387624b12119c22300560a9c14d80bf0a7e19f436594d10d8e00343ad854502ce08cca8f8a5382e605d40fc48f98a524972015c00d044600ac27b853f0cfa128ca6880db01be038c27686e711f211a48da85152b0a27a6373818f05e207f437f86fd2ce923e664988bf03f500ae111800d0cfa14fc015840f093211a403388f914a62a4c4f483c2952719f424c853f081e11a403385230e6637ac6499357098e2a4a529c53f0cfa1264a68840f08d2181c92495412b121b44b5c86290c8a0da41e196d100a2294a47cc67d093214fc207846900ce148c399813f2a0a226c566921124925624b67402b844600343ad802b08ea1afc362845111f10fce1f98a3c91f3496429f8733027e03b407280e9159a07f473995cd02e6063c01788f900db404c2a6402b80da088c006875b0cfa15140b3853f29a204fca8280ed01ca13b4ae686e72ace3dc417882332be223042f086ff236a00aa373c1730dcd08ce11984cf05e12d5e83482ec87e752c4522430b88ee2aba119c18f0099088e006875b0cfa14fc1f984a306165254237846d0a2a141c11986c7052a0a84944822295a35bbc06042239a8a218c6d982ed02fe1bbc5688b9716ae2da405386410402088a6d9d3431d8e1342405d4e113b108ce1f9830b001a13dc251867d0a7e11b423785150a0e36cc368880b082a1474a4a84ed10c6045485c888309a21bfc32d8355046536ce2ea934d25e21342185c3f3020e0c2a059c0b3005d0c2e1f984a30cfa36cc03680e31dfe0384062875b10c60c2a770c365062536ce036867d07e6128c070853f001a1d6c35c8db3081e50e49a684689b670314081812b1af61d5c19d8331067a52e4175824d0dde534c6d9402b8e660b041b287570e3654040158ee09e0f15e42c3865a97f315c45fc43f38eb615141f9816694fb092c12492a706865bba53aca7529c229f277fc0651dfd294e32d85231441005600a801301dd0fce6f1867d2a0a0fcc36592bf0d8a1afc24c8475027e00343ad853f0e66114456680e9274a294c1764acd899a45c2529c1730a9a21ec3c280c5027e2ef452987a50ad202541aa824d0686064c175951f099a476a529c37714a515a63d280a10ad10fce6f1867d0a7e1d6c006806d1e0e11a420791b5159a03a40768eff018a5344a82836b027e1cccae683f320d23cfc1aa91ff2b663de602495eb2b013d0623f8ca89e7f0aac79f87af8b5e1b421f9d5cd08d2103c2838515236a534426886ef0dfe1bf427696450e5a1604ad98f3f032605fc02680950f5e10441f94f3f855642fa783c67d01d227a4a824acd81d214fca82836b2cb6183c37f85a9242211a428a850709a101b627b800c80570d54a88400d801a14fc33e802b292a037c2079447094611a40368c93020e040c5668f7112e607ea566c00d0a7e19f401594950206041c06f84a3081e11a40368f01288e324c07080c50eb60bbc35c830ba9722eb45de8f1921f243dc1f68ace85df57a4368406d8cfa0034251853f0056103c23483cd292a036c06f944729a21d6c08381032a82563c35c864500da07f40fd925b031e4894017858d058251fa036c67d094614fca4a8107081e11a41e580e1018a4ddc43194b9177a2eb40368acc80570034177802b06160a9c33e853f094611bc20b846d022a29840348c9306d2521419a9578861719f400684a305de0c2c150802b08da1d6c7834ad18e0a2eb45689319158d3c1e944853f0a8a13ec271875706760cc41758ec78dde534c7838db396162b7405386411edd218e1b2964486170bbc015867d001a128c236853f08de105c20a851d29a2)))) (q (q (ReplayFast.packedGroup 6 0x11d41aa9041001a0bd40328bbd018a153443891d30f5e537c56c402b805609c41aa800d0a8a1d8c14f8601041219ec1ad82790c8e103c32793b9287209242eb83a714a9191e015854504e200343b18601053e0d6c1048355206e18a435c864727ba2a4c1768eed2b012a4e3148051041209e407380eb09da13dc460845927ea15fc766460184e21514015800d0ec60a7c30086b927ba18a4327837f09ee1f545de80651f051f562088fa28c0309c42a2802b001a1d8c14f835520820bd40338b630c02103ca1c8e07074e02540628a930faa12142b2c5650a991f56a5c8b228c0315140068763053e0d540629679049a0d0c2768e7288b3144428d846884e341041388499093a0d76062835c84e3410401580c5001a15143ea84590da218a413880eb01ce059c1a8837f09ee13b41ae840f0a4618047418343058609e446084690a1a3de40fe82e524ae13427bcc40f08d2143429196d12a5215fca2283b126ae1344776c0950dde3dba741c52305d6133c9ab96ef2589180616092f305ce06bc9a1844484e31514006802b0faa1164368862900a24104062801502ce55fc1a884f706ba103c2918445098e133c17682eb28b60d1c0fd8dc30342149c54986010a9a21c443991d30f7a09c4a6f949315d12a4ea5c8a4a8c0312142a48c2f10e221cc8e987ff0f7a09c4a6f825d04022ba222cc02b0d72116420785231c0e2a4ca1c44598a8a003401586b90ec60dfc1a887d52082031422c960506ba17ec30094f90ac60bac37e96e71d05158e1a182c12a51116682080c508b2181c1aec35d1ef11166820854502561ae400a800d0ec60d443ea80c527be5124176834305820b14377953b28d200842fd8b691efa0d762b1830a85df064c02641cd9d5608dc223402b839a00ac4f4835d0932193c14f93b906aa0dfc1778d9908b2082490482490bae29560c4860e88b312649dc864f081e005417a8eed00ce2d8a177c4992772103c1aa854101da039407494d108d20bbc0c4860303e63e0491242efa7721754327835505de183cac995c72cd90d764f481cd053e0d542a290410a4a0d7422c86bf08a240dcb3c824d0fbf0d0c1a4926686bb27a401581cd06aa0dfc14f85450fbe03ac0738209207e560418e81932a3613eca8e853906b91f7e82089e92cf2151429281cd06aa55641bf829f0056031400684fb0a721f7c36886290c9a014452a806700ca11a4a14851509ce1c2c5308bbd0f5d295629c94d106aa498c966951b2d3d1f7e1aa86b91b321f7c1268d7b06920d2c52a504182b227a281fd593017540f6024936aa06f0d54073820927c6092402380baa0030d540c9959d0c420b9a7d9c72909cd3eb60bb82489f3b027c3d24f7f8b62196a774ceab088d25ce0fd86d117f248e20e6c02b001a15140e68ee90ec60d44152815909320dfc7bf8fad12e63e74368862900a13eb60c795f505e201347d5c5b325dd3e76373849912e61b440fd942320724edca8d83951f393e9e25b956e9dd3003477484750a8a1d8c0ac80c51ef315a42a688730f7a1e94a4980a117fd3ba60e68545001a1d8c1a882a51ef205640e9802b018a14942b492fb1f1a03142a285631e3e388c87b9103209a2954774952122120b0416283df25da1ca42f090d08ad315a4a9994b9147915a6a5c8a448ac7121423f94b9163107362a2800d0056158c3b1838709320d447bf85690c52192c35c815906fe07327cec5e3295d07360288545039a29747ce8fa38a9a3e7ea0588729f3b1214a9a8b58839b5a145de8065039a40e4a8d834f0e020b04aa2921d0bc22d8c52a45698932103c22482ef16c5158e015856308ea00342b44f83ad0651a22b4c0c50a8a1d8c0ac854d10e61ef42b494b907e515a62a688750f4621cc3de856901fe01c48e18df517e53cfe0628f3f1b672ef43d785691b653cfe03281cc8ac700342a28763070e00ac2a2800d0ec60d4429285630da218a45fc8f7b00a20bac1a382c1058a1ca452ac4fb1dd214e457645638a8a00343b1802b0a4a0d4479f8345068e13ec7748539025611a46bd856288231044a9e8a54897312e4a8e41cd839a15f47c14f8da0d20edc7c4c5b305d93e0e03281cd28d215c416095769f030b04b22831703da48841744f7fab264b127bed0f71e3e076c8684f7b8b5a4c5432d4f79ab264ac279fcf270c1e0bac2be87009e4f169c2d582e886170c2c5544eed8d72110c111c5a926d500ae015860727d6088a764c71519953b1e295925c844700ac11182a513d1088e0158607093a0034111840703fa4dfc20784692c8e149c2a080c50a9221c48e98ec91d8e537c5254ec98a9221cc3de887123a609c4a6f8463a9462ba2138c15129262baa111c02b0c0e1274368862900a215141ca845f08c60f344f483510dce07ec1118645295e12bca8d82712a0d12be1ac835b2449088e1e583510a4a08ca07ec04b01f900ae257849d0056088c4f4829f1d92101c36893b927053b264f48223053e00ac24e84af001a1ae45b181591d92103c20184429d930d5406292a5049a0d0c2788e739ce6324c763cabb29362932739cb971bd715242a6852d0a5211fc59447afa9722b6a310c3552d350eb603282f4844700ac24e84af001a15141d684070ec6088c1c387ae875b00ac00685450c02088e3b1835104450d76a6895c6805712bc24e802b06aa) (q (ReplayFast.packedGroup 6 0x53327e6c2372a453eb62e792969f4701149414f9f8a5e51cc1bb4f1183aa3c427c4c52d0a963f249b04aa79f122a9c23b8aac9f13121423f8cda88cf14ac2334aa3890612245514f8386a646627bdc113021a111a79fc355031250121e2c3c50a8d3b360a29341029d3af6162868d25193a5e31c88249bd71a7c6edc78110e936cea8a882e99271a2429f8468972f0804955942c90bf50dc37c885e96e3324c23647738ee63f82549ca9307d60f948804b69839607242b8940e96bb1afc6b348a383ca228a108c21129d51a1e343960496af0d240288629066e09325a8c037000520164028dda95db5b4474b4acd8a66526255dc141283929d6439922a94a714ac7e6854893d314ac2968ada92e70cc418b47df83260b9a3d7cf9f0a9100ae006854500561d8a3c8c791028d1bfe6ae94de8dfb3c7c0eb90d08c43174c57642e58b5240f2015c16100550246295852d0a522d0a015cb57070e00aa035c51108d500ae03586790d021acc356865f208200ac006854505ca024429c865d0ec60f4c4b99239177a07ec52e8ad90a5a152443888d328c23b343d74091a08215140b3806b0d4e410400683510122188233ac4cf05d518863ea86210a9221cc3de84a7260a051c5378271856e5ab2048c06b0dfe0d4417286790d021ab4820800d06fe02449ee81cb177a1bf2048c06b0cea19e434086b30d5a1a9c820802b001a15149cf87df2ab213ec04882eb058a09c49128bbd03f61bf656c86fd1327033ca5c40918dde264ca2981fb0e024894a8d88b90121264e0e58bbd15991f7e20786810a4650e404894a7099e0ebca8d96c127fd0b96820854505ca059a3eac52b0a5a2932172c06b0d021acc35686a7208200ac3ef84ed09e225cc3ea82e492e713b41a882c110ef0d647d142e585ca4f74a0981b88fab0d441bf87d505823e8a3eac7d527ba504c5de84110a9a129c43947df80d61a0435986ad0d4e4104015800d0fbe21da37fc35106b21bfa43bc2e51496129c3f8c52d24ed1f7e1a8865f1bd60dfc43888d30dfe1f549ee9413177a2b6437e9461019e1eba3eac0bf2b591bfe160831726fa0baa310c73f119e215c2a4922b0a562aea253c7bd028e02541aa955504990b9652582e50a5a5282172ca6f29622aba0dccbbd14b90226460846c80d701ac4c98545208207f40c781fb28a64f74529802b02ce0d441bf82e5037211b436883950bc601a49488ebd273a129c98483f5081e52bc22280892a35129e36893dd1ef6509c4b941b9893a1afc27d85391f4e50440dc84a7292e4fdc91244a7aa4217843f842e589da13dc460846d1f96143423a84990c8e15341728b9680d741044c9802b001a1f5423a8499093a1afc2a6887110e6474c5ab835106fe01ac27684a71fb218845de964514ba2b6429695190dfb2dc45bc966116cd18864f490690a9a21cc4608fcb0a1a13443109304894f1ef443b88c11f96143432386ef0dfe133c37e84a70bc24fdc3ef955504f91f7e46087bd03922da40099449056e1f7c5258a6f118e29d23efd4930fbe2fda253c72727ee073c0e59605094d21de5de964514ba524c5ae406b96ae0dfc1a887d50d7e127424c84750a8a41044c9802b001a13ecaac85250a723e9ca088db316a240044f4819510ee11cc035923a90ef126443b83d10e6a29526d9c5391b66143427395210bc20b048f24db387a23eb25a8c54d10e61ef45de827b14ba2b646d99493019e2d42766c0cf16f11f562a29041132600ac006846d0da218a40b3835106fe3e2475e84ed11822ef4b228a5d1f064ee43ea4ebd9dda18a402891ff08da0e5498484fb1d7a3e9c1e98415082e103c79f903f1d9a3afc0264f8980563bb42a2800d2082264c368816706a218a4028837f23fe11b41ca83cd09ee0f2c7d68f8928760b14a8d823105cd3eb66a2921d0ac63e8ea9083169f132ef4b228a5d1f072b645ae8f818a5a528a7bcc6e70c1d264e015966f07fa17541ca86c527361ae4820854502561fc4307811d0dce059c1a882eb2bea1bbc79f84fb117e1bf4253841508de149c4c94f3f872a4f341e9923a9ddb144428d846e8a1b1434a9c4e83803a004c05c41b98372573a739c5e30b191fc60bc87f099274f341eb47f186860b143f84b57a0824962549d10507be442a53ed31707f503f607e83b894ab1634106965493d30d5453e47df80e219ee7908f1b07ba3c72323cb5709a118062b883d688cf41e42a5435d8a561d1a066c33b06620ba2046c52b208900ae01586a70d0219e433a86b5011a0d5406690410c023a4c0ca8021058a0baa066c02b0d6a003435386ad0d661a0433c8675011a27a49ee88d5177a0d542b4846708ca1184062837f02b20d7433d80cd06aa065475580210886111c28586468cf709c41628c930f5d0d761aa854506ba14943ef4647845e546a2b4c1731f590d761aa82492b0e0932046c569005619d433c86810d661a9c006808d08c215143b1835106fe056427b835d273e50e41d7867a8c031bfc37e80208ad300ac04686b50cea19e423286810d661ab4353800d13d20d441bf90412afe15a49cf84472a3600842db8f888ad355fc00a808d018a18042b4864725f6514c33dd51b0041191e46a8bbd08223cfa300c40726fe3e241df4271880e0e4c1d4858c805709c401584990d961afc81b827100561b2c36293dd0d7e) (ReplayFast.packedGroup 6 0x38f4963886f8cea3aaa3f2d2bb1b510ca64de81f1000a39146fd81d31b8e4c048f188890b8634fc11c83291c920fb49bd4329937a07c40028e451bf6074c6e3930123c622243f0921f0b8634fc11c82371c9235b419487e507ca38fc64f8c571c951f962c88dfb1b8e4c048f188890e16170c43785f3193e114e34a8e4a865300cc2c894c6833f108c1d04005937a07c40e987370e6a05cc002870b193a0ca47028055253e1f843f3831b110e39741c5803900f201cc2fc83e9072a3a043f282cf111a067c0c684530b19067e2e6816d290e067c74d858f0b621b6c74a934f0c2a115474c488d808e35e407984571b2d1f9694f87e51b0a0bec399832706de3a843658760910f074c0f88e05253e1f9c18d870b21ba114c4af4717899e1c02229c1f11c0a01540e982371af200cc03980f301f2365c740845708b61792194c9bd000a0d1c1a083130e2e0ca46d084531b82382417e8695194d114e1948da10cbe16fc64e870b03a6015494f87e723c60c6c4448c57110e0b3c22988491cc1114e6d081f103a643742f292c7046e35f4019845300e60fb40798e8508ae366a194c5bf193a074c349829b065217dc2f883ed07d60f942c8888d12be396c3658e6a92bf257c963488d9c0237f46ff8d3d1c110ca6444888d111e478c6c2831b253e370402982fd0652212416792c71bf91c5e00289bd193a0d1c1a0831303a636b414d8717115f382c35a8e128e2f36dc2df8055253e22bc8f183d907d60f9444485f10b1e1c5c4afc2cf110d1c5e39b873502e61c5c963895f0bb6398a6d6cdb71b4236ec2c88dd11b5a38226ddc5bf0be222248f18dbb07da4a7c6de8e0a9b7736ec6e4c055112536ee6e082fd194d36de2df86931b4236dc7048dc11c16164434d80531b7a17d4444888f24e20c6c43688491b7536f61f583e51b77327c6ff4db78d2636842df805500fa478c4448dad1ba6374498d869b07d60f9464f8dca9b431cdc6d04dad80aa01f48f188890fce0c6c2df8887059e36b4449807908a64c6c2c78031033e08e411b8d7c9b5b221c167805500fa1f9c18d884907b20fb41f28717193e398c75584cf1b6e40ec7584c9f8bb6437488247178e16144428b84e71cae3aac25e84cf0e2d32760f88d4b1a6e34c42e18c9d1b5a36946a885db1a86135c64f4dad83a64c048f1888900be170c45785f107b216542c98d411aa6133c7554da58e6e1a4c34a8d4f1b4308e4afe4c9d83a64c048f188890b861cdc39a817321ba35042ca91ef215a17c41f38d431a8e0e542c685b11a9e1a54434c4551aa100164de81f1068e0d0418981d30e6a1ccc00288690e62355a434c7350e6621a470787318bbe1cc2434c0550366177c74f8dd727021f9c18d88491cce32741ec8eab099e21a2424c3eb260506ce02a83950e6e1cd4399817321ba16342c788491b421cc40d98dd69b431cd43998da090931cd439988491b431cc474f48498e6a1ccc1f58e670e63138c3984005937a07c41a383410626074c39a8733109243740028dbb1b4217e439890d309a6327c435c3e507d6395a002ceeb0e6a1ccc00287291aad001643580051b4921ae39a87330e52375a002c2f9000a21ac9c08e70800b1cd439987e50fce4b7c18d800500f2134c01c87311ccd369639a87330e52383a424ceeb137a07c41a383410626074c39985bb1092381469b8dff1c1e0f946d2878924e20f1c269872a9b4b0f9403c80351b49212677589bd03e2074c42485d91d3e355c6eb8e7b07ca4e043f3831b193b01e401a8dbc90933bac4de81f1068e0d0418981d30e66179464e82f91a6237343958dcb07ca15c42dd873509a60f1c4218849243e223c9bc8dd50e02133c25e8dc90b2a4d1264ec5bb03e2074c44887e7109232742698e791b96030c6d64e7983a60f1c64f83e51b9a030c6d84c9f83a634c40618d2e993b1ccc3954c578b221a542f849bd868e0d0418981d30a22145c0fd88b5137a16ec2fe85d10baa139c62b89f31d75315e7758341068e0c4c70b8e1f06960d0413c873318ae370470582fd09ae308464f86671939315e03e87e71092427c6e249cb9cd60f7c6ad49bd82e60d1c1a0831303f616ac45a87370e6a43742c681fb072a0d1c1a0831318ae26f46d089cb1b77355c73d83df1ccd272e4e582fb060a371a6d0cd371bfe0f7c6fe4c57872a0d1c1a0831303a60f64303886f13e6384c75d82fb139527ce39989eb8aba1d7a437cdfb1b8e38fc4378e50937b144428b839509ce0d1c1a083130e6626f44f589f30e2a394470782f91bad22d639a87332ce521a66de903b1d6d1c5e86987171b8237fc6d28e0d05fa135c16e8c568e2f0bec38b8dd51b42372c2c982dd0db622d49864717a7021f94434871709ae39e481d8dac8e2f0bec0618c570e2e1bcc6dd510588aa396a87dc5db1c5d437639b873502e60e4c2db858ca1a717042e18dfe8bf339c472e83df1a95124e20e859b0bf2124a867c5532091433623e86371aed42fe31c8641155942b62ca83dd259542ae2e885dd03ed42a62e185f4a13f018426b83c8917b170c45e50858cce3f4a841c48920ff033c3c350798a5a4112833c6391aed1e1e2968786a0bf14b46bb505d86a60b8a220c3610881413641788570a914106207924ea07f0d1419f8312902b2054986503dacb2076c0ea8f08a06f1af48584fe1806e))) (q (ReplayFast.packedGroup 6 0x4f2c6c184231ac621b441a48b1800a00c401f819b114f08dc6c148978d8638ea3f2c7e50652225c34a8e3b0d863aba44bc5a106520014b2b8bc890db49c44368dd88fcb168475085a10e661f92440c33910df0d1c175486b9d2a1b0c71347e59c4e1bee2ac83870ec9168620285a08ceb076c94f45a1800a168433a86c90c2119d600285ab0df606c41a583410e6619d43ee82792ce22ea45d2866716d519d63628e3a8b4300142d586fb1c5e168436486750ab612aa2d0c1090b4117a63618d3a8b4314441e080050b561becb3d41b187b216842f4906903621f942f889ca8fcb1f941f183df1cb51f966a383db1a8106c61ec85e920d206c42d08d431cae0fa473687319cfe17c62ac85f08df717447df46758886001428d85090d863f3422545e98b4206c41ec85e91d56110c2ad89bd0be31ccc2f84443800a146c28484451106110a2f8c6c50ebd17a62d083d9000a0ce41a386110bd2083c33a85a1000a0f6430885e9110606c428d850908861b144de45e9800a146c28485e92686111435d844a8bd30d2c28d83390a12193c22486c9049916862f481b107b2001419c83470b4217e22f4c1b107b200142f58cd91d5617a42f5c86b1a860f746a041b5a502351c1f28e6c836306d439881b107b20fb42b681e703be38f40b985b7107637ea2f4c339068e19d22b6c00506720d1c2b685a190de33622b6c0051cb615b473285e91bfa487446082f308aa134c2718e631cce16f42d086db274517a62e184551cc6168444491e326d236ea2d0cc571cc21b0c70d456d872a0f0400287370a360d3428883410a120d1c0b985b5107628843f283151c7a159c6fe456b9cc22d7473541b583621eac1ec80051a9635049a19069036a17ac2c885e91a9e193c5e441b58362350486e85db1aa20f6475584bd20d210640028cd9059e4d0c10a87ab1a96229c2b5856d036a351c34c84cf1aa61bec45988990c8616820dac1b11a8243742ed8d5102e616dc41d8d3707b216ec00293430f56352c1a583391a7a22040da824d112e36944458d310be1229e0b981b11a8216dc41d8d3721ba176c6a88511072a142439b851b069a28846ab816d07b23aac25e90dd0b76001466c82cf099e354c36d86fb116221f430a85a19a9e168469d41b5a1ba176c6a89069083200149a182150b6e1eac6a5834b067234f4440824d1a9e369499741b182e61cd439b8395036a16342ed85bb10761cc41f383eb1a8e34dc6a884571a5a096c02d8d3b1b4a1b0c6a786150cde229c3f481b11a63077469f48878d96356a0dac73107ce0fac1ec8d47001f16d42d8859507160d041a38457001e013c0348d311a6e353c6a98d2d0b8611546a8861504b606d46ab831303d506d60b686db060a15bc3f481b4801f15c41eb84d308aa115c2da85b10b2a0e2c6a78d531a5a35442718d311aae016436d800f05fa34fa398c7ab0e62352a3d5c1730b5625b2398c3d90ac339140028341068e37347148e0506260be40ed8005172507ae39a87330e6100161a58341068e00140f681eb0ac20f646ea85e3118243744438da11a960fa43d58e809b430f64460834b06820d1c1f583e70f56351a443c3d911820d2c1a083471a8239741f68e5b0f5748f427187e28ce31acc73f45618ce2372c6d085610f5600140f581ed03a605cc41d85b11c4e36f44434dd780a62122443cdc500a6221c2fb4dbd9c56388c34a84551c5d36866d08dbc9b77115c6c84da18ce200140f581731b4115863d5800503d607b40e981730ac236ec6ea85e3107643742c78e270d3617cc445921f1b82386a6eac6711b9700140f58e1e9b8300e49c74da18b6e36826ddc00503d636ec2d88e2a9b7719c400281eb02e6368670f883b8e6e1cd41ca8e728ac31eac338800503d607b439b873502e616ec86e8561107639c474a83950b62163241dc00503da07ac3d585bb21ba15842df8671000a07ac39b851b069a144428481731c3e38dc71583950b6228822b0c5610d36389a2b0c1d31c36158401c841d0742487c44585f71c4d1eae00281eb1a7519c600281eb1a7600140f581ed0ce2389a03cc7ab00f119c600281eb03a61cdc39a85c107ca36841c985b7252a19c498d85f70d2636ec39b8e2b1076388a6ddc6991c5d36866dd800503d636f4719805703a61cd42da88490f16487c38084bd1b4136f600281eb1c3536ee0e983e50b82015c7014db78e6a1ccc2f087269b5b138c3934da18b2a0fac9a24d67a41e42a264fc6ab1b413276a3e8cb0937b272c73f496d8e6e1cd41ca8f0c92bf011c11b888d820a4ac2338c3e500ae19c2361c6c31b411f9639b851b069a14442848e671cae0e545104777a5fe4a7a229c03301f201da194c7331acd018e39b87330d22094c3bb400583a60d041a38313137a07c40028d3f1bf6391402a85c3065239443f280631c7a221c39a8733260e1a4c6d088ab08a63922443c88f06362122031cd3f03e239143f280550e6e146c1a685110a1205cc1c985b7144238fc33890dd0bb2392c28881730726142439b851b069a16dc5108e3f009634fc0f88e450fca074c39a80631c9e221c0c4923080c7170c2c980630be6390434a896d1c91221e9638339068e133ca9047e587d60f9471e8e3f0bbe4372194c0051a7e37ec02a8dc7137a07c472281d306720d1c98087e706360ca43f283d907d6) (q (ReplayFast.packedGroup 6 0x1444274838d0ad63a54702859b0bf71e740cf456b80ea06c42b545a183be34ea274c48d0d4e13a22b5c5c10b2a35ca274c0010886099c71d43c78e6e3fa203ac00108860f0439b80751cba16ac1e386b71cc10f1e03a8e5d0002396c1e087370a36144439983c70d261a5c7318e1b0ba21a44137846a878f0f1c246c3c1000211621e3c62900ea39742d580011cb6110c002873706961cd419c81730ba2163400d819b078e35bc12684210d6227fa1e3c00500ea39742d583c680d70f0428d806a8747108407a848c84cf1cdc2d882390cb501d60318e3d03ce350202ec05d25c5018e000807508861cdc0318e610b62194c2b586a71cd5018e00080751cb6110c0d880050e6e1cd439981730c52018c72e85c10b221a6c2f988890746252c5cf8ba50c8210845ac8d6f046e1b442748897252a399c1338dfc89d306c400285090a2e16d40ca84d1110e39921d1c06300020f04203438d91aa11aa133d27123c60e340b6930d1f5a1c4438a887d0c5e2ed2031c001036200140b985ab00c60f0439b8735129616342e8845880c716ac00080751cb606c400287370e6a05cc1d182670d2e398c70d85d110da018c6fe43c7a796386a1d1c3c11cd61ab422c4267979217ec4b2858c80eb0004221800504ce01d420e8bb280eb0f1c2d582670b3601d40218001088606c4002817309d2168425e83a3107e1e4c9b28d468b431cd438044e98e6e1cd4284851709a23a245d384c11766255431b858d0bf62ee21e3c26700ea010c0008443036200142848517078e16d426884e90b82168474484c1175618dc99045a1a71e483c4de44e99d023a6c20e84c117550f1e133859b00ea010c0008443071a06c400287370e6a1ccc0b983c709d23a0420e8951129a2ed41d08bb10c56163441a86970b76478c74c887d252a17647028e9f0e1e4c32274c3c704ce0004221800509d2107434d8bb089d3099c2cd80010362001427493cb1aea067c90f888b215913a60008e22878f099c2cd8075008600040d887350d2613a42e085f32642222c25e84c1243e4e3c1e344e984ce000422183c103620014740841d080e2e7a133c0750002110c0d887370e6a099c74285b10ca61a4c3f28e810b824c8425e84c1078f1c04744426780ea000422181b1000a099c2748a7d078e22cc2608ba112aa2d742d08e9496bb001439b873502e6220c2d88d790b1a17ec32943c7800a107c5d584c1078e3a6a53ec0010886099c2748075000a170453e841f26662eac34c84c11c663ac464f8ea694fb01d4000826709d2179c1e081b1000a22cc2608407174113a639a85b50e01099e03a8001088606c4284851709a216d453e85110a360f0423481730a221cd428d8737000a06c41e085b509d211ac46a800506821ccc1a38267177e2f2c3858715062a2e4a274c4eb09d2252c5cf8ba30b1a11f45d2867908d1099e2da873704ce196c11c8e370e664d7c71342678e663a549af826694fb12f439b87330b824c8434986531d5e4d9c71549bd8b821a6c98348b3800a3a9c4418d7e833f00fc0cf47e58d723a4235bc6530d4a11622d0c5ab000a35f49e58e2a8ad70f0422c43c79c9e00144a887370e6a0d041a381730b5616342eb85d3062a383475b82fb171501d60008daf00ea01e62218005176501d6002841d083e36d44418d60800301d400081b100f20f1c6ad85c126f2222493888b31cd50f1e03c85a12cad01e600080750b4206c42ac85930e661d7c34986cb2d0a17042f9888924e2386c4598d3a80eb1f942d08e9f1cba000439a83410e660d1c2b585710b621c9c3948e9509a637341898d4b00c206c401c80752d0a01e203ac0751d321adc4364075807201842cf81b10b8e0f1c421884b243e1e4c1d080750832108c0788d79116308dc05f456b8fca168474f80011c8a397437780050e6e1cd419c8509068e145c0b982eb09a236c40ce82dd0982006c5c0858d1a9617840ed8e0480031f942d080011c8a3a6c74f856b116238140ed8d4a916316d439a88b090931b2c194456b8002168474d85b50ad63a540028e5d0a36142471393cb1af2112c2118bb28ad71ccc5ae8ea080031ccc00085950b2215aa000c84911162224447921f24e20c6c0008e651aa622ce2e083fa800349c40d888b3000236ac6a080572575225e93887370e6a252c2c685e1253637f2000c5b503621cd438084bd0746000497148498b8206c439a88970b6a22cc2f9869306521c0425e8e6b1b7e010c1d1883f0f26356c02b8848916716d42e087e503621cd44598e511c7a36a40218701097a0e8c41a9271137a36dc6e384d300c20f1a4decdfb03be34fa459c1e703ba34dc2da87351aae22c638084ed1b6d225e0d88e4f112e079c6a948978be61a4c1948eb8910f2e8437c8b7c8fcb221c2d080050fca225c722870b078214441a083470a2e3734273831709ae0bf45c648978b425a1436585a11d41221e44b87e50b4222c445981e7110e5a12459ce550d96385a458c1b10b961a4c983888924e222c41fd8d5a916306c43658d3b0b961a4c53e9306912f39ac3f286cb1c351f9619487e4912738143858341068e391418a81db05f62e42436c7370e6609acacc45e98bd2353a3f2c7e50b423a8475a8e6b1c76225c757859503621cdc399886d0ae21a4422d826b1b3e384c02e88931ca921b60d880051162) (ReplayFast.packedGroup 6 0x1d40f38dfa80eb06c401f8063001e1a6c6e0921f11164f0c20e8475088600145d893070b7a22ba031c0010f560e5401f800f08ea110c0d887370e6a05cc03180751cc23a5401c841f1afa01ec75285db0b1a16d475381111c12077c02a8e2b12be366c07b80770f16487c6c38db4822301d4000807b1d4a00140348fe31c5501ee03a8e2b00ea003c000807b1c1200146a2865f08ea044203dc075001e018c730841f1afa00043d58e95007e00e423a84430362077c9f98d9b12be38aa03ac063001e11d422180051106099c03a841f1ad101d60078475088609ba031c00f08ea110c19480010f56003c23a8443036600fc01c8001001e11d422181b10b2a49ac41f921f0f26222c0318075078e0e34349807a80eb018c03a803e80c700fc00784750886018c0f382671c91018e00087ab007e05cc7138e2b03be16c441d8df68003003c23a84430002018c1d18e7480c7000472b80631ce2003c23a803f080e110c0d88005083a2e7c0f38e3e80c700fc0008e570072003c23a8443036200140b985ab00c639d42cd841d074220e444c848d042a13a473b83f90d2649e2274c697265d12360008e57001e018c73a841d007e00e40d8859b074220d48f185ab000a1cdc39a817327be006c2c685d30bae39ec6ff86751c7d0fe639b87350ba216344ff86ad1cfd018e00087ab001e11d422183c70d7239fa01fc03f0002018a01fc001007e350a1d1c2671c3d00fe0078475088600fc6a782671a750e361ca800f08ea110c39b873502e616c413390fb0b190ca6730826f84ce386a0d9ce9504ce389a0cfcfe3022309a4776403f807e0e540078475088606c400287370e6a05cc6a58d511a82176c20e858d0b6a354c08893851116487c6c38d2e8223352c2e18d3700d23f8cb428bb2807f003c0d880050d2e352c6a085bd1a7600fc694933325d620e442e81111a5a34c469b82691a89044634b83a2807f003c32f84750886257c776400f8002003c01f8d4b00c71eac6a1403f801e018c000803f1ce20004398403f801e018c3d583f90ac1003e0078063007e00044348d42807f003c031803f000239dc33883291cfd01ae0ef8055117900fe0078063007e164422a83f90bce06c40028341068e392c0f3806b1c520c4c6e98e0b17120bf40d9406b8bc6177c7058dc91d65003e031803f0b22179c0d886950b7a003c70d8d3b2d0a17cc447831b1bae3712007c063022216f401f86950b2206c4002800f04de487c1fc806b03ce2e94365856d0072067c6b18641114e2d62035c03f0b2206c471e8039033e358c0358d6c84df16f434a86150b2206c4002888b113e17cc9e181e704de37ea007c03f0b2206c4007888b0bdd003e6a0803f0b2206c4002921f033e34a400793ca84df4db46a2419ba78637da088c03f0002395c70f8d43007216f434a8591036238fc0f393071116487c0cf8d631ae201ae20c81111161003e1fc800e807f000401f8e750d86387a01fc7ab10d6115401f86c310923aba01fc00506960d0401f806b1bee077c2f4403f807e386a03acdd71ba100fe01f8595036238bc2de85f4807f06c4002888b243e38ac4418d69007e358c20c83c70d7e38ea035d23d1a89018e221806309d23a12031c0631cb6000473687ab1d0216540d8806b1d0e01d46ca406b9c82000473687ab1d02018c72d859503621cdc39985db04de01ac34986911c4608dc1358d751c02359c0cf406b800239b43d58e811c8209bc0358e891cb606c42fb888b243e361c6d740759116487c0cf848d1ae901ae0008e6d0f563a041ca8e5b0e6e146c39a834d0a2214240b985b5107628842c685bb0bb63a1c34a8e8d1c02165472081dd0eee351a031ce5b000239b43d58e810b2a110c0d8800502e601ac6ba80751d0a108c0cf921f1116018c74485b5071a20ec5ad8e010c724f0c6a340639cb616540cf921f11160e2c7208d951d0e176c137806280eb1cdc7bf406b800239b43d58e81000a011c0cd85b51d1215c44418e851cb616541c5844303620e34031c7350e66018c6d68e8c80c72f5c36d85bf1112018c5ad893d0c5e21f2031c6310c82253443e40018002018c0358075071a3a02274c2671c45123611b8e22871b3904137c1e71a8d01d600083c108b201ac00083c100ea1ab474840758e6e174428d85110e661a44235826f1c4501ae03a800108860f0400287370a361cd4288873302e6123403585ab0ba2163400d93df071a13a4348846b11aa09bc0768e2b06821ccc20e8a0923a224aa274c6b10d5a38ea1c6c7370d4a194a035c075000a01ac20e841f071a3a544418d78871b15ac246807500d61074031800108860f04002851b0a22099c1c685a11d2901ae24680750002110c27486b71c4e0f1c74a859b036221b4702806b12be17ec6bc46b789d2000422183c103621adc2038cda8d6f1234274856b10da000422183c700c61a6c2d0ce0903be353a2b5c0010e1e1232274c48d0002110c00284e90ad6220c1338d790d6e16846af456b891a15ac35a8e27091a15ac35a80010e1f0f0428d851108d6168600288d51bee1684031456b89d21234031800108860f04002851b0a221b5c1c6856b0d6e1c3c4af8d6503be34a2387cd8b03be34b235bc3c10a3614446c9456b8782146c2888d79008e08dc446846a89d31a4c246807500020f040d880050a36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x165629582668b23566c0eb81e521dd16261c390911e42078487c4585870e07f22bfd4b510e515de295949e8adb038c13d448d869612320d9c3e1036515ae37e800287bb3d1c1ee8f508ac3197c5294553820e040c18e43dd87ba3d8a2a8c45b1bc513fe0628095022913161af8d88894f3f24915448d80020922226d48f2919110e2958748884f17ac2fc4425863e56c2200d49d0e750fe623e9078878f2a9c23e8aa2874f0f9479d439586d20e521d1c00d2bcd0e6629f869108d90e5e39d886109890e5633f827c872719f4369438d8ece024a194d16708463eea137d3a910e5099e23f854a833b0a14909419b8b96427a070c53b0a3d006e070801b03360e541cb839904de15742a7855507b639f473f851e83370e4c2ae854f0aaa39ac73491da803703841ec857f0aee0e540cd801b07d20f6c1f38f511e9618243638f1c8037066c00d819d145108ce1f58f48833b0e4c2a688730f7a4764194838c83370e4c00d819b22ce0e548aa80e107b215fc2bb8f3b07ca457c30486c72205066e07083950726066c0ce915703670fb479c419d872a0e4c0cd915d01c20f642bf85770c121b1c880419b81c20e4c1f18f4701c20f841f183931e7a03841f183d90afe15dc30486c707263c6a031ce2d028900a629184d0803728a423a801b0052153443987bd028e02548ec873f0c520e4c39e86ef25d2283a014c02908ea018c9194111822237d2031c7bd122637d4502402da3b20f1c39f40298946044c07083d90afe15dc1ca83930c1201aa011c16f02e21fd200dc475097a066c00d854d10e61ef48ec81450e7a12fc01184a3022611d40ab849b23b21cfc3de8147005227fc49a841b0a5a207a014d1d90e7e18a41d191f104ce129c4bb402388ea038400d854d10e6476439f86290f7a051c04a88750f024e541ec8393005a12ac8bc8503033a008c0318989292647c448540238366476439e86ef0f7a0e5401183970052056407782ed08e6197c4d1891301c2524c51986a10bda420c48f8189123506ce47989b3131a05648418922833b00b423a801b0a9a21cc8ec873d10f61e140cd9395033a0ddc4d5419d82ce4afc1c986ef033a0bac1aa82b10ed2441a0cec57f072a008c1c982c124721da48ae913521c641847a382f903b62052016c4750036153443991d90e7a1bbc3de9395097a00b424c8525033a059c09f85411102476a0ced1d90e7e18a40d988ff2a66067447541b3a3b21cfc31487bd1bea524c4bb819d853e129a016c8f31bea1264133401b83364e5407085850afe15dc2c482331362043c089849b0036128c50f401b803600b401480232d7e16142bf85770b120e4c34986370ca606cc7da819d014e26020d9c5770afe0f641ca83930c1a01aa0cdd39508ea03841ce819b10e61534119849b13f503860708a29036609be2ad855d0a9e15547478e9123b5067614c8189049503860d9854d01c206744f8839310e61ef48ec81470e7e025431494fc81c30384137887306531ef48ec814708461cfa137c1b30a9906760d9854d01c227c4439819b06510446050842681c306cc1378565072a06cc1c9811122ce02540708a05088e4edc314865f0d4e477451940e18366044413789f10aee006c05080a70746244c4c48a33074e0a8407089390a5a152c43991d9267a1cfc0ce83c78c52129a1d3c395072652ea088c9f1074e127c08843a7836615941374111836609bc4f88111092a23fc1d1849d12150e8e86694bd0c6e13fc2124111812a0e8c1d380a102210e9e4f885850aee1afc200411193e212540d98111074e27c427b8524874f0e5c1c9844b14090e8e4f8849f072606cc13789f1080a15347a3916d10e61ef48ec81470e7e0e4c48983a301e612948028a3308b61a548ba43a39226006c1c98029017628140508fb684df06cc5148111872604442ae9166836706cc4f840e1872a0e5c2a080e0836706cc27c8a28836709bc0d8887309e206ca070c0e108d509be13787bd23b211d41c9838d828e025439f8629088e2812194c4f713e909be43984f908ea0e541cb8a29140a1524293852d0a5624e451d87b908d619f40708a330912244a0d9c1b30a91099e4fa9395135908ce48380c9136106ce29585290a5a149c23a8395072e24b450e846908d619f40708a150912240a0d8c7bd23b2067eb18814683371ef48ec814509821cf2088c5590aa60e4c7348e6b0aa2476a03dc4c1074901e602980370edd01d603f80f3106d01ae549867a80c70a1482e403f95b217b45a5400f978a347c2f68ce8800b11fc6804001800200fc007800519b2146c1a683390a22142403183a70465018e000844d007f0ce40008eab099e00144378cd8801f000427884ed1d550006002800f08ea00040358d4500d2067c00087ab1c4e000403187ab007e003c0d8869b1c36370490f888b2d0a17da035c06b1c36003c03181b1007e00043d5806b1c4e1a6c6e0921f1116066a035c06300021eac01f800f036201ac72e8e050072166c20e8055074220fc3c9807500ee076c722407580021eac01f800f08ea110c07b80f91b2e257c6bc406b80c600fc0078475088606c400287370e661a6c2c880751bfa077c9e1806b1112094c8f18079084235bc9e5895f0ae236449b48e630d221ad47354079801e11d403c4075801e018c34d803f0362370490f888b2786) (q (ReplayFast.packedGroup 6 0x4c05d48838a720f2c45b4881893642c2437c4850a9921b63478fd890d71c7c38c81b490d314b4a8c48618a561dfca1b45fb841217a4143827723fa17ec123485fac320dd2424c53b0e9d20fe3148426872f049c1cb44538d121a0c0da424387d2114a118c23104860d3a41dc093120920e68db9396906f0f84245928725c5205601c83e900aa52fa3f2c447258e000a3f1c1451186051a3d7c5330f311eae3dd88c50f3b051c39f80950c52391a3ccd1d311a6537c3a480c50cbe4b9200dc01b1d79110600d84408eef006c52a47618036571a39bc01b2a051cc600d8a248d1b006c346468580361a120e3c01b038d1c5e00d93728e23006c9ff46fb803656ca33bc01b2ab917ae00d90b48b1b006cab3456780364e4a2acc01b2a01116600d943c887f006c5764433803610fa1a5c01b0f310c5600d943a84fb006c33b427b803652ba058c01b016107d600d92a083d7006c94a41b580361632017c01b005d04261a8963c81670a5413d405d87c24bd402e403783d61d841a387330682042418a834b086600dc05985e7000207d40da928104fa17aa1a5c3131ad50c56219803703d61d8418a8d3b07da388a18ac109006e10cc1a583151a6e0f9422b8dfe862b07ac084803708660d2c3b0834706820c542ac84591a7e0f9422b8e3e8ab300dc2198d5707ca115c73d44598002179c0fa80b30acd0d2e0f587610866042401b85e703d600041a5834103ea09dc4f984590ab237dc2f387351b1e096c71786b3214e138c3884559806e0424059873316f21c2c0f58a610aba2dca22cc3410002179c0fa80b3068e0c546fb8e170ace38da219c109006e179c00081f9006e04240598ba6884f14ac3d741c98a5649da084c427006e179c00081fd021207ac22c87370a3614441a08733068e0724032847308d61accacc442783d600dc22c851b0a221ccc37d93670d6a11a213ec59703d6156400083390e660d1c4f987170d7e0ba43988b8716a62e0c2d6852b0866520c5bf410983d600dc22c85e700020d2c19c8341068e1d844f9968503fa1ddc0da84270d661afc38b859704fa0ba4084873116a616b421980be8eef07ac01b87610bce00040fe968506960d043998ba90aba4abc5d1852b0a9221c46f38159159d1d862ae8387255d17c6256885e88b30d1c46084e306820c5c9128e290e6611641a383411c52179c00081fc88b30a2c147876083934e9418b81c88167000422c80b31bc9116600081e303ba3772059c1e303b237ea01bc03703d6116436383870165116601b81eb0e6e1cd422c8ff10be227cc3d580011c2e37843bb8d3b1c4607843ce47ab80361b9c656479d96fa0fa41f18e1b269a387a22cc01b00021cdc39a8339068e3c9c3ce896d0b1a175c22c81f30c2111662fe84588f3b16047bc47778002385c6f082db1c651cc600087311bca37bc16e8da28e6349fc16d82df1b5116b60008de11ad20874715407d98e24e54672407995f24e5458d40379c4e006c0008de91c8a07ac39b834b0e6a0d0439983471a96078401b807903f2381402a87770e621e4c74f831505f601f44a28b950fc249049418e9b0b5a16342ed8e990f3a3a0436588930cce2d9c22b82808f3b0fa438b8e5c8b5b00046f480370b1e16cc2d6926d1cba3a541f486391d021b2c5c847938e6a0d0439983470bbe0c4c394477783d601e4702800103f239146f48d4b03c20d041a38dcd06264fea03cc01b000237a46a580371c8a078439b87350e6605d46e680530eee01e43c58789243e490493886fb25063a0474d87931076163473885bb25311e4e0008de90b6616b472e944b1d291dde6a587330e621e4c72e83e90eed1e4e0ba883b1c8a373402980011bd200dc0f08341068e16cc74d92830fb60c6c03988491d0203dc6cb8da704d21f8a398c7330df61cc23bbc6fb1d01114e994928b08a51bee36586fa8edf01547f047178e6a16cc38b4731836a3a046a583e31ce11c467138e2307c2387a2cbc00106960ce412390b90919116630886ad0d8a11620f5cd5b0b2e1cc4750871103d600044518df28e233aec3988ea10b2e356c0008df3114639fc3888e55000237cc6ad81e11c2607e42b3471182ea1c443988ea10b2e356c72a883b0b66376473582fd07d63242388c5971caa00046f98339068e3ae417482db0e211cc62cb8731116a3aea398ce550ede165c0008339068e1cc4174871198b60bf46ec45978eee165c73f88c106820d1ca59459780361ddc0ba87370e6a165c75085d70b1a1e4c0f78e3a8b2f39540008df31ab6078401b83e50b2e376403c878b24821c440c347939caa00046f98d5b03c20ce41a385a70b523c9c75c89cb05b62df20f5c1eb1cfd1dde1a0834706251cc6000873506720d1c398476f800237cc39a82cf05b63fc475c473185ce3fc2388c0011be60b646df470f8ae21c9a37ec67d11351b0e1bb91d52b711ade24490448d37006c1268249010e491234ac5f9049119ee00d836104120b0485b95a302862d5cb77802f2b4e2c7a338c35f2d950cd61a1833505cd18be025934327c64f4a059c7330ec102b600d80ad016517ee00d85b10f3117e600d843f063917de90d922a8beb12246d945f390624a722f7c4890a9917a6104828704f9178e29b874e8b870d943aa45bf8a5650b22dec489210916867fe902f2249166e1ad82852411) (ReplayFast.packedGroup 6 0x95472a81d512820a9432a96dd13391446381858b0af2161c2c0802112fa0e1c1bd8381146605d4067891d25aa225c51b89b1113647fc28880371c26095424a81d526b224641528690946f247400c80270172027c6c04a339b3a367c8ff497d8e060ac42c585790b0e16040108019004e059c05c879d124e23dc4b88991019e524c04f8f770f761d648e995b913cd1c0e381815913c524ee0ac88f68e070dbc158897d12763b1c3818ead122d1c0e4be836f056224ec76391c70e05265e4178857253925f63ce8905238e25f249dc5450032009c05c8997127624124cbc38705621b04519893b132d28ce0d58987124524ee1c382b10ec61d0c00690bd12760d5c46e493b924e162c2bc85870b0200841b782b1123a24eca748929113b19f444e49978b0e16042bc858b120a265c4c092d513f1226e1c3837b0702226a4cfc48920cd2496899914507ce44fa445c93f111618e47e0492182ea249448c899f124128be0c696a08e9f504ca37874e94531b5430f86d687e317b403883f0944b046402c876a9443016403f935c943f0b1ca36406980d2283a50ecd8d118104d608c8134896312c4820496f851247f2214c3bb26d610bc214896e943709041178310942f046417e813a8bf714aca3c448d86720d8439a85fb012a0a1c2468a158c5238d237ec1e72779129609f86fc8463148c252407b800208c2021c04300f528460f38dd684670f9c11949fb86c227ea507c00127a926ce15089b294171a9490646e586a61b92219c3690865123619c848c94131924a7f4a058002378212ac0011be5085e10e82168353096c12a416d82da06a2402c82f1009071e2c081c68dfb126437e47178a721c5a4ffc3692d2d03f675f80fc8eef1c443bb45638676158a0e6c239039927ee14692e68e6f0d9439b49f58b4a36624f9c0e919cd19de1b2867693e3126c6c69397028605041e980ad005e0ec493749cb881e126c9e649c785921bb24dfc48509122e924dec5392dbd20c64188548936702d4b0349b182ee05e4399835f069d26b66ed933493570da41a741038206091a4d3c03d24d249b24d1c5a31029267e33381a321e926368f0946292ab255450d494d814225324c4d5fb140d261e01580c892ef524c4c1496f898e147a4b2c3252631257e4458fa492ab3634508428182ea05dc1404951932223dc4ef89272c72279a4a6c869019e47e24a5c94712c224644ad83f9129d24f60ba8353070e0dec7098e1123fd24b637b86f30add248e4da939514151e76277879c8eeb05cc3ba94d28f3b248c3ce87590b02162c96c94772bcd225e4ca8929019e23f23ceca2f112e507c1ba863710521ef48ec879d1401225e5178e97130e24b44da831f112e271a49cc961282e239a49ac17902e64dd21cbc4ad072d24b61aa88fe9257524c4c549238b02162c393892302ea0c62491ca37142e271c38a8f9e923f1d64756491b8a6e5202489c89f0cdd237609f88dc9217537cb6c9460920f14b41ba8791104e20bc04a91d310ae05442a580c508ea0452481c25b21a12376399836b23fd1c0e756898a8d1b3ffc1ba45ad923a25f44c1868d12e915ae2d6856b066223fa2d6c56b06b215e42c581730b5a1b9c38188dd12de269c4a2817d212d23762b586e70b5a0d6c4cf85790b161c0c4b181750346435245ec639090635da2d0c65f0b4116b62b5898706be0d642d689c7146e22f41ad89b5133e08041a0833f0572208c46e88551b1a285a2d6d5331401129625295088ad715ac481898702c2243c01b85790b161c0c28d85870032009c05c85ad013e19547838d7f094a492445e49038ad60ce447fc17902e60b9a479c7490d2e152a461cfa1043a425a2b5c56b0dce261c4798165118523ce4c38019004e23cc4758161017123ce0ba8173043a23ca475c17502e63e5476181d71f09230e0ba817712b6058431c88e7292625843dd91d302b2246429695192996250245ec8c3136915ae02891ff0ad60d4445e88eb02e605d40b088e902fa23ce77d908903b641f2475c16111e1230e37c8a0a917b05d40b981f302c2239a2b5c05123fe161c2bc88bd0caa3c1c24c8019004e03c405c835102ea05cc373856b1f0a3e547cd81d512860b6c7b7456b8dce05d40b9888b0ad603e478c8efb03aa3c2a45ec385224516762c3857902ee05ccb788653049d15a61a9801902ee05cc013829f0b3a15a245bc96f29d226fa45ac17502e64152459c31f06f122c61bb88af90521ef48ec879c914f05d40bc96489147279c18f89cc9017202c4dd489b9caa47fa44bc58102ea162c0bc831306320d9439348938e460f0a447c33106250a061b082809117027c49f45578ab2155a444c71f109110fe0c581f2886719fc3ab4277a17e29a431b8a6c8037006c5ab888906b6568c1048351068a5bbc21f838905d60b9c0c48a85086609dc0b9867b256a5a24446868f068a04fc1a8888b15b62e545e0957b29c12236289851909cd222e09f82af15b11a3629690cc80371a341ad888923da0d448ff82091116473c0ca80470035222e346824505da1bbc31496f28d1b222485b835b23da08241a891f5048e064c346876101ce52a2346c3510412091c1ad888927c616c4a8d91ff0d1a3f64032859a84ef019c03482768b13162444581e32ca5222e77d81e7211122261a88347868e00041734887803a))) (q (ReplayFast.packedGroup 6 0x4c22060c027017a0a8400c80c104320ad40af817502e63e647c981d51f5d086605e82a1052a08644b480a71329086601380bd0542006406082b502be095405e84a3052a05d40b98179027a08ec358821904b6075c0f090e085f725c405389d085f326444b889d104024b4a15ac6c702e6057c0ba817e8503161c2c085790b1627744c094e913f1096e0ba81731fce421c0f4825b132909b60ab80bc82bf02f415482a7128e46bc13680bd054e095415a80bd054e09b446982811d5a259c2a0829512820a8449f820104aa128c2c385790602215432f895708da52541e5894f0cb6057c4a4864112b611dc8cd428184da150405e82a70552251c150893f04aa1ad4a4a8280856b4dbc4a2426d817a0a9c150893f0552251c251825504da1ad498486c1021a2204140426d817a0a9c48c82a9128e0a544a082a1127e0954251817502e604341bb882723a6234c13682b512ce537c069825b1e2e421c8758f99043a34ac87986bd21dd0ad64a3889d050353a44a7426d84da24fc2c3857902e6431c7e19461043a259c8d6889d0cb509b632f867d28c2259a12ac107017908f687990eb1f3208742108974843305d40b990f5218e075c7b44217a0e2190492941e980063e4c21090c482f305d40b986c10d7a04f62c8959b210e077c86040bd82ea05dc0bc813d05260a2410b868104aa07a449388f712e2279c05e840f09320864136901b2a49086612a892705024f344dd966113b102f60bc813d05260a240f48971051e251c47b85870af205d400c8173004e196c05e89d10c82028c7c78fc11f2e1b1c0ec8fbc83d3085c0bc813d047a0a241bb88290f7a08640f4892a84331a0412a837710524764413817502ee086417c901b06c20ad445b42f9931653a450342b591a6474c349825329be4d84a308303018e171440d861b0cde227c3f794e9140109560ba817706ce352210cc92920e224720f4c37710521ef411e813d02f20a24ae481e9292624720f4c13d0932103c1bb8827047a05e43408289051e05d40bb901b0f5e0d8413693cd043259840f4897884333b1c4e041e986ee209c46993610a66474c0a794df105e215c41687eb25c2598418183051426255c40d854b104a086407b81e8847b04f40bc8681042e0a240ba8177122e23a41bb88271052476483888fd2b92103c24c88e520360d8413688f5279a59844804217827a05e4149891b02ce03b40cfc17502ee0da496d413d82f205d40bb82f9042e04f40cf823d11ee245c472837b050a406c47488c523e108f609e823d0a8a059c11e82f9042e067c17d81790b0e15e40ba801902e6009c1c382850b3a195405c903d1115067e09e821705f205e40ba81771212277c51a893306f60a1480d87bb12ed04f617c893b027a05644ef413d847a085c17c848905f605640bc8367027e08f410b82f90a8a05d43b289e7128e14ac2a58873027a47fc12a819f1c2504f615a8217047a15143b2817306aa04f44da42fb82f20a0c145897113ce14ac4cf421785f60be40bc835d11ee0e1c1c089b1050a085a1aec2f906ba08f40bc851105060a2c4b889270a5a267a288c2f906ba08f42a2816702f2161c2bc8175003205cc0138387070226c4142859d1be2384432a80b903aa222a1aec17913be0e1c91342fba57e05e217cc179047a15141b7954a847b05e411e83872a96157411ec83b02ca1e744f141a983ae3cda0cfc1d71ab505e60cf8179070e06a40b2883a835306a40bc8297070e161c2c0819f06ba1a4411e893d0b3a0be44d289670346273217cc51105f60be496e8159124224ca2cec3871ca6226a288c8f5131e16f44e1417986ba08f40cf8179137627344c789c306ee1e7441389c111a616fa0bcc19f06ba0acc11e81a90a221d94a6d883b0b3a05e4a6986ef276a3b1c1bb882923b2245c51a89b9297a1adc4518999140e14a472a89548b3b067c1ae89e713be23dc2de89908a23067c1ae879d02b625421aec35d02b6067c11e835d0f3a059447b89df124e53c44e887ab23a613bc405435d86ba06a428888dd06aa067c11e8769202e248c27685810b161cb2288c16706bb067c0d4817502e60e1c1c08297136220ec46e8d3311ce0d744a0423d914e08f21aec9612106246211ec23d02ea05e4ae8423d82b605d40bc8ee10b0e16040cf86910b1615e401081a90f3a25441c092e50b39067e0d4829f033e278a11dc17502e6566c78b8edf0d62096c7b4419f833e06a414d829f0f3a059c46e8355047a08ec4878923136a06ac4b1832506f220a43de8df51401067e0d4829f033e279c48b837710521ef48ec89890c9e051c39e80950dde24d40d58922833f06a40cf829f13c5067e3ce8377105247643de882711a606a40cf8693042a57ec0a381450e7a1cfc04a86ef0b3218a449a89b512461bcc16b881b0c2e190c44a81ab02d227e4471835d0bf6171443e419f83521a4c10a816911be23bc1bb8827105220bc46987bd23b2215c3ce89050a560d7439e8749104a152c2e285990db619a443e8895033e190a284c5090a1647fa0d4c5870b0215e40ba858b0e0600844be838706f60e04519851111de085c4d8889b23fe245c70981a9114e23d210bc8e9003205cc0138df11ca602e46c088ff042e23c2288c97d07020dec1c38019004e144444b91ff017235346c0489792d2161c2bc81751c26) (q (ReplayFast.packedGroup 6 0x539234bc0590d0b03442fac7bd23b217d2321c77f23e117d60888145028e52f408c803b27d9161e40d82b72165140631c838fa4fa518a181d1d311a60c0c40d407f82220ddc41487bd29a620940a381450c2a01fc3bd892c862b0c541bb4219a9be051c08882190289006e142801a87170cc485941118c8604444f2838b0a0228621c5c38b1462190c4f285870222055c1bb85f512210e2e32189e50b0e0e3c1b58733027e04441d19635136e27241c5831f141a0dd43c88d8d105220bc50191d910ae58c42a645018a52140233bc6772a090e3e1c78a388cf71eec43888c5028e58c42a5467788ca378a321c1590b0f24dc2c38110872316cc1db438f82220e441c7852b10b518d604a861b8c52220230bc49b26b104460888a268c1b103ca77460186ca1c6c3ab45eb814e51322d6c3b10395168e1e5840f092a58b22cec7690125163629f858c8b271254ab944eb9b1a13ac01b4591877a139a2c6c7530eae19f43b4458ba02617ba2c3c391071e14b442d458186d649822bcd041096605da088c165022227922b5c0cf1c8515a620784970a42489c44e95e1002a491c949936a8ab31ebc3d5411182c6044226dcd8d0032037c2a944c38a62136a1dfc04923cd04460ad8111126e280c48884c3077e28e2261c111140655b4261853109de2862261d51902a215644d0438b87160e44a1b86f90985044627c816313de244423d811087730ee41db80130c0104461c5838f022114061c8838f2622140226dc13309b6219c3e894e08ab3031434792e48aaf14fcb1345118536063430181fc8a13451c7b181db21dd13ce1048333058e09244b78047005d116622c916d07be461a22cc3eb07ca4572229cd11272a3202226c5950883486c6fa43bf8a660efa20fc49711910efe3cc91ae8733019c45f40cd819a59121c1cc7f0df2343a1c0c5930df90df6141904286cf10c475f435d8a5614b459d432b8c9e0672194c32b10fe11b218ac82f10ae209c469852b11e62092180c63710490bee29a84970f59006600c89f085f300642ab42b58032114a140c01910d509f600c867a84f7006434d40ad803202b2136c0190881096e00c896c84ab00643bb423d80321cda11dc0190e6107a600c868483b3006438b41d580321c420e5c0190df506d600c8676835300642f54177803216320bac0190ab105ce00c8458826b006418a40d7803209f205cc01904f502c600c80b0806700640da402f803200ba013c36906ca072a00cc01900661dd40134033806622d406b4027803208ec06b4019803205844f14019803200cc0ba80d702e64f5c0e985810af2278c2b4860a8033035c0198019004e15ac4b880b911ee027c4754041808204d206bc0330dce05dc0ab80d682bf003475640d781ae251c0af88e702ee06a44b388dd01ae251c3ce895b00660064013893f01720d5c49c800d12bd06a606b89470f3a3b1c4ad419f88fa42120bbc91901ae251c3ce870512b5035e019817702e615ac06b8353012a2854124415f806605cc1bb933d1051035e019817702e64dc42b540c19e0a030487681d71eb903060f281d91e2902f619f85130ea901560538cfa806702f42c38579018206a40cf8113021a041c01982a305320a3406b8655017a03c40ba8173088e01540af89fd13a225d44ca8377104e1ffc0f490f303aa43120f4c2010c6a1a5c12f81e9043a3c2440a90ae83d33e4c76889a31f6d057e223817303d2057c0ea8421083a3eda0ead00f1ece3f048b9805b048505a67d791410842453206bc0190af2035c1dd84f7077d035e05e8033051a041c0868113018215e400c80d702d242c429183f526d505a606080bd00660a642c385790ca9035e2c385810732197202acfbb000640248b3919b00fe168c10e8329134d00ce05e8113033e06a406085810af200640198055077618344a480d5a91a11348ca83eb1eb501560d4819f017a044c08680c112c200cc02a894f020e03c40ba83d903aa256c23e90eb1f7640247ad876f00b601fc99d878b0f1249043cd818501aa1a7c29689ac80ab253c2bc801902e6000c7c98479083e11f44a490af12b613cc1df4033835203044b080bd020e0434089819f0b0215e40ba8173081e08f400190871e123f9c7c9805500660f641f6860d218100ce03f80330832238405e80f102d2252403b92490f161e244a987970ee21e6c05481212802035a11ec1a9017a043406085870af208f41bb894706f60e0414e85090caa220211ec961105247643de91f104c21cf449f89430dde24d20cfc19f035202f411e82550532096c3148825128d096e05a817702e6542c12783551245095611e80bd033e15e42c380c10caa04347238768847b067c0d480c1017a161c2bc829105460a741c1837d12c224fc4a086550a1218e410088810e7e0254968419f870e09b40d480c1017a067c14c823c833f06a40cf82550f3a0a0212ac0bd128e0bec14682f8833f030405e85450eca16b40cf825513fa3a5c4e8425584aa096c23e907929d2247212dd4e91305095612a89de833f038c0cf425592e250fc4c8423d928e1e744a5423b864a26d210cc119007628820d4c17502e606a40bf41d582c602f20d4c0c103a616042bc860a82f340f487081a92149057e0ba823c8183030408680bc8183030415a815f04aa02f4251817502e605e409e88810d62) (ReplayFast.packedGroup 6 0x459a07fc53909ce405c25b8177112259f432e89f30cbe4af423a92511fa6177430483dd00f9002e278800b0e1604fc01b853903a2103c26f851f02aa19642a28769016e035407f8435085e1734026845b0316497c30883dd11cd03fe3dc85d901fd0556242848919d503fe05b91a1228240b47ad918122320e040e6919510660132005c54503a214e406a84e7096a0b843838769202e141405b92bf09e2134c0aa82d1018a116c005804d031618442f283dd034233ac61782d300f9002e23a854d10f61e1443a884d0f4615143b487070b7608541cd8eab06ce092c15980ff0f4a074c00585c103063f5c1f78c9c830740cc8c790cb079249cc0c143ef8b7619dc2f385d707de0f24423884b25be1fa433a9019142e411a33bc67705fa0ddc6474677a0d60f9483b45c1a2a20de445142d1816e14e4b3e936f0b9a0b442e8843107ba32720aac571081e112422287b906963aac2e883b3027a07e44df40d5a57e074427885390a8a0f4c26e84e30cee1d9c32c80d5112219642a286770ece047419d82c702aa489422b83b3090a122403e8c9d0be632ba1d9d1a1228243ac8d1902d10f23d6a06ac4f109c619dc207813f006e412426e83d1257e02dc1d985750dda4c74304833306860b2445a922508ae2374755818b039a03545de8ba683a313c42a283c702ce052c004876900c313c425584d320ea4604030902d1eb6046409b92df108e0f2498585bb0b820f7c8ca883322cd002695f814b09e212ac10a84d307a20f4c27186770ece41d48d18009205a3d6c8a090eb00a6285c912939903a235143d8831701ca074c92082c7005e060c0c5800291d314e42c0967d26de22aa473ca6100f922d605b85cd086a4c221d9c0b707a2225c3f385cc85c3141444b80b70b9a574c17083b2912305dc05745cda57e173493047e7912e02dc22b8465088e0ece50483b300651736198833d049a093c0c582b280bf0504b63400980be173418280090f6e1f9c44881d31169104e5209395148d02be20980af005d23967559423049d238e547839d1521238639982091355237e36586c517792376123922503f20aca464c0f31f7122de2df8b38916b0acc88c400589120012453c1890536473a451cc690df2330a44fc48908fe32ea44dc2cd0afa073a44cc87129c621ea44bc6510c9200ca209c413005d1b7e36f8508912b5474a9084b509cd0e9e7a98233074e4552445c48508fe337a22cc54509560f1c3eb43dd88b20f723ebcf5b0fae4022209c1f5082521fe2428f4086270b1c189487d896a1bb213fc283031209fa435d41328de19c2433c4f10955214e3918f8a8b7f1be458142d38cce0b4c2df4851853e4eaa427c5d103f50f361e68c929077007c1eb480fac4a56e209dc13b25be00423d7d1cb26c11bee18886e92da5162e2cc87ae89d348b4434426790d2474c438852d04cd0ea61d4816507522ae466588b12bf633da1d4c3a906de1bea03fc5c500fd0ea60b392bf07522ae40648c770df613a41bb95fb272a20944148cf31a0e18a440744e98752167455c43a98df6162c0b38ab90752471c60443a99572085441283770c5220a43de95fb028e025441d83a909d20ddc41487bd028e0254412862903560ddc427882f10ae4a74685484fa72a41342958c7a87530dac67b867d113a381c24c85570f7203a428284470bbe0f5c1d583a903964d2412a483b86ee057c4178857253a3472274c4e910751ebe3d7932e8b171bec55c858b1a3520ee0468cf88b5b1ccc2a1904109660dac2d64737a3e24b3c8f947038ca21c0237dc6fb0e6e345c381884f02b220ec55c94a31811213e3818ab90036213c23a847f02b208241a9829310a2193c1958249016e1a0497e93550b352146594892f055e33e2427c3530526056441d86fd0a9520ee2938091105b1d6ca3a47039a2e20b43818ab8905b2ae41a98285105a122468d482d85c648ca3cdc7790f351fbe1b483a28fdb57240b34737aa961bea220c4410a951bee39b86fb1996056468b8ab90fde1fb45778f81179d205627b8b1c8fdb2d043f68c088fdf311c1a9829f1daa02443278ab90fde2d0463c8869272a1f24684880f8f7a202e24c840f29ee3f3a3f7c64f24ee1ef4aab47ed8ede21a23f5c485293d1bee66581591a2e2ae437d8b408fc754643b7d34129251b7e0f386de8e6f2ae439b8ccb02b21dbc6218cf3167a37d43dd91d3125e56e468c476f957224bc3b78c3313262ca23d4d6151be91dbe23f84410b2a2d0c62480a1019e470239bcab90e6e34546648c4519ea11fc0ac894d167d1cde55c87a902b21cdca788cf28e6f1dbc84187368f5353c465b466f8cde1ea43ce47d18e6a3f423d7c8990f3904460888a248f5b044451047ab82221f8a3bdc1110ef505b6088816c80230444008476b82221daa3cec111109d1e6e08888528f3304449a7456f822215ba3cbc11110a11dfe088887c8ef304443bc477182221dc23bbc4c720811dd67239423248d1dbe62294f118651cde59f94f116511cc61b287592bcd13a6088847f186633e44fb83770a56534c41288270b32234c3a487470cd619a427486db23991c5e439932310f51c4615c93268e073024a0b8d1a8dfb0b8c43946fb9a36420c62346e7ab72033c100880f0e1604e235ac7ed23e113ce09a84f28d3f190402a469ba39650b20d8d0450362)))) (q (q (ReplayFast.packedGroup 6 0x151401284f12b5a00dc05b819d07de1d7c288864f26d60b1c38e87250066083450491b904921bac2858a1a858f0c64163831687df14ec7ee93c10dd60b1e16381bd015d06760048297004a56b404a84f1033a1d6c32785c10aca121403e85390ac24d620cec009052e13c4045887e832714ec1bf829706a616140fd93dd031a22141f781c1111a064a045d225108d0096004837f052e0d4c2a284f12b5a0094444819d2cde022a0f6c319062e07b48d2408b80120a5cad693f1006e15149a993dd0176196404585b8833b13c401b84e109ba138c0ce831726a6062c1a186b90491222600482972b5a13c41e3822f8a9a54b4439402589e200dc00482970a8a08bc444966f110e0a5c0fd8025111715f491c488989c21374912843f033908be4438037052e212c2be80250ba61744338875e804b0dfc14b835326a616149ee92a3017608bc01291ea90ff14e4236927b2552139a2dcd3cd10fe1a9c356818d0b7121fe29c93cd033a12d40ea4879879622e2425d2390791211e1e485d503f520ce38e89c6879307ec1e481f28dd707ec0f985ab26c517965308cde8043139c25a86eb05a2571481c81f70bca063401044b783ee42ac91c41f5896e07d4168419d8a4a02ec9518fc6833706740cd82488327064c27347e98a1226fa3efc4ab0fbd16862d08fd316f108d611a824c8fbf0f1c88c47c780061f1c79781d721b51f1e0f08f108dbf125444b95728a13142436f8f3703be43823dccd4517791ec603281fa8f4b0a141048353278e06723c7cabb00651ca60ac80088e0f1f1c39f46ed80c21bb2381c7870b651bb62d9907f16f211345b6468980e63f4c57a44018a5a41fc2a58fd310e631049d48c1a80e701cc344852b210a10045804689a72a2c1233bc2d10a3d168683f85a115b517be9129469282651bca4b45a18b423f4a2ecc5d920fe2b4ca1b8aca8bb32dbca1b8b648b9b188c34845b395b62b248428ad68a2f0e1c004438196ea41fc56b435d849a16c412342d18a2e1bac1a741cb8a36591c01b4193896a1bacae2803281fb122423f8c3681cb0054ad6407386ba152c43891d310d22cec8428b3680c3122423f8bb080171a24444400989da01cc54f854502ce03940398009090a13c4658400980120b44756800b00e6335c7e9865f00c256f2072c54502ce0024168800b039601cc278887f01fa00dc7d38ead027e15142928cd7070229847e9870b0cbe0394a1283dd292e1aec364900102ed039683a916722820bf40c9400980e62a7c005854502ce03942a2816702960b44039889f00110e061c08cb286171514aa542d1801600ac1684193991632241ce8c86826f1414a62407380e6151400584ed02ce03967d3853d06aa0184930833b112a0b9c1e98193112101ce27680730a8a059c072800b026e11d40af81cb158a0c2c21386290b810c2e2a6887b0f0a2a5c90c8a5c826f039409b870b14c22b142a2800b0b6601ca09bc54509e2002c7c6807302ce039409b93b306162ad45628a61005641d48a0916705fa238a2e0c35529cd16ce0af8166826f15142ec816681fb0edc2d980fc80e71514433854502ce052c072800b09a613c41e38f8d0ed23d6c8a0902d20ea459c0298039023204dc96f878f142201cc8ca81d30c210fbe3a585c081cb13b42a280e502cd0d8e34482b5112e5432072c0e506ed072e1aa82c106c651b43ef81ca81cb20a43de8147012a039400583ef0c9e126422384f10b990fbe2f7882f10ae153427883ee8bdf03942ecc15f0015173675595ec81cb039480983770bde265c69240e581ca002c030858081cb404c2a684f1078d018607280e906aa3e9c0178193016e567417395ed058a1c0a004c00900c1170650482808b771c8c18c4551899e45e2272c3b1016e111a228ccc50e7631aa21ad5d5049510be7918872879316ac3044367881e126423441c9a2323ff407b8f28801713b4005406f8536180c368400ba4b213c4169800b00de196424c854503921d8c1b388a3085e0f221b3c367272a3b1c689442f890a46821b3cec719090726005806f093219f43dc84e32a09066e02392a481871cec55a406f8a8a059c061800b1d5a01bc0aac1550392054a037c4f10016030c756813f0cb2151429284d3006e10bc4518367070221fc8d0942514c245448188f6b231a41ec17e806f114a4be40cd442f8016030c756806d07df3b1c44540c38a8a030c0b341d1964e4e5457d40c389e2030c0e8830b0a99030e2a28525255e04fc3b18581001619f4a8284e52c6a48bcaf886590a72134c26f851f08a20fbc45183c910fe40ac89f917d233a43a48398f570b8e01c406143ef87de121403643ef993a0dd441491d919c650dc63743c999564e5462e436786ce33121c0c44d19510d9e9ca8c6a82a7054c55b4313a3a6234c170d4df2bca5182005c4ed09e2002c07f815510e615342418ac085a72ad49ca8a8a85a315143b441d190e605563de8ab50e762a2a0a9d395151904765449395156503fe5529395150d035655b8ab3210a29ea005c54502ce07442a284f1006e002c3b4865901aa4afc09f840f0a7203fc38584df02aa147c08e8437086a10bc0c188e707ba174c30886090b5615d412588e90e5207bc0a9831302ed060e2a8925e823b19743dc91a1228240b47ad918102ee17641c0811d232a0b1c4198c9d07be) (q (ReplayFast.packedGroup 6 0x39c010854510ce07222eec0e7004200242ee867903f648e444386a70d5256b22eec0090042039c3c792bd263a07ec2ee834b2472221c353478f8012039c01092028ef300840e44753841a55c2353c353049a0cf46c445d981423ec22d9c3590fa113ce06580c70ef1093e87591952282077401f84f10bc9039e0048159053e0a5c32f84f3257a4e340738237110e3f8c004829f052e008409e85b281cf093c0048297053e13cc0ac80e70cbe00841a985b300024af49c6837b0a1217646ac45b380c227a42d9854b20fe21c4b668b78849f002414b829f09e64af49c6931d02b2039c32f8353049e18a41a58009053e0a5c010813d00c227a41c08deb0a9513ce29c800901ce0a7c14b802106be48fc3a9886b0d060a0427982370d4d13ce004835f053e0a5c010835309e60bdc2d2824e89e7002414f8021247e0a5c435850909e517662f78d45061e176235fc13d0dd9039e0048021053e083414b80e70452002414f829700421a9e0bc84f382b201842b040e78bde48fcacc402180120d4c0108209050a006c07384f30656193c05b82490d4e166c9aa849925f91a9e010868109e71514004802101ce0ef41ad828506a613cc309c59b1412082429c855f0ebe3f744ff455f8412184c40881bb0f1e06a2279c5450ebe1a3c01041c3838613cc2fc834e877b0ef47ec40e7801200841ad828504120d4c2a2867701ce1f44012855f033604d4449875e8abf00840048fd90a8a0ef64369690811f14ec04740e78012008414286770a8a039c3dc819b0abe1a9c0e5c6bf06b608241a981cb069e0ef43d2c4ed0a491ace2a2875e877b0d4c00d820906b60b4429c83bd0a3e11842cd86b3254a005c78785908d6703ac29c801b06b60a141048353048e1acc0d487a5157606ec7d947b9801200847ec86810abf15143af80e7801200843dc82850cee0d4c470875b0a76006c10483c30d1e039c78784f1002e157c05d835d09c646d414047b9801221b40104025838a0092359c0170316226a0cdc28504120d4c0cd467780a24bec2fec62907ed13ce16481c509e517662f7949727ee3f8c95e940e81c31ccc070451797962f248428b76882316943df43ad8a763f720d3c50509cd023e3a584e6804313c404781a708ea0024010851706a615141d6875f0d7e056417a856100ca237a1d6c009011e069c22d84750a72008428b875b1fba18442f78bbd0b71069e2ec84850a8a0024010808f08221d7c4c385390a2e0d4c0ac80150bfa069c2c48bbd278a0eb20d3c6b90d5a069c1259531254d17f65b58993159d17660048021011e14e428b81590ac23df421acd4511aa019496644118042023c1b180090eb6184428b8411177a26fa208c021011e0d8c004875b0c22145c0ac8f7d0bca00fc887436391aa3bfa047c539004200241b1875b082211d435985b911be35142f7850d26de153443891d311a6139c385843515e64d8404745b982b21582208c36300121d6c28b8037004256b404a85b908fe121420885d90d5a56f466e45d98a725a245de85891a8a17bc93d8a1b09cd10462088ba92b7a54ac295865f274116e61b18517004243dc2dc8f7d0cee3514b37910e8b7300241b180210a8a261c3ad872913d2152c43991d909da17621b1c5450ebe008430880090a2e0d4c2fe84750abe1ca41b18bbd0bde08bc43f43638a7213b423a83530a9a21cc8ec85d910a63e9c2f780af0b7259f444a82c506c502be05b8ce7015d17f601086110a72145c2fe83c7137e1ee432e45fd8042184428b910f21ee17f433bc1e71e3d17f601087290ac117965b5907f159d16e627184550ce115865bb907f15b100fe01f907f16ed023e5a7907f18a900963928318804313b4012800906fe0a5c1a98545011e056429c80210c9e0bd403387b10d5a0d9a010c4f100422224288d2b3112100860458621004222344b58e250b721ec2010c62108b6022c01b85390042067403283c92cb61d7a0ced1b310964acc931857d23ea47aa010c53903f64f74712802081df430c0fd408f89e20094004837f052e0d4c2a281592cf24bec44f8511011e1f3c3d881fb24c60bd40df8846811f00242a28353052e0dfc01281592cf24bec44f89870cb21494288875b006e023c3d886b90bfa093412a834310fa1c2c2b080ef08fe12142f240ef8a9a159443891d3086a06749b080a11875023e29c80ef24c6023c33b489facf212ac310889190fe1d7a444c0650f62373c1e4487f8a723f749e0868306860b241ae823c8c4314e4045887f00ca1ec43758621079121fe045884b259a177437548478fa204d23e7c6b90bfa20cc12645b98ba60f222b0c8db0f9e215c21a8c2b0a9900962768024886b21a45308b4e858f0a5c009818b109616142eb81f283a3596c1e4402583a2220c21a81d1004a00241bf829706a615141f7864f0d8a1acc28891bf03f6282416381bf0b710fbe3af93c107de0d0c408443583a2220c0e8802509320744012847500120a5c04585392cfa1bac95485dd09ce12d444b822f0869074601280090a8a0744278856090670d0c10683170b731c740194561852e157c3628511130e19640fd81bf04aa138625a883283a313c40048159004a11d414b85450abe1d6c36286b3130e15340fd8871244a234c2b294970e16067483f936118a9067605081d0804b00241bf829706a6) (ReplayFast.packedGroup 6 0x184a00dc0090042151400d406b85a2038200dc53b00360a14104835317ea1a3c1e1819b0e3218a402888e1059a3f94278835d0956194c27191b4807f01442fe8b56804313b4004803f053e0d4c06a8021275601ac52e85ef2d2501ae004803f053e035403581890211035601f802b00d700840aa8009125e00fe2768021007e01ac07381931a8a00241a985390bde13c406a82c11129039e07f806b004200fc0ce84f101cd03fe035800906be00fc010822b14b901ae359803f023a17bc6a280090a8a05649d7802110a6297427880ff0c221624755806a833b296c528807314bd047627880090a8a05649d7803f004218440dc40d582a6047407f848301aa42144308a72832714ec91f874e811f079484d407d8452065439740738cce294a030c483210900fe004803f02b236241af802100e6031403084f1158252e42418a4280c31e1c030407389e200241a98297007e4eac03980370116002401f8353052e0e241af833f0a72023cb3e818900fa50a2057d30909a101ce0048353052e00fc9d5854507120cfc1af808b095614e412788b924f64af498e85cd0c4607ac4274061949228fc8428a4c807f13c401f80090a8a01cc0ac829706a60184032851080e700dc01f8009052e0d4c2a2837f01160b1c03080651c4a212c36c85d7033a4f7429e81f509cd01861bf829700c21d7a01fc03f110600fc004854500e60a5c1a983ee811f008429c865d2d8a363423a865f1fa6054a039c6b300120dfc0399225007e0a5c010853b2be222140c981c10fba18244fa84ed082614b42a4933d10e5018629d806080e700fc00482970a7207ec1e483d10ba259f2030c1d103f500fe004829706a61514394803f06b20184039806520720bd495986a70bf20d743e8834b075a1d7a039c1f3031a01cc3af407d8ea65662039c5391fba295c15a406189e2151401f8061037e0024039875f052e0d4c1ac87230c1216940f64073806e0f1c2a284ab007e01840de81bf00120a5c1a983590e5200842c293dd031a17e441985b30622076411d865f0faa152c276887110e6035446987bd00e6518439d8a8c80e71cec520406180120a5c01f81f303f60634030829703f617fc0f9818d080a0f2c29c88792bae49ec9cb85cd0e96295c11d4061a40e0c6201fc4f10e5200fc00482970a8a12ac310403f89e200242a284ab0a7200fc9129397117249ec2368623011e566201fc2970dd6093a010c021007e1b94004403f80fa01cc030802100120d4c394803f0c9e02bc36782f51cbe1264b43867910a2019c0d384f10c1d069e29c85750b5222ac0d39388807f13c439480af00e618440048353004201f49d594690fd21844a3485390a1218442f28517007e0d7c3aa845b232902be03e80730042018400483532c2e072471d842b086e4eac29c85ef00be02ba115d23f10d6142417b817880fb13c40308009004214e4276807d02b20a7c039861106a608bc00a822b00ca10d481c8d45256611d447283dd0bb908be29c84ed02b20a7c308822b1a8a1974b3e8475257a3f8c009936b07ba05642ee422b8c221fa4284856080fb00840398009053e056429c835f0eaa197c03e923f10d6039e308850880fb26fc2f28381007e1a846ed854c80e713c403080090042103c1a98297071214e419e815900fa01cc0c491f508723e0a039c0610042002414b807d2d0e103c1a98389067e14e41a0925506be056411780c5275601cc23a808b2c5901ce3c3807301cd01f603080090042103c1a9829707120cfc29c834124aa0d7c19e865f0456193c73788a7012a01f42b2422b8cbe01840048021081e0d4c14b8389067e14e41a0925506be0cec0ac931d257a1c0411593b500fb1214529807c845f0184441840f0a7200241a9829700424eac1179687011611ca117c72900c2002401084c506a60a5c27683890676072423a84990457197c95e931d0e024ed4200868881cf1e1c5794061801205642788237045e00240ac802101ce08acb3c806122320d4c9d585ef0b720e24284833d0d760932127c4ab011611b2073c00906a601840ac80211b120cf41179679048e031429c80e7049e07ec3d884af259a11d4278906907ba1e1c591424f801205640108d89067a01841a9822f2cf2093411584f10d76446411bc47f090a30ac4c98b188457008403084f1045508be03080210392585c23a822e845715143ef406180120a7c14b806109e21842030c00902b208ac06280e70042515c14f82970a8a018429c850910ce10d2030c0610e0508ae00480e7053e0a5c115861107961014236422b80120a7c073854504ae146c28e802128ae0a5c1a98159049e08dc37686bf1a8a08aa127c009053e15144338009053e039c010846d07961162115c237045604f42f78311292d039e27880090042039c2d086a902b2093c2e8860f2cf21042127c02101ce168433b846108b614e412786790dae04d439a84b50a3e15143d2424f8012008407385a10d520d4c9d590c302b2116c1e3824e8d530d4c9d590c302b200541c4833d06be4a9412681fb0c3f187c2e886a50d211a9e93192b3048d1686004829f052e039c22d84f10c220f1c0ac88d50042093a073c5a101ce008435386af03911776617907f1645168600483530042039c9d585dd0bde1e3c004815901ce00843bc8475177a17bc32f85a08d4f))) (q (ReplayFast.packedGroup 6 0x20a4011827f1a422d1437f96e526c2518402c807e84ff0ddc41491d9286e1ef4013849b081e1ad439f8147180618a495b40af815e0174013837710524764a1b87bd104e1ffc05a8215083203c401182210e7e1cf40a381450c5618cc379803b023e0b5c40d808101521e543b5877f0eda06b4332826301a60782110cd0d277e542a0f1c6b51819078659a81698a46052e30d873e815f017401385170559017602e80af02961312057c05d18ca02bc640802715fe56942549575235e051c0aed1d311a6025428782e080bb333c14a8027054e0a8402e8b5f23f62dcc10088d906e62edc41388290a46206c3fc91d9043e0b5439e405d864a0a841b9882923b21ef401388d900ba300c082d3bf1015017619282a106e620a401384a9054e502c31485b302fa0c9401384a9214a1b1c02e40af98fe0a9c5e28295004e12a415382a105ee02bc5f58c2502fa08040ae85b302d204120cdd6b504410416b1982a7061204120aec6290d561b0432586450fee0be478940af804e12a415382a1015e16cc0ae81698d8e0a5401384a9054e05a20aed633015e0c9415082a7020a05f4018857f17bd041601384a9054e0a842d990a4815f0c941b995691051009e0138105015e066c14882a3175e2dcc5e18bc7240214cc0ae8ad4815f041401380af03360a741488bfb17a2302c60792010a660574572419b820a066a057c105004e08542b9809d03360a4405781e118e6305c63e8c81070241c20f0c215013a15cc0be8387218902be0e98f65201a02ba082c295054e0aa415081050d8e1af480681e116be2e0c5d78b7306c641c43208201118a517c86241e185420a9c082900d0d621b1c364829502f221048d54105852a0a9c15482a1004e04140f08b5f17062ebc5b9827f20e1078621c81e303c21d8c7b144398b0a0c945ec8c730bca305a082c295054e0aa415085dd06c6041421c86cb0a123d948524439804e0a841538295055217741b1810500ba3d943b18508820b05f4606405d854e0a540bf8d450d2603c485290a11dfa000c02e909d0d821dcc02b81051f0e10e441b458597d617bc65c456580ca11b21b1cb5f17364c645d741df85521612013c027070e077a057c0af06c607740f38f1486c743b40ed8f5c83bf009c1549338804f0434013416982fe19f41b14027804e066a057d1431e66077c86f40318aca2b92013c02705420a9c01886c90d8e40345e285fd100e42940b4817d17f500c60898295054e0a84349802701e219f45e283630bfa201c0bf92c72242065c01886130706041c9cd80ae8c27452489f8925092644ca1b1cd4506c611b22fecc650a36177202ec05d000517be61285e58402085a2eecbd918e64c64632421395ca159457f4027804e0a840cd405da142017484e40278ae60a9c0cc86c10d7a0a543558bf9178a084c013817e842702f43a881990e6605fcb1f93a5061e00741ab8213069d17361c191508b73128ca6b4069894601a22b6c2950d0215b22d9d2c7280516b6199888e8b43034c068879a8b134b1c0cc8f7a8b0b0e1c99c457f863e10941b88c0710521ef439d88ca8acb05f456a45618762111210fc2210c6a087a29ec119024a1eb229dc533210104ee090813a8a3b080417f451b86de104228bc53f01c6145a208c41118fd145e34786168a2334444c68c3c898b055c57f44b182ae2d1a21cc0030842428a0cdc43919f900860cd8020895f3e9c0104461841a189a128c1ff1dae094222cc38328f510464038bc484ff08042084021850e082413f8020887310e466743078df21cec90296b082db0ae408f86f305ba1bdc3fa8307040a05b221cc3011a3d082e1059442886b0a64749442b8ee21e2ca64440b8816198c31682050c3905c60538bea82df05bc0b8881a88271fcc0084411842e517c462440199420dd21f8cebf102e1b5a1f7c5030a0e511a1eec0a702924c621e5c1190f550ef605894de81fb03f453c43818cce513a116c52b0f761ef43e288d310e62344a30822d0a950df653088230e1a1c4c16843419522027c5ee432b956a0e5c54543118cb653ea17bc1071bc50b463f98796858f08244fd427d9c42231a12bd4b114c9093e7648c8e84771d8c36a423790aa2c22059c4830a9901a614a80e30d0211b497e8069016508be2bf854c81bb180c32d40d981b2037401740d580020352115c0e31fd908a6071868128c9089623e847f14fd07d625181d50da507b632094b1014e1eec3e08f6f10361fec11241e588ee11fc53341d98912074691a91f0839741c453641c98796070a0e3d11312063fd20e1c8d30a722b349b085152d6d0706a588a6c8373103c36f41a7890e0fc2037c64d00dd067609f85ac83370d54a1a41938e6a12c20aac00907510476104837c80d34a4403440438b3e010a084c1a9038d03fe1aa827c81cf0f8c98f40e183aa076205bc0c508da48944819112816304643d64025a4460042010c0b123e9006e5568ab10cce29e2004c00906a60084142835b071200240108545003602dc01240d58412070a05bc28506a608243278249065602dc3408499077a06a42cd86d101d6050450740258012008400d835b050a08241a9803f01aa1f44012813503361a047ec40d58012006c0108545050a00fc3ad86811fb2072c0cd401b8d66008444986b3001200842a2801b077a0d6c14283530d1e) (q (ReplayFast.packedGroup 6 0x135c77b4621a352461c26b9076811f44740478f2880eb01d48a7461d8a124f7c0bc461ba0ea135c8c0461386860b140f482788ac30e24134850888e3151494242e18a46103c06f80db015a1584017400d8e6614fc238400b80160034170444383c211ba170c161075107063fd9466801b002c17081c102c2057c112800d125e002429682672a6629c433d91d311a605449b0844304b21c2c1818f8b14c50c4ea5094b0801b0584004892f001a54cc0e5c44d1479070611282e10626099c296800b02c2002413b8873266a072c90281c084ef106413b940a8627002c170822502be0584004831325aa17f6a788ae6862728f4a1f8a4885c3002c0b085fd044a0b84005892f0c2614e429689930a9221c41898ac48bfb002c0b082e10bfa0894309c993155d17f61708225001214b4916886902a22b0453780c5117a220c55442e18016057c17045efa88600ba170c16105c224bc0048ae9149616262c494a285c300245748a4b03b307645a5400b82be0d8c170800b075217f42f787050c25185e33e86d48c2753a45718355054255822fecb0f196e14b41d4953317d20d54150955f24ed17be00582e102be2ca43828cb6801b54cc575400b801a1c141708225001a0d8c2a28cbd04ce54cc54f8bef0542128c278800b19621d8c2c0c477223100360af836305c216042f789d30542497425185890017003433e92d900161b4c38c81348bdf0ddc417885714962cbc23f854c8b03057c58a413b8a5a152429e813b10e50b862c0870505c2332a077c0ef0da917b6100945485c31604382858106c617b429c852d0a9221c48e988d305c2335a2f6c89d0bbb0314a5c458186c6057c2c08b408bb70ddc2d9c829020b1ef48ec81048b17024492e4581962a49642c0925d0b1314ac5a745818932003444e867d25b2002c38c80b9020e1b4a215c0b50416103c24d89cb291258b401783d10fcd0d8e11283630b0210ac38280f11992275c2c2c52d0cda52e42a4805901a221cc8ec8584885716041b18705085513ae74b8168885710ac66944398a5a19b421c94b8869b13ac1a684da885715143b482250a5a19b4a5c854900b20314068887310ea47643c0842b297a32f2215c0f10936220c4e5865f0b12120c350902d0bda3d6c08c803513c210aa2c4d1d9139e16168f885f48b03057c5a0815f162a2d2c1bb882f10ae153424184f1164515fe29c849b28d504ee3de813a844b09c460c40fd844a03f229ec52d084e1524438887306061ef428dc21b028d1316296887110e6474c3de95c12376054429e814684e313140af8af302c20d441388bd302aa14b42a4887110e6474c98294e105823082138c3510a5a152443987bd23b24c140a382710e7d13160af8af30a5a49746134439a9420f2e02c83cb028904ee0a38099028a00ec09d436382be49620d6d49317a5060e0d6826282bf057c0c1815918d1057e0ab815e849f0bb402684cf1f55057e0ac84390306093c0af84c506c60ea221cc1590871144627b83c68873093c0c1815f0872378a0afc15f049d1316004815902be160421cc0c5153e2fbc21c8cd288d712246bb854b0c5221cca9695d2887312247ce438183b22d82127c15703060564127436386c648aa1bec5bd19a5093e54f8cd706fa0024530870b2766093a1bec52b06e7528c5f74363a3d221ca17cd4a317d90bde38a8a9685ab14ac2a4887323b2294c213873d0046162a118c499081e0754118949506ce0e64368427f840248ac5298a61084e21c4439887b0cd21c5431f881b0f7a008c1be811b0289060e0ab818284c302d43278ee91365087e016887283ab19e4207819303aa02e41d7943883c70a9c7b84183830630640c18a8103060dbc2a281e302be1da4628925f0912197c8ee863917a6412c0aa41e383063b1c62a418383062a2c10f818306ee20a43de949317b5060e0c1821f06ee29bc74b8ac102be265c5624183843e0ddc417885703c60ddc41487bd104e1ffc1b78ec70a8a09842c0815f018a1da4158925f0306197c88c92c909123042130d493182908862fb9492843f23e40aa41e3a4560ea20efd1af283e43943c8411382d602b203fc4a92855009e0ef802680bb000c0cc87e4804f055c083807f03c60a1c6128b1100ba3334013862902260e3c668402783c601fc63280272a1652b2089c11300fe078c14c8b9b004e3194085840f0a7e11ac23785db295a542c0c9889683c7041c02e82210eca01fc6328beb03c60a345cd817d199a18e4013810d02261624001821f0cbe1a64207846d2612430475484448443078c28b8026843f431c862826b141604f20f1c02700ba01fc6328beb184a33340868113020e078c9ac93c90a4e14fc6638cd12c6e2e5c46991b083c752b40f0c40f0a463f3c95c9356815f04cca0c951680ff055c057807f0532146a0b4c377104e20a48e981510d2e053a03fc07f00ba31f474b8bd8815f01fc57f805d18fa0dcc41388d3015e2f641438c1728c6320414c8b8310524764013873f0c52126c29f93e119b2126c083865d1a8a3aa40bf40af80fe017435a8c7c80ff055c02e802700fe0a64146837710523c8c0f1837910524764a1b87f90f7a302c6258d0d0402148c130821e80ff02bc03f91fb050e0dcc41488d9004e01748ec80b5044207848ec81690a2101fe8fd805d015e0ddc41388d323a6) (ReplayFast.packedGroup 6 0x30540468bee851f088413fc26b02ae056413f828f153e0b5694e842f0be50b460828a74851f57240af427f82b20a3a0a4c201029109ae294815905a20b54135827f05f109ae95f826a85ab0b5466a91c718250b56244899f0a96404c5f842d182ae0a3c54f8ac10a521a6c95f8a80851f14a40ab925d154109fe8e38c1084d7267c2de8bcd09120232103c159185107a60f4820702b2330a103c1e902ae2ad48e38c0483d34e5495f815e839f21548e488b2834318b4b5941918ffe0cb440d4091828212cc0064075884e18fc04240538cda04b4a5c80d100a501a61c59550800b01a41678005001614a40af80750122058409dd25d1629024629481ce80eb0b3c002815f15d201a61678005001614a42a488730f7a19b44388069097a0b3c03a4069859e0014005815f00d248ac43d878506ee04ec58a406981220b3c0028271040201a40058545245619b4438887b02661ffc3c2837702c2323c13f8cd706ca218c1d181a10ed2506cae14091859e0014005813b0a52024209dc16100d1014e530870d00a5024692e8bee80d30b3c002800b0a52057c03481cf059e00140af8ae880d30b3c002800b04e201a41608091027648ac43d878506ee2a7c1a8887682771dbcaca4091932629ba034c9930cda04cc54b4005800a04ec95f806911f22d02002c13b000a4afc0c8816115ba54cc58584ed161e48ac04881d9820a21ca0c8c06902764afc1d485290322073ea518a4a832304ec95f8ae88277001429682cf097a1524438887323a61ef48dd852d00ea4eb2084c82710521ef403ad1d302a205bc1e5406989da0012015d4e91659001695f8075000a00ac57080690d261fbc575852b294a1d243a385c50a5652943a48549084e21cc30a87bd23b205140a3873d097e1bc4a55841b05a901a695f8a3d02c22b745738069062a2baa034d2bf021228f2015c00500ea094c167802b14de05845f7402b8a5a1524a5c866d10e61ef401184c50795001600292bf005654cc09d819100d2404c94e8b310a92149c207944680d30644015813b02c254cc00292bf16162c5ca4884a9084e152431488730f7a47640a3873d012a1bbc22382ed2686063c03441918fde00aa09dc00500ea4afc525402b800a01d495f953300560584048813b29ca47648f88ec7169904ee95f800500ea00ac084c16108e102465898b0b0c72109c28b8b16805754cc5248a4523e218e4467842710ae293491580b30d1e2ae42d18a42800b0244167800502c200aa029c52d0a9221cc438866d2972008c40d8059082500ae14a852d0a9221cc3de8705028e0254a58854500561d8c8288f2900a604244ea8438821314b42a488730f7a476439f87050e7a1664a5889e119ae021409d402b8a5a152443991d90e7e18a443891d30cfe0a5465e84a90422143c3688447086616a40ba82811e690016296854910e64764382873d0dde02444388075000a2a7c147835b0056550c6f38ac4812301d4296854910e647648f8870501222acc0b08cc0812314b42a488730f7a476439f8705028a051c10d907123e221c416781210122058465d851719aa2984529853d05a1024654e83512b5100ae1a8802a80eb03c4048852d29460244296854910e647643de887123a601d41ad8351000a073c1d48fa7260a051c39e873f06860b1404a86ef0c520bc417686870212064401941cf800a5384a678be081234afc574809100eb01d4296854910f61e141bb837280eb4afc231852b039e01d42c441cf80ea2baa0d7d6e50f5a537a0bcc4ed075104be27982068123528c0ec85890a4e20b203ac7ef08e100ae3ad8fea800b07a401592bf0a8a485c185835b035e1d7c1c4800509da13dc33b83a9012218442b185090ac248741358fcb0a1a11b426884750dde0f12002c30b06b6151495f9217005606bc3af838903d2073c00284f10c2214242b0921d04d604bca4b4005a57e00ac0f4830b035e073c2a292170ebe0ea439584fb01221524438887323a61ef403a812b0c161014201942f0af6562c30e81790caa0ecc0238447000a54ac1f9827729c20d0203ac3d90e560ea40e7835b0a8a1d7c1c482530a12158490e826b0c4211b424a80bf00ea079c31141cf93d22f242a4887323b20e048f88a4e835f489c185835b0a8a4afc90b81e900564ebc0e784ed09ee0ea430885632d122ef42f084ed075214a427b82eb035e4cfc37796d5099a15441e383c48ac714a42a4887110e6474c8ec8566839f4afc1858545275e0d6c90b802b0afa073c31a86130d1e158a309d521078515f6095860b285e15f4309951c839f4afc01581e9075214a42a4887123a621cc8ec85670a8a4ebc90b8bbd039e17861a189fe839f51240e782ea8acf18cca708b9123e22d520f4d2bf0a8a0b04a208361242e4f949609427274e5aeca9086e10bc20004276856702ce4d2c28985f903d20e1c7ea402ba57e151490b830b00563faa0e7d58b0026073a097d521058a04ba33bc4cf2c1d19c614783948cc703b46f1425784ae2a6a325c0a1068102162a4887123a621cc5298a6129be5b9401186150b8a1c3426a879d10b6021440e42d18b8a476439e86db23b21cfc39e80231036166430a82d08c8b02b422346358d161c7c3384593881e164a319cad723e22b1a316c00105d1189e9c3887280eb3cdc801913900ea3eba311cf6d1ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x11b43d981c683d3128c150868101c617a41b081e90c0e08ea0f2c64f2a160792057c1a305720c84057421181e2192a0eac49903a9082e0c4843483d30a5411440979b6e025a03fc54100fd079625482608123148c04841d181be15fa0e5c52d0a7506b61128c1680eb085403a400b859e002a0bcc2cf04e102ae055820a80fb000403e41778506157a0a5c5390b2104be3ac8568816f094c05b409786861bea03fc13f0af101e61ff8428803301d400c804d00f2052c03f812f012e14b40298a6e812f24bc04b412f80ea01e45ff407f809a01d40a58079025e14b40bb807f10e61ef46fa827682ef01d40268079029604bc2968a6917fa12242a588730f7a46f40a3412f95be17f451e409795be072c5754079812e01e403a84f717ed025e0a5807902f201e403a922b10e605dc915887123a601d40268ae910e61ef40a580790906025c29f94e1081e148c5378be12b2a417c0a381ad0c520254347844b042218041d7823c812f01d40268ae9245621cc3de887123a653840a5801900ea00145378bdb130a30545f09595028a051c08f8a5329be0d6409180970b0e19840974177820a304203ac07909ee05dc296814b00ea528c554407582ee052c29680790032074449795330a5a1fac562807502f1074645e87eb158105de03c84f703a205dc497801883a3052c0268a4b164607945a7417780f213dc0a5804d03a229240bb8b2083a3052c02681d1282e290a0e8c48303a10796242857683bf14fc207852309360244170844280f301e40ef8c0480e714b42a4887123a601ca0efc079000a4e545ed4079809a01e459c8f8102962ad403cc1df03d201e40f28221281a50da117c7832925088600c804d000a0884a4987bb125e072464242218b7e3fba0efc14b0442077a0f4c1e90a5a528c0f241e980f2052c026800503d24e54a0b8b0083d3290409385f103d1088611083a883d313c455c4079809a00140f281e91f0201e20f4c17703cb052c0efc04d000a077c0ec8a8a83bf4e5452041d9824e03b20bbc485045d052e0b0801881db14b4313854881672d3c11b8b40814b2c0c59c802b168101fe99a854b08fe29b2015c26f2455006600c85dd005601fa02ec49b05c100ae00c80c523ae0134574802b009a0014581402ba9ca1ef40a291d91e4600ac39e405388fe110200cc04d0a8a00640b3402b85ae077a00cc0190056014c052889d0a5a0172052c053005600640268add113a54cc585405380560134a48805300bb32f41898bee80a7013401594910032014c0ec854880571c14015805c80db13b4460402b80322274026805309da162a00cc019005614b4052806d17da0c4c65d406d80da02960298523005614b42a488730f7a47640a38095029501b6015852d003201b48668be480db14b4321402b809a2c5400cc05300321c14026806d00562b9a036c04d014a2b7c23e806c814b0134a748377105e215c91584ed165100663828053009a006492e852909da2cfa00cc05320260134763922b0a9a120c052873300322052052c04d09ee2c9203fc04d1629014e026800500a601fc58a852d0a9221cc3de80a517ce1cec5ea40a5a962051465a812718bd01fe382805300bb01344e9405380a6227402e804d000a01fc296854910e61ef48ec80a50e7633048f88be6814b14b42a4887323b2001463391f117a901fe57b939516190176382805300ba22740269013245615348fb8b371666120c2788b1a80bb1c14026800500ba2274580405da02648ac0598afd09e22be2029c04d000a017423a807f29221524438887311a61ef4228805302ee518432f8147012a103c984883f0891014e46991d301e2001457b8c6117aa26a4a3094df2dca05140a3865f023204943d689cb0402318c181805280ff01fc382804d05aa47dc59d407380e606ba03fc04d0e0a03b202ec005014a12a42a688730f7a01fc036873b028e025402e80e9854e045202ecbe7173205f402e407f800a0134052854d10e61ef443888d3095203a457b8c6b28c2051c32f8095022a0a54153807f16f646ac3e340ed800a3b1c58240a581e20134002854d10e221cc8e988d30f7a03b4036845102ee1cec0a38145004633045f380a5023e518c0d741778e762c32076c54d10e61ef443888d323a603c4026800501d22bdc6358c6717aa26a4b729463028a051c05283bc81d301340029079011a2c12026c159000a07a40ab81e5051e378c07680e906ae09fc05f867d06d6155c2a1813f09ee13b41d4825708ea01340bb93f902d612cc16595130e5a4b0c1dd85df16c61342026c67d0aae1ccc00b826b1e021c8438d8b6308d246d40198515076a13442da804c84af14a42a388730f7a095c6fa949f17fd0a3e0f4827f02ae144413f81570a8a07a495f82b109ee12ac3b4911884af14a42a5887b0f0a21cc3de837704ad09fe0ac81e903ca055c2a292bf02be04fc291800d257e13dc26484a50ed20ac487f901f05ba44a2135c5831e1e19ca0f2c1e903ca055c0bc41e583d209ac13f828f03ca11fc24284f717e507960ab8a6903ca13dc0f4428f8a52528c135828f0bee52c2147c157155d09fe13f826b0a52055c1478a6f089a2ffa147ca710882300213fc1590a52527c13581570a9621cc3de825729620234558426b84d607a413f828f05e212140ac84f70bb62f8a178c159051e) (q (ReplayFast.packedGroup 6 0x2d2c03a8073003616f457940758066006c5a74073832a006c01987d5149228fc03a8a4c8037006c0bc800b00f201cc00d800b00662b0cb308a95058248ac438887b21661e141ac8377153901ce00d81792106002c0bc852d00e601d6253942c80e700cc0bc89150b09006e03a8c51032a01cc05980750036106424482250a5a152c23387871fa621c443980cb018e19848e996e509aa208420680238f7a0514011877a816701d4042c03318a901d64c9807380ea29fc0198a8311da08941168147028a048c08f807280eb065403a9661010a2a543828a9d06b214b42a48a53297221c412c8586810b14b4a1686670a02235c4988023033d01d600d8033151a065403a8033122a106491594b90cda03b443980d1024604443de87950152051a00dc52d033a006c059822501fa0ea42a5887323b21cf439f86f70de606e42338fd30046171430a80850f32433448941b9806630ec8668c528167067443491d310e2099c0599639245633d2059c2670066420c681401b8a5a006c53f90cd14f1006e2968237033a2ae4019807501662ab400d88fb285a24c446b819fa97204c434240b3833a2ae40dc852d046e59840cf8a9506b202cc33d423780662ac48668ac283731c140198aa1153a2a6c0cf8a76812f1a3c1b495f6806700cc95f81b88067018404b815f006508a624487170a9508860ce83a90a522a7c0298cbc818717dc061421f9986006439d85f702a906e60308033806649620cec0090031025e0ce80970066018400c8009075200ac294854519862a7c0298cbd0412024491387690512193c1ca849909ca06a20d3c02b187e14a435b871718a221bc3278593185d025e04b819d80c2006400481c30751025e0198c270066018400c800907522a7c0158cc30a521ccc0298cbd0a46264c58a813f0a860674820846b19a6193c2c984a48067018401992bf00660064004803f850a0d4c1e1868f02ee166c01f809711c105de104828506a60d7c399853f10da0f0c34780eb0b3628240bb89ff04da3b6c3288694832b055400c4193881e064c24a83cd037100ce0ac8019006606540308009075214a4029822500560d4c497835f15e630e46288c3f0a4612242a5905f10e221cc43a862923a61ef442694e1028e13dc6108095185e45e41cd83af034e2ddc14b824d068608340ba8316832b01845404033843e018400c800900660ea203cc52909d100ce294853f06a624bc1af873313262d2c244854b1aee21cc31487bd23b211840a3873d012a1bbc03c8b03005a57b41758f3f032a0b1415a803328ae1d5c2ef832880f314a4244854b10e6476439e86ef0f7a051c04a8875109a35dc314805300562ce459785230b264ba48588b2307360ec41d781a715b20a5c5ab8078843f018410f8a4b00c224342c2421f80c224bc56042198d0203148c441e9a7b61d020d8c353053e0e2209dc2892411040e07189bc816f0ccc4b940898d0215b407180888167474c469858702a20964a30408d89360452030c01900c2023414380b30a5a02dc24f80e3022a058404a80b50f8632f48668cd2816f0584046806100321514a1981e88167058400c808d286600640468157162a0a1c0818219044202dc46b8829016608dc1ba410382ae2c5416a8b4e816f0d54104828701fe0004081848c811b058404681b1016e03c410f813a811b058400c82a1043e08a40468c688453087c03080b709ee0764661421f8e0a02da0d8c061016e006411281b118a208a461c83f9043d08a605a860d272a30fa0d8c1b1043f058461341b180320a841128061015602dc4838325063e2ddc610860703f64d4c0de91f7005e05ac61f40b782c2055c58a80b70361071e46288cf23a61e0c0a884ff028d02de47c800a80c300640309433016e01d407881c70a5a087c61789ed19d605a40b08cb0843f071c05b801902c232c429681e50451071e05b8157164502de03080192866058405b413b99a627842c240b7827614b405b807501e2071c6138cd313c2120c3c3854b01a60344438887323a617d40a741c78e0a04ee05b81b1059e0d8c0ab8529027506c60e38157162902de00c82a1016e002c10f922a816f018400c82a10362309c0ab8b15094619f40f28cbd08ee02dc3c341b18032071c296823b03ca06c463a423b838e14b438b8548838f071c10cc1571605071e0ab9395167213b45a081c38a5248ac2178830811b002c9158873005a0062030c16100c233b40e3806119620c54675406182c201840ab81c719ae34945a7848320f101860b0852b0032018412981c701e208ec241854b10e221cc43d91d30f7a1e140468f8924860864970837511a6006414391d31216490c76481c309da487466184af0e7631a210cd6e5138a0862046c157011a2c5211dc01902ae14ac6698b4b0a9221c444c9243194d08de2578bac80c305840e3806119ae3494241823a80c3071c0ab8237184e018466942378a561c1411b423ba0f2055c5a7423796962c5434d8af2838f05840e38ced038e006429581e5196208a60d88cdc838f058400c81e509460a840ab85450ec608a411b8b4f1a0a321429681c6846f08ec3828236847714ac09d42298032079425182a102ae08a45a78cd71a0a11dc83c42298a8a1d8c11482378b0232f2114c5fb0cbe56943694221aaa62c0a0e3c477043e152a05bc0c5016e) (ReplayFast.packedGroup 6 0x55c13d80b50936103c2238445071618a432886490a0a140c38380c529be53d40b982c70502139c23287691091017e0ab827b0a2e02d4207853f0e66020c12585af1b8610ec99e87c929ea0b1c02f84b5056a10aa041c2e1031603c410a841904de3aac92b84f1022e0b1c0658531095a53d40c487c90f9a07b43de881f100605140a38083024a02a43ca88090ed6186410281a504c90e6e18a8323038d0e4e2518392871702d432784a9088d00c61f4838a800b00140184027800a009a0b8c00502e10e0e0028382872b0014229438d800a0e32007c005001d0e2e00284928713001499c4093800a024a184c00506110276002809c8703001488d437d800a56421b9c00512f50da60028bd086c700145784357800a28aa1a0c00515790cce0028cfc865b00145554329800a124218fc005183d0c5e0028c58862b001464a4313800a3232185c00519450c0e0028ca485f3001467742f7800a2cd2178c00519310b860028cbe85af001461e42d5800a343a168c0051a210b2e0028c06858f001466342b1800a345a147c0051a310a0e0028b2a84ff0014583427d800a2bfa13dc005162109de0028b4684e300145a2426f800a276a136c005197109ae0028ccc84cf00144d74261800a2f6212cc00518e5095e0028c6484830014640423d800a29aa11dc00515c908de0028bfa845b00145f54229800a300a112c005181908860028958843f00145c14213800a2dca103c00516bd07de0028ad483db00145cd41d9800a2f1a0eac005176d071e0028bae838b00145e141c3800a29620dcc0051745069e0028bc4833f0014247419d800a122a0cac0051869062e0028c24830700146264179800a347a0b9c00519a1057e0028b4882ab001467f4153800a348a09dc005189d04760028c0e81b300146744087800a31b2004c009023a09cc0d44009a9b200241418087036e062c09d824a81af196443e40098012090414181b703e5021e34094d880130474043828329b208241b0815300120924517804701ae02ec55d80d8801318a432680510011054e14194d9023a06dc10480e3110e3f94952827b031604ee85d85a503ed037636a86d3082a037209ac00516225984663411f800a024c52c8161173504463b1807881fb0cc49e840ed800a329464089991a2103568348a1d1d55034e22f9048819701540304081a3f60dd43c89421283e209c41486f30dee18ac31b87ff02de1ef40a2811f02460b5c40d808101521e543b5876d0efe034c332818280df00149ca8ce080ab0014037816301aa001425880051a2e032c63f805519fa00149ca83770b66343a02ac00512ca1904a5881ed00aa2f143dd81ff189a19c48e98a2c8197001406580d59d2e347a065c0051a4614bc3b184b1000a31fca99932d19fa5184254865f019501be00280fd000a03b406a80f102c630345118d2300de347c0ab8b470a6205a49428c4c80df00142588005004e109465184a306ca163433e81730e361c8436882550b5601bc99e80a5266d04261ba81092b5d035600280d501fb058c68b40d581aa03b40ab80050a5e03c40b18b47181a288c2128169194631341639243014a5882076c00502c631fa06ac0050e86058c3b180c91a3e12c40028d170a5e4cb4a30865f0946032e00280270da618a40e3873e8193001463f40c7800a19642e640c3800a2fac70a8c648167001410940a5800a1042042c005157d01fe9128565247101e6002845880eb00142ce40738a6a147a030c005199d014e00280c8809b0ae4b57951680670bdc562402b800a5bb2011cd5d2b2900663fc827c800b01840118005003201e414283530dfa48aa011c30b0009002e207935a801308241b087d101ae0a2410483610fa204ec0e280d5026a0922002c079001214a40158023000a150409f807500660134039800b089a30e2019c02b004600142a0800b027e00cc00c805300e630ea03ac00500c2002c0af81c314ed00ae03c800500ea056403f8019000a002c0af844d0056308c0d38c3080ff002c002815f006600ac62040238012008c00280f1033a0ea40af81c30016309a011c0230016018453f831514ed01e6030819480eb002c002815f00c200ac53d4023801600cc6298033001600140af801900c2055454185290452081a00dd3890b260ec4011400b8012006c078801902aa23e400d8019000a1504005813f00ea01e4039837c80f3006c002815f01e2087a03ac0f1044101ce24c864f03aa164c27290d7004700dc03f401b801600140af82d500c22a7a005c00502b2018400c8155000a057c0e1803319ad00260ac800580c2001400d801902aa002400582d10032008c0aa400b800a292a004c01902aa002400c80a511f22c54005922a804714a40298b2e801721cc14f802c800b001400d8693003205540118073044a02143f8800b0b2a041461c40738046006403c815480472a0400d800500e600640aa84bd121a008c1688aae804714b433d91d311a65b94a6f87490e8e48ac21384390262034433586690e1a21cc31e80230add01ce0198ac4801714b4438887311a605bc8ec87490e8e109c39e87130e1a185437b866e800b01d44c98005003201cc0aa40058a5a00cc0a9800506aa002c916922b29c221ccaa88a9880eb08940ec8c3e80e759842968a9701862984545870b1f16497454f401b8036))) (q (ReplayFast.packedGroup 6 0x7fc1068175027101360ac835f01fa05840428353034e0a5c0a683a90616032413b8183019e53842988133009a1f243e58ecd04064764409812302da1cf20a6c14d062e4e5427682f0829b1ccc042822704fa06b406784ed0cb20e0c718873d21fa3fe446291b323a60bfc0a681ff05fa0d3c7879126844f4e540d8c4ed05a903f60b08080815f0c2c0c18277019202bc158408f8442024c1138353053e4eac0ac892f011e09fc18195b90f5206c43e483150f7a193c0a3809501f9023e11781d3011d08be0ac892f02a609dc0d395b90f5236243e483332a5a39ba047c353053e4eac1298053045e2da48a5808e845f068c14f90d8844f1b940c1422182c202120cdc4ed051d06060c086f50c7e066a105c2210416228c8fb8383044e08bc689815b0ab222da117c383044e03c40ad84f9025d089e67882212bf6228a105c20b044305941c1420b91460e0c1bb8825105218a43de8163028e2a2c04a80a11c8e31d20b8c17104d9035e38e82c909da035a0a4c0c9029208920d9c0f1014206cc11b420581321daa0f6c2892451053e029814e83cb15d438741db838609820e6c2250c7205e20e4c6ad0ebd07165dd86f91709070e31c8c8280e7148420780728377081ca9981c683730984a998258814705a41d440198032471461682150186089a00cd56b01e2014c18480a302ce582c00c40a3842606b4192818a8033028c1008019043e0c3410b40198402028c00c87a1100203ec12e81db07ba07b20d9c09f014e0cb20d2c5c9211d0626897913707be3cba0a5c7330a2a1054140814a82d70e0cad0416989da13bc0ab8159015302a403040c78ec6031a0a7c257272a0b820a1d21910561c42046c13d0a66023208fc11f074e08cc0d9414189c60fd4a6e413d8a66480209ad0492b19047e1d3811f07d20f6c7a5411f9e7a0f8c8ab411782c60082034c06906ed04460b18ac0811b18dc04640698582209c0348828821f08940be80c882170c2c19080c88197032c0c140eb86a24e9a065c38705260e2205ac22f0ff901be351873e80cb15c47fd40518a424e22023c161027e0dbc0b2804705160a1414993af0126047c1a0823d0c72042a023c16501960cdc0b0804708ae0d240a08513068a14640a1835b00a218a422d827900ca00bc18e85f92dde01241fb8367016a06ec0fe93fd005203ac0374109a72a08a205ac165016a06e4075ce1d1a720f7c70c40b58c22195a023c0eb016a09a402340b5863a17e407f404781d6032c023831d05160a141498839016a059409f81c3275e024a05ac0b51a6a04ac9f7404782860504017804701fe0a4c0b28387071103fe1a4833700a218a412488a0819705040658161035201443148349066e004c18e85f907ee092424a939e81970a44134828b050a0a4c0658293050a0a2c148816501be070c69993df1a69032e0b280cb01bf0e1c04940cb8a16070c11e8341021618ec314832d07562e3a05acd33201a34d2058c2ed012a5b6a054c08505aa014c8fb80c88123018404091fb01910206029808480ff09b4a99822c80bb024402e889c80fb02e4322405f8b5216bc36b402d86660184a748224804301fc989807f00be0204010873d0dde02a2010c02102c20cec2c6805f058a0b0c1a2808100fe14fc1aa873d0e7e1bbc314820b06fa0dd43c88829012a00b4af682a100fa1da415a875481530d549828829276a0df41ba40818042017c1aa816105825aec1b2858d0e421c6c0da82550ed101fe0b0806080430584030815704ee054c02f802102c21d8c1aa82cf0a6655f41a182c100fe0df41ba94210f22217c3468109104e1bbc2608095005612f40e4959d11ca44d203fc2c106860a649ee942923ea3a8c2eb810f0c3e01fa010c05f06aa0a1c071802108020df424680fe80bf0584030802702c2015402f808107061cf44688785015258d408840aba7761ed4a5b40a987020dd2040c16109da015202fc17900be05840ab80a901e20854055826d01020962055c16101960c0412b830709da0b82054c27b06020a0a046d4bd00c638d4462803b23a605bc0a780b102a1021e13894bd0505020e308800f223901ee015872b225501e636886d70cfa1d8a037c06f010d017e02f807b0106058406581e50ed20d3403c405f80f6020c05a849b09e2058408a805500bd01ee04180b50936103c055808d01be02a405580b50106023403d84f701be0d541d58761005e12e4ab7407b816a020c1aa811700f6012c19a824680f7058405580b5011a037c071835516ae1d8401782e702ae3aaca85816b01220db403d4117815602d4041808d0936037c20780a9888a141417781348107055c04181070151020e05a849b022e020c11c8881020e4c22041c117053a0a1c1508299016a055c10a8d45093603c408393592612149c29f93e70eca3aa40414117804e02d408b95ed0156009c24d80b5022e220428284472a16073402583cf026b55bc0174117850e0a646a2829d0c52194411c938d104a05fc0f640a9853a0a1c1508299016a126c07882150cba22e423685270a7e143c9498765263a187c11c834b010704f40f681c503ee08840b4821280bf02d40ab810700be148c306805d27ce165c0b5809109b60c4c09a817280bf037c2a9810701c6062c0ab827b016a036c06280a90106017c4d9824b02e609ac314838e8153) (q (ReplayFast.packedGroup 6 0x11c032400f809a003c08b82a301960aa40bc809d02ae021c058803d046e04f408e403d807a14040aa403d840230b42809071042e47cc0ec835706060604462944f007a1ffc205881b0cca01a2043c179010e0a0c11d80c183822332058c117044a032c08b804d05220a8c1548179013a15cc013873f119a1fec0589467038d02c6065820102f21cfc46687fb2ab605ec462881b056e0d7c0038351289e197c29f945d0eae03049c581a080d317b415d82bd0b41013608b804d02f20aa42548295054e009c058818b06d220941bb88290f7a146c03440b180ca045c026817905520a9c013806109520804034c82506ee534c31488290dde02c40574065822e0892031c0690475013608b8063009a18e4032404d80c6045c026806582c208b2026c04d0e7e23343fd955b02f61e0446287ff11a6018c0b0820104a6055c349818d04f6518c0b9853f0936041c9ac865f0d3a593412f4063822e0922026c117019601340ab823b0c72209413d404d822e009c0268377104a3a5ca6988290c520da437787bd051a051c04a849b2c1e111a026c00f022e032c11691f1118a474c31c80631c6a0484092818b04de03c428b81af02e5003e08b800f054e0a8c0bc8235001e0a34026811705460a9c0bc806501c608040ab810d04f61cdc280809503be05ca086c00f054e05e41468117054601940268e9701c7055c0788373045a08ec2758531069a0b2a032c00f054e05e4151828d022e02740268065104a08b2032c73f119a1feca268e9702e1003e16a8117001e019414a8225066641c432088cd0ff617ac0c1406f8ff6062c0b8944c80cb148c01381170cee04349f3400f822e009c12380cb031a13dc0bc87690c22003c8a3823105825104124822d0c7201bc8d384750ae6019408980e3081e07845b842499d2e0892123c25302c2063211ec11d2a66055211ac2e11d2e08a2119c03b082508c61be806080ef0f6403b422f87b20ca2113c3d9073d087e1ec83a0841f0f6494c419d87b20672035c3eb00d501c6038806a841b11ec0354209890e01aa101c3e900d507ae1f3806a83ab0f9403541c987c601aa0dfc3e100d506c61ef806a835b0f6c03541a987da01aa00dc5230035064e29f819281ab100c06a41a58e960722018c039006101561b780548113128c044405b80b606920d1c339068d04be48f812e83371d642f1418d855a045c15941118126021206ac4f5102d012e088817880030004025929107ea0352069c5d501a60f5a09ccfa902723b647b94123824601aa0c4c47900d505de1ea846d0ba2042a0bac021010905b60cf878d2775053609f81690a8208c20a5c92f048100ce0198ab8821f043c0d3413981ee03d4762412383123cb479583e32259047e02f936a805700ac8a9410b880e047c03540fd873a01aa06cc37f070a0d3a06bc021010102be3fc95ca812f203cb51406b80d602bc554406b81ae32c404b8ced01b203f4591855900d5035e0b280d8812f03f408580d7196202bc04b40d781ae042c66e80d90eb21d7467583011961035e06b892f19d5035e0858cdd164602bc55480a11bea1f043d1856b01ad042e06c8165021502f691384970a4202f2085ccb11162036207ec15b01b102f629b80370cfa04bcb5c9357017a1dda06bd227185d02be0b180d8812f01ac554408f8482049c168406babf63372026c0cb022e0a9c0c58369008f3a5c0bc403f811e05840ac93af009a00fc0ac80d704ed00fe0b0803f02b2011c07e808503a6042c13b830b0306033c0d19596809b00fc0ac804701fa0584042808f275e0324026818304ee033c9ca81b1015d01360e98209012d00fe0ac804701fa0584047804d0eb600fc03583ad07524ebc04281d3024603240c182772b2a4e543e482d51e4613dc00790f8824705e40e9861112ba048c13e81ad29e2565412c87c923b24cf439f873d19b2083c31492e90705048e9ca84f705a901ae01f804702c2023c026875b02b203f41a9874b0246197c04281d3030609dc0678139286201aa09cc65f272249e411a85ab04a24cf44004123811e05840ac93ae80d73fcc7fb81dd030603241318f23100100fe0b0804d02b21a3c1d6803e809b054c026815904ee01ac0a9815901fa0584042812303060534adc406b82c202140bc81532c72060a023c159008e01ac0ec80fd043e058404281f70272094cb1c95b902f21f240a5812282730abc109406b827201ac0c141398272054c0ac80fd02c2021413b96392b7205e40a6c7c923b204141c1873c82971ef439d810505a904e60a9806b02c202140ac812384ee060cadc87c90f7a37d4199406b852e0824035904304e606dc21f81a881af0abc0a9406b82b203f414b827706a601341ca830305c61f24a70819a809b05641578276808f03f40b0835306be05640268285041221b40bb803f0786011c449871911c20b347f284ed06ba14940a5806a809b056413b808f02724e543ad817902c20214a78804d06be0d4c06b83a90306069c14b80cf0246565206bc04d02b203f40b0808506a613b42dd80d70cb2075416b838305f206f40df8297019e225c17a8ff8827301340ac835f01fa0584042835304fa087c0d680cf052e048ca7a83a909da16ec1d680d7278219641c181bd0d0607ac1a18ff925660d72091c7c90f7a476499e81470e7e063404a8629049a) (ReplayFast.packedGroup 6 0xd67d38027058213b49fb83190a4a0cc419e81bd015a57d42f74027801e025c041401b804600240138011003602042518693001e014c16782f300c646bc0b788d32a660ddca6988251052166431887bd028a051c01d821d0436009440d811b0dba0afc3f98789106a21643cb8043033e1d1488190d1268600040e98f1f2986442200dc081059e0bcc1ab811d02be0a3c11e91af0396474c0a894d5026204b400d813b06ee080406894d32b8220a440d86ef015e1b74119401b8946003c115809e802302040078053059e006c74b91af02f20044a72401b804e00248d78023023a08ec29c8081001e014c16091d311a6537ca3080c50cbe272c11b808d02f2128c2378417006a42cc1988ad08023128c0b7953305e61ef48ec8145028e1cf439f803b0132087410d86ef143e009440d84e102361b7415f87f3106a21640088043033e013c88192570b6e036c07040098012006c013c1570101006e00d8157010a57ec199401b8046055c042838d0932193c9b7801b0706534a004c00902ea008c06b8027071a193c24c83772b82209c41487bd020a051c0ae808e804f09f49ca8021004e02142ed838c8013032c004802303060d840ba838d0d0207b41bb95fb018a209c27e81548013032c1418363001207dc06b827d064a0084a7980848197032c14195fb02e9032e01181752bf61b0c0aa402380c20d9429f80230042032c28b8183044a080474b91af032205e4062867d2929032e01180210059008e0308085012202a427683a90196060c011837104ee20a409f87bd296a37d411283330326148c25280748197198c0b3409d8ae6027489140c182ae0212034c06901bd02d6883910d03623ca2059cf5b03624602050c4df2a25027e1bb8825105218a43de8147012a0874223862f00490066116801904d9026e7a281ad1e9d021e8b2917f03623d6203bcf4d035a3d5a02bc64f029900e65c98715179500d6ad68115010900c62e986e126be482c3964025816a009477d9091211207f40f381a6804b3bec0188003010e423420281b12116502401284310496424c80a9035023200e401a8f8500ae01dc04d86590102562c25493fc8137422480a909705da0b74130809f010a12a40e14077a11212f4267909705da0b74133812904c208143d34025810e42340188003080a06c48459015206a04648448039006a50247c28057102e307425e84cb098e191c84b82dd04ce0964094809b004900e60508031a1361574043908d039202cc2ff80310806422c01c805702f201dc07b848100a63f7c060820f1086487c10f82270b3e12f432c90968183426c5028ddf0b96171c2e79099212a41f43a5827521861d9c348830f0c4a036203bd09b010e42340e480b303a6100c845803900ae01dc0738789212a49c40d290990b96083a059c0b3016b157484d40b38062021c84681c92136021c84684f109ee40d484480b1014a05841d484d721324e2c1c190968163020404bc1610ed100c6043908d0392100c84586930c0e00c47ef809707f6211442e819d083a424c35c909a812f171c2e7909511aa41f2018c6930392015c07b8031045e424c42c86a524e242542e3820e810f0ff477d80870006080c04b934d2115021e2ad8086812f021c1fe80968143156c001409783e613bc460408781423f7c0438003206a0ff477d8097040603dc20c908b268e4d3480a869303a605b2050c087000640d41fe8a051bbe019c0698efb0406422c9a385a9269a132c21e90150d26074c40b8f85083203e40b64097818a000c77d820301ee422c042940700920452043c0870d8a426a043c5d525ae424c22b8fdf07fa1844043849b010a103c5028ddf1df603cc7c28437209223040f940878956008404e406f9ebe46440e4918280d30aa40348165010901a60b2800480cb03d407c8ed2800b032c0028069053e0892002c2a5010e0a7c103806502b2001406580cf04020e1c1bd806f2a49021e0ac82a5053e0194002817d01960134497811d2b721f243de91d9028e051439d809505be07a4114406fa3a6402ca6f81d880d3027c05a96a280cb032c14f82a901020984a4987bb23a6052cadc815904f901360ac816500ca0a7c02680a1055202fc9d78f93054a0a4c14f82a9017e01340508065019601a40408f65032e403400a806f00e23b0476281dd1d9501be154808101960a7c02680a1017e12740a4813880d317941034065925e019414f82a502ca032c10381f71df20762032c165053e013415280cb00a602cc067806503ae01a46fa87bb125e474cadc811c80d3080412e8f0310010196065829f054a014c05980cf009a028407d879f0f42474c3de95b9125e52c408e404d809a0a7c152816500a608dc0e3825902fa24bc0aa81b302b2025c141404d82ca032a023ca4b041a2cba01ecd050c823052013c2f7004e291cafd8377115e2c9a013c16305ed003e032804d001e1904199400f904a045c1128117009a00f404e8179004e003c39f88cd0ff6011caad944d02f603ac0b840478196018201ec04d022e0aa414a826d00de08b2007c117009a003c032803d00d2011c04e817904da030439f406980ca00f4129800f009a045c153806904da01be320907100de2332034c0690d3e0e6a034d319066500f6032800f009a00f415382950426062c0ca831f06464c6201ec00f00c2)))) (q (q (ReplayFast.packedGroup 6 0x241bb95fb1052041412c402380ea00fc0bc94170449002e27884ef001500460c4801d1581002e008808100220214005806909da0e0c32c8011010a002c01f836f09a60bcc87e8f25209e01c480e94b70f6e206419381271fde08a2008c161001700dc276816909a60bcc0b3802301e2008402d806d01260b040138011011201fc26f9521066e002a049c659018e0e0c052907b1ed6074c0554089816e00dc160802727ee5474008833f096a002c03f406d82c205ac008806080b71da40208762809f082c169404d8c220034903404b809e02ca022c4a3094212640258045010a00fc029849d08ea06cc8e08147018a033c3dd87c10372060c3d18681231204040ff8071009a206c15c830a809b00fca4581ba808b1284022404b8932128c2508085009a011625190bc805300a40ac8022805305640308157010a0e34048802929e6507c3c88629012a06ac1994029805205640ab80230eca0442014c0c101e20564004c0090102059c01480450482095c18b8377104e234c0b4885507510116042814f001202040b3802901da4e5417881cf0145002604080850096011412b91c700120982025c2e1238e002411440458e761ef44148377029e0212014c92f008200a40b340418126010433e84a3001e025c497805b0c5201b402292d90d7218a4497804b0b1a0d94198833b0a7e10cc0078e35012a54742dc888b03f501160498021125e128c02080230b06544c022851706220222022c021008224bc01195130b06024c02295e70cfa14fc251800f013e1ae432d81fb1c4a4d6204fc093008219f4251800f012f1b4430384fa8127016c49780410052008c13b837d061656c4158406d804601b2022c02100b619f429f84a3001e01041b2874d0b06544c02283930cb618a49ac83670732181c036c37d283d016e4978060809724bc020802900460154189827b05c20b1ca878256808b003c2518616808324bc020802904ee0114011830a808b0204251867d291200847d38061008a0894056953306650116010804b008a46ba025c021044a128c0078023028e1e0c3c8823101d2530406288050305011633e8225014e0ccc28b95bd0306031428e4041925e008c01dc0c900c20b544cc830a805324bc0ab80a8803b08241068d00801b0074301800d007618142d385a90b5600a402085a9016901060e9845708aa01044609107089e00dc0128e3900963ca402287db0636433c8288093299101060e9910721b2016c020912480b71f84920804b804a3e8c8944029803a003430180288083172402d93e91fb500ee301801d001a43fc014c00f0ab6044200ec04b001a1694301919b003a04440079118803b16a42d385ab0096000c0e980410b4a16a4028800d0b4e16ac02580030b1e074c88c800f03de00ec00e8185250649b47dc8215017d00762d5804b0b5200ec2d28051001a18140e987d30fb6478c18d8f5b016643ac33a907523465324908801d0026019c05d87d6801b157404b8161012e01b42d585a90b4a169c30186050956027c0068519068a0cdc00382e9007e076c01483831c9a36e416c8dec813f12ac21b8523007e027c04080b1223e230c08481da813f01a4042400d8c06181403684ab01a2003404b8571013e0f0c14580a1036e0f2204fc6030c0a01b425585a90b4a45e40688097007e3a0c207853f013e1d2c908847302b255fa04fc6030b4a034403680970c0a12ac2d49179012a0d7c0bc853f0096179c3ab865f0d4254ac45440978c061da2036c6030ed216ac02580030b52169c0e9806d008344fc897905300824082036c5ab009616a401d836f000618142d3858f03a601b47ab803520e6025c16c902a812f061c3ec8d8511760c9c87482fd1182138c8cf406d8b56012c00181d325061f6c41e83870b56012c00182db00da034430181790a7e181401b85a90b4a163c05884bd0c6e02bc04f89f51cb2096409b904080db0dbc2d5804b000616a42d285a70c0618142b881d3227a45848cb804505b64a0c3ec8d8501a602c41e4806d012d034e0f78f5521ce22ec83740d18c0627aa065d1631f72108c05cc21d17fd026604c9102816702cc8b340b181620e0a057c6030399027e02283a4812f025c8b040418982010204ccf1f0362442204bd17b03623d52025c0970c06181404c8d01041a012a04cc5a50b5211d4301809700a205e204bc4750b5216943018097013e111c08b80950132073471a409f8c0a0624199809982c6025e30280970312082455740978c0a082404284750b521694028408fa2ce3d6c0359194811b3b9c0df8ee281070234041820303d63cc2046d12f1e5e01ac89d40839e5606a4898407d9e6e44d4101914080ef41b4101905a80c706c4831400f82c6003a027c04f035a07247a3404f9ea2080c8ae4035806a45f47ab81b122c5010e0f5806b1ead00ee0018b51008a3cea01ac03522b207247a14035840601da013c4ef010200ec4bf800f02c21d8c7d380270582141c25183d107a600d436a86d3279a169406d860f005e57d4271833127ed00d601d83d3004e128c01a8fa708ca138c27683190a4a351405680e88077003c0b0897f0ec63e9c01385030a0a139c392871d09da149425480b903ea074402f807c806b0fbc013c027012e0bcc01a81d3001e03c42698021013a126c8288f292232072405584e3204d) (q (ReplayFast.packedGroup 6 0xc01388c1063216b43c985df0092516400781b50a3e022c9a5845d284e1b3402788ad00860a6c11c807100a5001e46083c1156a292c256853109862a5c18c903f0e161e4ca2c84d90a3e2194204881e8007016c000802f00ae01041d4800b00ce009c02e85d5001e000c96c802b00f2579c39686e906620bac02780210655000e013800100b6003c2ea802f00ae01041d4800b007e019c46083c100ba00ccad686bd000e0ea400180210256183cb0491bd007a3eec023820d2cc2325a010d5ad0d7a1964032804f041a0084464805080070c642d681e526be35eca13804f000500ce55a8a4b095a130c54b83190b5a4d7ca138a8b009e0e5a017c05700b622fc1eb85df004e0094005805b117e4bdc1d483d70bbe01ec0138001001e230436a86cd00d60c6400e808305fa00cc64b8239042208347dd402780b6230402e800107723aac02b807500da004c1d488bf0282009c00ec1f902fe0c6401c400180b6017402b8041007e0ea400e8013110e3a0c3278035118201bc017822326d600040bf804900da2b645ce8bcb063200e43d7406f8c9e3aac017403580ae00744438e830c9e004c02e800b00de00d402782ed1d56012a037d32b0cb2562c08585c125e100d601a822300dd007602d805d00ae002c04a801d012e42e475583bf0d9a0bb497b8099809e01be037809903aa06fc7ab40999e9a06a48be409782164bdc50a86cc803b016c02e800b05ca007202cc659009e00d2029c0cd038a4044864907b1f8a46847b5917700b2090a024c1e500f2544a018c05325b1000e040805103e21af414d8003000e032c04b80f71d9d00ae96c867d0061005e01580491b86508c04f8017002604d2049c011011d018e03180931de1018e04c90650352418a00cc01920b2018c779401980320724101905681273bd40df8ef2811b02340499025039240a2050c02908d1024e04680930352408a011c02323263d840e49184813f10b475f4085867e553a03bc00b012101ae042807700d606a482c401980323bba00ac681002902660e481d520d9024604f8091013207247b1409fa32a46040ea8f5a813b1884011861b013306fc04840098012026204bc4210171002600481ad04063c72004cf1b03924402003c0070036002c00440078036002c7b380070406002c8cd402f805600bc9c44007800e025c04f809d005e0014207802900561ddc8248048813f3a5473085a904b5027604d800b22e5025e04b800b1ecd025e04b81a9000e026c00d8e85013a1374039409d800e026c00d8e850092131c039404980be01cc024936b0aea15c441d84ba8137017402d83b8812f06a400d9160811b0234772402380463d3c0d4917e810f021c04d82030392456a049c1d5037e3b92048d18703523d42045c05b0e4d02262e8800c810b3bcc77781eb1de9010e7af80431e85019664b8cbd19e2266463a4001853607ec00081fc8007000c0328f9081033e8488a80f91e4901467ba900701f23b72002c051000901fe05e800480fb0354002407b83360012039c073000901e6398800480eb1dd4002406d825e0012034c2fb0009018620f800480bf391c002405d89ea001202dc4ef0009015e0b1800480ab13e400240538eb20012022c537000901060b28004807f056c002403b89420012017c497000900b62aa80048057148400240298a9e0012012c02500523d640f58f60805301ac1019192804f00142078521002e0ec40148d551aae009a014c005081e14840148e9d1d3e009a014c005081e125c29081a91d163a34013c13500e500968b58f4503524592011c1bf03aa3d62010c20d0e71007645f804a8037156c0024011803a0044557400fa48e0012005c55d000b00140428161001605e4007824900c10036308800d0c11002e002822100160182007c00502e9002e00280850042002c0a9800f06de00b2007c005010a0174020400b80160dbc0028743001e021400d805480170dbc3a1800b001f0014042800f00421d8c0118025004e02740028085001e126c0e884f100520e047d380ad2982022c88c8f2903924432014c005010a003c87f4027800a1d8c042800f004d00960028763010a003c0128027846243fa012c005010a00843b180230a7200940138005010a128c007868101ba511a013c4f1000a02142518021001e009c03c86d51452196c02f85b102160f4c25b402789da205c0259225000a021402583d3006e003c03e81f3070217e40c78fa7005e149420b9048804b001404284a3001e040c0e884ed00763e9c05680e901b603bc017962f03c5008e0028763010a003c03d40099ece466c0e4918a800b00240ac80290012008c0138053000a09dc022802b021e0092015c0f103321c24806819725fa0392014c009004624bc0a98029001200ac1ac80271336060c3738224805300a413b402b8052008c004892f004e014c0028277019208940a9830b292614cc15c87bb0f061f8c19791d3030607fc10c94de805305640044027807e002200cc1ad1de100260298061003203c404880230012492c1bc88290f7a37d402d83330536015a00cc1a700c2492c00c80f100560dac011802901e202442c6922f0e16060c0138143061500ae01480910ec605a4015405ba926089200cc0f1012200648e28224803303c401180090186006440680250fda0aaa013c02301e2) (ReplayFast.packedGroup 4 0xea400d800b00aa0272004c01b00160154000808900060022006c06900f9001e956801f28b1000e2ea800c8003015401d80570006002c0258007007e292c02d80151572017400180010042006435e805e80333aac55a8063011a04cc0938a9715164e9c176877d016d0056005803f00ba000c00c804b023e0fc400a80608033000c36a800980d201f402540078006017400080f1007e002c00395ad0012047c1f8801500d1001e01480f1000e000c02e80190d620d9c236807d108201642d683190582548200cc02d01e2000c02e80010216008420784490d560282003c00b00b603c4001805d0002001c01680191d56008404882230b52009c0d1824f05da0b9c38083370dc601ca013c0f100ba000432c804f206e0202010c07d07223e3404c40198e56006408581230012021c17e86bd1936111c0158c96800f016c078800300ba001c01880f12a2601b41db4007808a042c00486b100f61d542e9872d06760cc437082eb00b1000e02e800100b6009c017801f00ce015c020803f001600a401683a90006001c010803325b201fcaf381770e5a0cec19886e105d6013c0328051008608344644033810601ac395802505fa326c0159357192d00ae10680fd0bb1008601780670002016c02e801f00ae00fc0058029005a0ea40038d272b5a))) (q (ReplayFast.packedGroup 3 0x40fc039809b01250036000805b00aa00dc005802d0006002400d805d000e177c1eb80131182015c0149423001a40fc039851f21e211742e1808a801b544c2c186530caa003c0398245047e03fa004c05500360004001804d00ed000e00d8055000200dc02e805b001200440448003001a021a008c01b0052009401183b9002e3a7474581a91aa9002602d8057075200a40058055006e01740048015002200741dc40118002016c02e8055006e002c014805700360ea40048015011e230418c8011003a01ac00f8018803b23047558017010a007200fc8c105fa0c140418df9002d006654b8209194d0056004805b00ae) (q (ReplayFast.packedGroup 1 0x402e805b0016015c00d8003009a00242ef83d700260034003951326d6001404940078002016c02a80370016000c004801b00ba001c460804d00ae) (ReplayFast.packedGroup 0 0xaa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40577 : (runProg 6 (evenMask 217) (s40577,get4 s40577 0) p40577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h60 h62 h64 h76 h80 h103 h108 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s40577 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3538,(R Z7122 u92 92),(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),(R (R Z4610 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1856,Z5480,Z1856,Z1856⟩,⟨Z2666,Z6420,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z200 1),Z3769,Z7493,(R u1 Z200 1)⟩,⟨Z1200,(R (R Z4823 u60 60) u124 124),Z1200,Z1200⟩,⟨Z2046,Z5646,Z2046,Z2046⟩,⟨(R u103 Z2823 103),Z6608,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4026,(R Z7643 u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1375,Z5243,Z1375,Z1375⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R Z5811 u60 60) u124 124),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z6798 u68 68),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z896,Z4352,(R Z7775 u64 64),Z896⟩,⟨(R u80 Z1646 80),Z5345,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2514 113),(R Z6098 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3335,(R (R Z6920 u24 24) u75 75),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3595,(R (R Z7240 u74 74) u92 92),(R u65 Z26 65)⟩,⟨(R (R Z1117 u24 24) u30 30),Z4696,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z1940,(R (R Z5529 u60 60) u124 124),Z1940,Z1940⟩,⟨(R u113 Z2714 113),(R Z6462 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3821,(R Z7516 u92 92),(R u14 Z262 14)⟩,⟨Z1243,Z4858,Z1243,Z1243⟩,⟨(R u103 Z2064 103),Z5698,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6672 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z466 14),Z4198,(R Z7680 u24 24),(R u14 Z466 14)⟩,⟨Z1415,Z5273,Z1415,Z1415⟩,⟨(R u109 Z2357 109),Z5865,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3043,(R (R Z6823 u24 24) u68 68),Z3043,Z3043⟩⟩,⟨⟨Z936,(R (R Z4411 u60 60) u124 124),(R Z7816 u64 64),Z936⟩,⟨Z1735,Z5375,Z1735,Z1735⟩,⟨(R u49 Z2531 49),(R (R Z6172 u74 74) u75 75),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3393,(R Z6979 u24 24),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R (R Z7320 u24 24) u75 75),(R u1 Z43 1)⟩,⟨Z1138,Z4771,Z1138,Z1138⟩,⟨Z1970,Z5571,Z1970,Z1970⟩,⟨(R u62 Z2754 62),(R Z6504 u92 92),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z298 u78 78),Z3866,(R Z7556 u64 64),(R Z298 u78 78)⟩,⟨(R u93 Z1281 93),(R (R Z4898 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,Z5734,Z2156,Z2156⟩,⟨Z2881,(R Z6718 u68 68),Z2881,Z2881⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4258,(R (R Z7711 u64 64) u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5992 u68 68),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R Z6844 u68 68),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨Z972,Z4494,Z972,Z972⟩,⟨Z1765,Z5407,Z1765,Z1765⟩,⟨(R u49 Z2578 49),(R Z6244 u75 75),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3455,(R Z7030 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3715,(R (R Z7361 u64 64) u75 75),(R u1 Z103 1)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4799,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R u103 Z2019 103),Z5601,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2789,Z6552,Z2789,Z2789⟩⟩,⟨⟨(R u103 Z335 103),Z3911,(R (R Z7587 u64 64) u92 92),(R u103 Z335 103)⟩,⟨(R Z1329 u30 30),Z5215,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2220 108),Z5769,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u113 Z2921 113),(R (R Z6754 u68 68) u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4298,Z7743,(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1590 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),(R Z6036 u74 74),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z6872 u68 68),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z1003,(R (R Z4541 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1824,(R (R Z5451 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u113 Z2616 113),(R Z6356 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3500,(R Z7084 u92 92),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3559,(R Z7151 u64 64),(R u1 Z9 1)⟩,⟨(R u93 Z1070 93),Z4620,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,(R (R Z5496 u60 60) u124 124),Z1871,Z1871⟩,⟨(R Z2675 u124 124),Z6432,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3793,(R (R Z7501 u24 24) u92 92),(R u65 Z226 65)⟩,⟨Z1231,Z4834,Z1231,Z1231⟩,⟨Z2050,Z5654,Z2050,Z2050⟩,⟨(R u103 Z2830 103),Z6620,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z388 80),Z4034,(R Z7652 u24 24),(R u80 Z388 80)⟩,⟨(R Z1382 u31 31),(R (R Z5255 u60 60) u124 124),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u109 Z2316 109),(R (R Z5840 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z6805 u64 64) u68 68),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z920,(R (R Z4360 u60 60) u124 124),Z7789,Z920⟩,⟨(R Z1654 u92 92),Z5353,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2518 113),Z6118,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3351,Z6949,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R Z7266 u74 74),(R u65 Z30 65)⟩,⟨Z1122,(R (R Z4700 u60 60) u124 124),Z1122,Z1122⟩,⟨Z1951,Z5541,Z1951,Z1951⟩,⟨Z2734,(R Z6474 u24 24),Z2734,Z2734⟩⟩,⟨⟨Z270,Z3827,Z7525,Z270⟩,⟨Z1247,(R (R Z4865 u60 60) u124 124),Z1247,Z1247⟩,⟨Z2072,Z5708,Z2072,Z2072⟩,⟨Z2869,Z6682,Z2869,Z2869⟩⟩,⟨⟨(R Z483 u12 12),Z4218,(R (R Z7686 u24 24) u64 64),(R Z483 u12 12)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5279,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2383 45),(R Z5956 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3047 u124 124),(R (R (R Z6828 u24 24) u64 64) u68 68),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z953,Z4425,(R Z7842 u64 64),Z953⟩,⟨Z1750,Z5381,Z1750,Z1750⟩,⟨(R u113 Z2551 113),(R (R Z6192 u74 74) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3413,(R Z6984 u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R (R Z7333 u24 24) u75 75),(R u65 Z68 65)⟩,⟨Z1143,Z4780,Z1143,Z1143⟩,⟨Z1974,Z5576,Z1974,Z1974⟩,⟨Z2770,(R Z6516 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z303,Z3875,(R Z7565 u64 64),Z303⟩,⟨(R u93 Z1293 93),Z5194,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2165 108),Z5739,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2885,(R Z6723 u68 68),Z2885,Z2885⟩⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z4274,(R Z7724 u92 92),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R u93 Z1496 93),Z5306,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R Z6006 u68 68),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z6848 u68 68),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z983,(R (R Z4503 u60 60) u124 124),Z983,Z983⟩,⟨(R Z1791 u39 39),(R (R Z5412 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2588 49),(R Z6256 u75 75),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3462,(R Z7055 u75 75),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R Z7366 u75 75),(R u65 Z130 65)⟩,⟨Z1180,Z4804,Z1180,Z1180⟩,⟨(R u103 Z2024 103),(R (R Z5605 u60 60) u124 124),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2802,(R Z6566 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R u103 Z344 103),Z3990,Z7609,(R u103 Z344 103)⟩,⟨(R Z1355 u92 92),(R (R Z5219 u60 60) u124 124),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 Z2269 108),(R (R Z5780 u60 60) u124 124),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u113 Z2934 113),(R (R Z6760 u68 68) u74 74),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z830,Z4314,Z7754,Z830⟩,⟨(R u93 Z1594 93),Z5329,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2498 49),(R Z6056 u24 24),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z6880 u64 64) u68 68),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R Z1010 u24 24),Z4556,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1831,Z5458,Z1831,Z1831⟩,⟨Z2640,Z6380,Z2640,Z2640⟩,⟨Z3506,(R Z7095 u24 24),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R Z7171 u64 64),(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),Z4670,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),(R (R Z5503 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2679 u124 124),(R Z6446 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3800,(R Z7506 u24 24),(R u65 Z239 65)⟩,⟨Z1235,Z4840,Z1235,Z1235⟩,⟨(R Z2055 u39 39),(R (R Z5669 u60 60) u124 124),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2835,(R Z6628 u64 64),Z2835,Z2835⟩⟩,⟨⟨Z395,(R (R Z4039 u60 60) u124 124),(R Z7662 u24 24),Z395⟩,⟨Z1404,Z5263,Z1404,Z1404⟩,⟨(R u109 Z2320 109),Z5846,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3015,(R Z6810 u68 68),Z3015,Z3015⟩⟩,⟨⟨Z924,Z4378,Z7805,Z924⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5359,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),Z6132,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3357,Z6956,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3619,(R (R Z7291 u64 64) u74 74),Z35⟩,⟨Z1128,(R (R Z4711 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1962,Z5552,Z1962,Z1962⟩,⟨(R u62 Z2743 62),(R Z6482 u24 24),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z285,Z3842,Z7531,Z285⟩,⟨Z1251,Z4875,Z1251,Z1251⟩,⟨(R u109 Z2115 109),(R (R Z5714 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2873,Z6692,Z2873,Z2873⟩⟩,⟨⟨Z530,Z4236,(R Z7691 u92 92),Z530⟩,⟨(R u93 Z1484 93),Z5284,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),(R (R Z5968 u68 68) u75 75),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3051,(R (R Z6833 u68 68) u92 92),Z3051,Z3051⟩⟩,⟨⟨Z959,Z4452,(R Z7848 u64 64),Z959⟩,⟨Z1756,Z5386,Z1756,Z1756⟩,⟨(R u113 Z2555 113),(R Z6212 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3424,Z6993,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3665,(R (R (R Z7342 u24 24) u64 64) u75 75),(R u1 Z89 1)⟩,⟨Z1147,Z4785,Z1147,Z1147⟩,⟨(R u103 Z2007 103),(R (R Z5581 u60 60) u124 124),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2779,(R Z6528 u92 92),Z2779,Z2779⟩⟩,⟨⟨Z314,Z3879,(R Z7570 u24 24),Z314⟩,⟨Z1309,Z5199,Z1309,Z1309⟩,⟨(R Z2187 u74 74),Z5746,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2889,(R (R Z6730 u64 64) u68 68),Z2889,Z2889⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4280,(R (R Z7731 u64 64) u92 92),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1527 93),Z5313,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2470 80),(R Z6016 u68 68),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3259,(R (R Z6855 u64 64) u68 68),Z3259,Z3259⟩⟩,⟨⟨Z988,Z4518,Z988,Z988⟩,⟨(R u103 Z1808 103),Z5426,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2602 113),(R Z6276 u75 75),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3467,(R Z7059 u75 75),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z160,Z3758,(R Z7373 u75 75),Z160⟩,⟨Z1186,Z4812,Z1186,Z1186⟩,⟨(R u103 Z2028 103),Z5616,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2813 u39 39),Z6580,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z353,Z3998,Z7625,Z353⟩,⟨(R (R Z1359 u74 74) u92 92),Z5230,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z5799 u60 60) u124 124),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u62 Z2952 62),(R (R Z6770 u68 68) u75 75),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4326,Z7761,(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),Z5334,(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31)⟩,⟨(R u113 Z2506 113),Z6068,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3320,(R Z6889 u24 24),Z3320,Z3320⟩⟩,⟨⟨Z1028,(R (R Z4580 u60 60) u124 124),Z1028,Z1028⟩,⟨(R Z1844 u44 44),Z5463,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2650 u60 60),(R Z6398 u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3521,(R Z7106 u64 64),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3586,(R (R Z7226 u64 64) u74 74),(R u65 Z22 65)⟩,⟨Z1102,(R (R Z4683 u60 60) u124 124),Z1102,Z1102⟩,⟨Z1924,(R (R Z5518 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u49 Z2693 49),(R Z6454 u24 24),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3813,(R Z7510 u24 24),(R u14 Z255 14)⟩,⟨Z1239,Z4848,Z1239,Z1239⟩,⟨(R u103 Z2059 103),Z5688,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2846,Z6660,Z2846,Z2846⟩⟩,⟨⟨(R u1 Z408 1),Z4190,(R (R Z7666 u24 24) u64 64),(R u1 Z408 1)⟩,⟨(R (R Z1410 u75 75) u92 92),Z5268,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2324 109),Z5856,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3037,(R (R (R Z6818 u24 24) u68 68) u92 92),Z3037,Z3037⟩⟩,⟨⟨Z931,Z4403,Z7810,Z931⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5366,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),Z6150,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3375,(R Z6970 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R Z7311 u75 75),(R u1 Z39 1)⟩,⟨Z1134,(R (R Z4727 u60 60) u124 124),Z1134,Z1134⟩,⟨Z1966,(R (R Z5556 u60 60) u124 124),Z1966,Z1966⟩,⟨(R u62 Z2749 62),(R (R Z6490 u24 24) u64 64),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z294 u78 78),Z3854,Z7543,(R Z294 u78 78)⟩,⟨(R u29 Z1255 29),(R (R Z4891 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),Z5720,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2877,(R Z6708 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4244 u60 60) u124 124),(R (R Z7704 u64 64) u92 92),(R Z535 u12 12)⟩,⟨(R u93 Z1488 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5982 u24 24) u68 68),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z6839 u68 68),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z968,Z4466,Z968,Z968⟩,⟨Z1760,Z5399,Z1760,Z1760⟩,⟨Z2574,(R Z6222 u74 74),Z2574,Z2574⟩,⟨Z3430,Z7013,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3689,(R Z7354 u75 75),(R u1 Z99 1)⟩,⟨Z1164,Z4794,Z1164,Z1164⟩,⟨(R u103 Z2012 103),Z5593,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2784 u126 126),Z6538,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z329,Z3884,(R (R Z7577 u24 24) u64 64),Z329⟩,⟨Z1321,(R (R Z5205 u60 60) u124 124),Z1321,Z1321⟩,⟨(R Z2210 u44 44),Z5756,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2893,(R (R Z6737 u68 68) u92 92),Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4293,Z7738,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1580 93),Z5317,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2478 108),(R (R Z6026 u64 64) u68 68),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3298,(R Z6861 u68 68),Z3298,Z3298⟩⟩,⟨⟨Z993,Z4530,Z993,Z993⟩,⟨Z1818,Z5438,Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R (R Z6292 u64 64) u75 75),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3493,(R Z7064 u75 75),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3763,(R Z7390 u75 75),(R Z165 u12 12)⟩,⟨Z1196,Z4817,Z1196,Z1196⟩,⟨Z2042,(R (R Z5640 u60 60) u124 124),Z2042,Z2042⟩,⟨(R u103 Z2819 103),Z6592,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z366,Z4008,(R (R Z7637 u24 24) u92 92),Z366⟩,⟨Z1368,Z5237,Z1368,Z1368⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5806,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u62 Z2965 62),(R Z6793 u68 68),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4346,Z7770,(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z5339,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2510 113),Z6080,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3325,(R Z6907 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4602,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u108 Z1849 108),Z5474,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2654 u60 60),(R Z6406 u92 92),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3528,(R Z7115 u24 24),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3540,(R (R Z7127 u64 64) u92 92),(R u1 Z4 1)⟩,⟨(R u29 Z1056 29),(R (R Z4611 u60 60) u124 124),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u108 Z1858 108),Z5489,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2667,Z6426,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z201 1),Z3771,Z7495,(R u1 Z201 1)⟩,⟨Z1228,Z4825,Z1228,Z1228⟩,⟨Z2047,(R (R Z5647 u60 60) u124 124),Z2047,Z2047⟩,⟨(R u103 Z2827 103),Z6610,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u80 Z381 80),Z4028,(R Z7644 u24 24),(R u80 Z381 80)⟩,⟨Z1376,(R (R Z5244 u60 60) u124 124),Z1376,Z1376⟩,⟨(R u109 Z2313 109),Z5813,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6800 u68 68),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z904,Z4354,Z7784,Z904⟩,⟨Z1647,Z5347,Z1647,Z1647⟩,⟨(R u113 Z2515 113),(R Z6100 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3337,(R Z6922 u75 75),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,(R Z7257 u74 74),(R u65 Z27 65)⟩,⟨(R (R Z1119 u24 24) u30 30),(R (R Z4697 u60 60) u124 124),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z1943,Z5535,Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R Z6464 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z263,Z3823,(R Z7517 u92 92),Z263⟩,⟨Z1244,Z4859,Z1244,Z1244⟩,⟨(R u103 Z2066 103),(R (R Z5699 u60 60) u124 124),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6674,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z476 14),Z4204,(R (R Z7681 u24 24) u64 64),(R u14 Z476 14)⟩,⟨Z1418,(R (R Z5274 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u109 Z2360 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3044,(R (R Z6825 u24 24) u68 68),Z3044,Z3044⟩⟩,⟨⟨Z941,(R (R Z4412 u60 60) u124 124),(R Z7817 u64 64),Z941⟩,⟨Z1736,Z5377,Z1736,Z1736⟩,⟨(R u49 Z2532 49),(R Z6180 u74 74),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3395,(R Z6980 u24 24),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R Z7323 u75 75),(R u1 Z44 1)⟩,⟨Z1139,Z4774,Z1139,Z1139⟩,⟨Z1971,Z5572,Z1971,Z1971⟩,⟨Z2757,(R Z6510 u92 92),Z2757,Z2757⟩⟩,⟨⟨(R Z299 u78 78),Z3868,Z7559,(R Z299 u78 78)⟩,⟨(R u93 Z1286 93),Z4900,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5735 u60 60) u124 124),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2882,(R (R Z6719 u24 24) u68 68),Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4262,(R Z7718 u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),Z5302,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2424 109),(R Z5996 u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3211,(R Z6845 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z979,Z4498,Z979,Z979⟩,⟨(R Z1787 u39 39),Z5408,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2579 49),(R (R Z6246 u24 24) u75 75),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3456,(R Z7033 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R Z7362 u75 75),(R u1 Z104 1)⟩,⟨(R (R Z1173 u24 24) u31 31),Z4801,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R u103 Z2021 103),Z5602,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2791,Z6556,Z2791,Z2791⟩⟩,⟨⟨(R u103 Z336 103),Z3939,(R Z7596 u64 64),(R u103 Z336 103)⟩,⟨(R Z1330 u30 30),Z5216,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2223 108),(R (R Z5771 u60 60) u124 124),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u113 Z2927 113),(R (R Z6755 u68 68) u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4302 u60 60) u124 124),Z7745,(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1591 93),Z5326,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2492 49),Z6046,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z6873 u64 64) u68 68),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z1004,(R (R Z4542 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1825,Z5454,Z1825,Z1825⟩,⟨(R u113 Z2617 113),(R Z6358 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3501,Z7087,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3564,(R Z7162 u64 64),(R u1 Z10 1)⟩,⟨(R u93 Z1076 93),(R (R Z4662 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1879 45),Z5499,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2676 u124 124),Z6436,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3794,(R Z7502 u24 24),(R u65 Z227 65)⟩,⟨Z1232,(R (R Z4835 u60 60) u124 124),Z1232,Z1232⟩,⟨(R Z2051 u39 39),Z5656,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2831,Z6622,Z2831,Z2831⟩⟩,⟨⟨Z389,Z4036,(R Z7654 u24 24),Z389⟩,⟨(R Z1383 u31 31),Z5259,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2317 109),Z5842,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2999,(R (R Z6806 u24 24) u68 68),Z2999,Z2999⟩⟩,⟨⟨Z921,Z4366,(R Z7790 u64 64),Z921⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5354,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6120,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3352,Z6951,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R Z7269 u74 74),(R u65 Z31 65)⟩,⟨Z1124,Z4705,Z1124,Z1124⟩,⟨Z1954,Z5542,Z1954,Z1954⟩,⟨(R u62 Z2736 62),(R Z6476 u24 24),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z276,Z3829,Z7526,Z276⟩,⟨Z1248,Z4871,Z1248,Z1248⟩,⟨Z2082,Z5710,Z2082,Z2082⟩,⟨Z2870,Z6684,Z2870,Z2870⟩⟩,⟨⟨Z524,Z4220,(R (R Z7687 u24 24) u64 64),Z524⟩,⟨(R (R Z1438 u12 12) u60 60),Z5280,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u45 Z2385 45),(R Z5958 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3048 u124 124),(R (R Z6829 u68 68) u92 92),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z954,Z4428,Z7844,Z954⟩,⟨Z1751,Z5383,Z1751,Z1751⟩,⟨(R u113 Z2552 113),(R Z6196 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3417,(R Z6986 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R (R Z7334 u24 24) u75 75),(R u65 Z71 65)⟩,⟨Z1144,(R (R Z4781 u60 60) u124 124),Z1144,Z1144⟩,⟨Z1975,Z5577,Z1975,Z1975⟩,⟨Z2772,(R Z6520 u92 92),Z2772,Z2772⟩⟩,⟨⟨Z305,Z3876,(R Z7566 u64 64),Z305⟩,⟨(R u93 Z1299 93),Z5195,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2173 108),(R (R Z5740 u60 60) u124 124),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2886,(R Z6725 u68 68),Z2886,Z2886⟩⟩,⟨⟨Z724,Z4276,(R Z7725 u92 92),Z724⟩,⟨(R u93 Z1497 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6008 u68 68),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3242,(R Z6850 u68 68),Z3242,Z3242⟩⟩,⟨⟨Z984,(R (R Z4504 u60 60) u124 124),Z984,Z984⟩,⟨(R u103 Z1796 103),(R (R Z5416 u60 60) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2589 49),(R Z6260 u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3463,(R (R Z7056 u24 24) u75 75),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3735,(R (R Z7369 u64 64) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1181,Z4808,Z1181,Z1181⟩,⟨(R u103 Z2025 103),Z5607,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2805,(R Z6568 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u103 Z345 103),Z3992,(R Z7611 u64 64),(R u103 Z345 103)⟩,⟨(R (R Z1356 u74 74) u92 92),Z5221,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 Z2270 108),(R (R Z5783 u60 60) u124 124),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u113 Z2939 113),(R (R Z6766 u68 68) u75 75),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4316,Z7757,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1595 93),Z5330,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2500 49),(R Z6058 u92 92),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3317,(R (R Z6882 u64 64) u68 68),Z3317,Z3317⟩⟩,⟨⟨Z1016,Z4568,Z1016,Z1016⟩,⟨Z1834,Z5459,Z1834,Z1834⟩,⟨Z2644,Z6382,Z2644,Z2644⟩,⟨Z3512,(R Z7096 u92 92),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R (R Z7180 u74 74) u75 75),(R u65 Z19 65)⟩,⟨Z1091,Z4674,Z1091,Z1091⟩,⟨(R u109 Z1906 109),Z5505,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2680 u124 124),(R Z6448 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z244,Z3801,(R Z7507 u24 24),Z244⟩,⟨Z1236,Z4843,Z1236,Z1236⟩,⟨Z2056,Z5674,Z2056,Z2056⟩,⟨Z2840,Z6654,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z399 80),(R (R Z4040 u60 60) u124 124),(R Z7663 u24 24),(R u80 Z399 80)⟩,⟨(R (R Z1407 u75 75) u92 92),Z5264,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2321 109),(R (R Z5851 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3016,(R Z6812 u68 68),Z3016,Z3016⟩⟩,⟨⟨Z926,Z4380,Z7806,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5360 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6138,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R Z6958 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R (R Z7292 u64 64) u74 74),(R u1 Z36 1)⟩,⟨Z1131,(R (R Z4712 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1963,Z5553,Z1963,Z1963⟩,⟨(R u62 Z2745 62),(R Z6484 u24 24),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z286,Z3845,Z7540,Z286⟩,⟨Z1252,Z4885,Z1252,Z1252⟩,⟨(R u109 Z2116 109),Z5716,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2874,Z6696,Z2874,Z2874⟩⟩,⟨⟨Z531,Z4238,(R Z7694 u92 92),Z531⟩,⟨(R u93 Z1485 93),Z5292,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),(R Z5974 u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6834 u68 68) u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z960,Z4456,(R Z7851 u64 64),Z960⟩,⟨Z1757,(R (R Z5387 u60 60) u124 124),Z1757,Z1757⟩,⟨(R u113 Z2556 113),(R Z6214 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3425,Z6995,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3670,(R (R Z7345 u75 75) u92 92),(R u1 Z90 1)⟩,⟨Z1148,Z4788,Z1148,Z1148⟩,⟨(R u103 Z2008 103),Z5583,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2781 u126 126),(R (R Z6530 u64 64) u92 92),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z317,Z3880,(R Z7572 u24 24),Z317⟩,⟨Z1310,Z5201,Z1310,Z1310⟩,⟨Z2189,(R (R Z5747 u60 60) u124 124),Z2189,Z2189⟩,⟨Z2890,(R Z6734 u68 68),Z2890,Z2890⟩⟩,⟨⟨(R u80 Z758 80),Z4286,(R (R Z7732 u64 64) u92 92),(R u80 Z758 80)⟩,⟨(R u93 Z1528 93),Z5314,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u108 Z2472 108),(R Z6020 u68 68),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3260,(R Z6857 u68 68),Z3260,Z3260⟩⟩,⟨⟨Z989,Z4520,Z989,Z989⟩,⟨(R u103 Z1809 103),(R (R Z5428 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2603 113),(R Z6280 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3488,(R Z7060 u75 75),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3759,(R Z7374 u75 75),(R Z162 u12 12)⟩,⟨Z1190,Z4813,Z1190,Z1190⟩,⟨(R u103 Z2029 103),Z5620,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2815,Z6582,Z2815,Z2815⟩⟩,⟨⟨Z354,Z4000,(R Z7626 u64 64),Z354⟩,⟨Z1360,(R (R Z5232 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u108 Z2279 108),Z5802,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u62 Z2953 62),(R (R Z6771 u68 68) u75 75),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4328,(R Z7762 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64),Z5335,(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2507 113),Z6070,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3321,(R Z6890 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),Z4588,(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨Z1845,Z5464,Z1845,Z1845⟩,⟨Z2651,(R Z6400 u64 64),Z2651,Z2651⟩,⟨Z3524,(R (R Z7107 u24 24) u92 92),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R (R (R Z7227 u24 24) u74 74) u92 92),(R u65 Z23 65)⟩,⟨Z1105,Z4690,Z1105,Z1105⟩,⟨Z1934,Z5520,Z1934,Z1934⟩,⟨(R u49 Z2694 49),(R Z6456 u24 24),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u14 Z256 14),Z3817,(R (R Z7511 u24 24) u64 64),(R u14 Z256 14)⟩,⟨Z1240,Z4850,Z1240,Z1240⟩,⟨(R u103 Z2060 103),(R (R Z5690 u60 60) u124 124),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2852,Z6664,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z414 1),Z4192,(R Z7674 u24 24),(R u1 Z414 1)⟩,⟨(R (R Z1411 u75 75) u92 92),Z5270,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2325 109),(R (R Z5857 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3038,(R (R Z6819 u24 24) u68 68),Z3038,Z3038⟩⟩,⟨⟨Z932,Z4404,(R Z7811 u64 64),Z932⟩,⟨Z1712,Z5368,Z1712,Z1712⟩,⟨(R u49 Z2528 49),Z6152,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3382,(R (R Z6971 u24 24) u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R Z7312 u75 75),(R u1 Z40 1)⟩,⟨Z1135,(R (R Z4728 u60 60) u124 124),Z1135,Z1135⟩,⟨Z1967,Z5558,Z1967,Z1967⟩,⟨Z2750,(R (R Z6492 u24 24) u64 64),Z2750,Z2750⟩⟩,⟨⟨(R Z295 u78 78),Z3855,Z7544,(R Z295 u78 78)⟩,⟨(R u29 Z1266 29),Z4893,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2133,Z5721,Z2133,Z2133⟩,⟨Z2878,(R Z6712 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z536 u12 12),Z4250,(R Z7706 u92 92),(R Z536 u12 12)⟩,⟨(R u93 Z1489 93),Z5297,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2420 109),(R (R Z5984 u24 24) u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R Z6840 u68 68),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z969,Z4470,Z969,Z969⟩,⟨Z1761,(R (R Z5400 u60 60) u124 124),Z1761,Z1761⟩,⟨Z2575,(R Z6224 u74 74),Z2575,Z2575⟩,⟨Z3451,(R Z7015 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3690,(R Z7356 u75 75),(R u1 Z100 1)⟩,⟨Z1167,Z4795,Z1167,Z1167⟩,⟨(R u103 Z2013 103),(R (R Z5595 u60 60) u124 124),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2785 u126 126),Z6540,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u103 Z330 103),Z3885,(R Z7580 u92 92),(R u103 Z330 103)⟩,⟨Z1322,Z5207,Z1322,Z1322⟩,⟨(R Z2211 u44 44),Z5757,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u49 Z2895 49),(R Z6742 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4294,Z7739,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1581 93),Z5318,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z6028 u64 64) u68 68),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3299,(R (R Z6862 u64 64) u68 68),Z3299,Z3299⟩⟩,⟨⟨Z997,Z4533,Z997,Z997⟩,⟨Z1819,(R (R Z5440 u60 60) u124 124),Z1819,Z1819⟩,⟨(R u113 Z2613 113),Z6350,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3495,(R (R Z7067 u64 64) u75 75),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3764,(R (R Z7396 u64 64) u75 75),(R Z166 u12 12)⟩,⟨Z1197,Z4819,Z1197,Z1197⟩,⟨Z2043,Z5642,Z2043,Z2043⟩,⟨Z2820,Z6596,Z2820,Z2820⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4013,(R (R Z7639 u24 24) u92 92),(R (R Z374 u16 16) u24 24)⟩,⟨Z1369,Z5238,Z1369,Z1369⟩,⟨(R (R u108 Z2289 108) u124 124),Z5807,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨(R Z2970 u60 60),(R (R Z6794 u24 24) u68 68),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z883,Z4349,Z7771,Z883⟩,⟨(R u80 Z1640 80),Z5341,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2511 113),Z6082,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3327,(R Z6911 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),Z4604,(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨Z1850,Z5476,Z1850,Z1850⟩,⟨Z2660,(R Z6408 u92 92),Z2660,Z2660⟩,⟨Z3531,(R Z7116 u24 24),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3542,(R Z7136 u64 64),(R u1 Z5 1)⟩,⟨(R u29 Z1057 29),(R (R Z4612 u60 60) u124 124),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u108 Z1861 108),(R (R Z5491 u60 60) u124 124),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2670,Z6428,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z207 1),Z3773,Z7496,(R u1 Z207 1)⟩,⟨Z1229,Z4827,Z1229,Z1229⟩,⟨Z2048,(R (R Z5651 u60 60) u124 124),Z2048,Z2048⟩,⟨Z2828,Z6612,Z2828,Z2828⟩⟩,⟨⟨Z382,Z4030,(R Z7646 u24 24),Z382⟩,⟨Z1380,Z5246,Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R (R Z5815 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z6801 u68 68),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z906,(R (R Z4357 u60 60) u124 124),Z7785,Z906⟩,⟨(R u80 Z1648 80),(R (R Z5349 u60 60) u124 124),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2516 113),(R Z6106 u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3339,(R Z6947 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R Z7259 u74 74),(R u65 Z28 65)⟩,⟨(R Z1120 u30 30),(R (R Z4698 u60 60) u124 124),(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨(R Z1945 u46 46),Z5537,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u113 Z2720 113),(R Z6470 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3824,(R (R Z7521 u64 64) u92 92),(R u14 Z264 14)⟩,⟨Z1245,Z4861,Z1245,Z1245⟩,⟨Z2068,Z5701,Z2068,Z2068⟩,⟨Z2867,Z6676,Z2867,Z2867⟩⟩,⟨⟨(R u14 Z477 14),Z4206,(R (R Z7684 u24 24) u64 64),(R u14 Z477 14)⟩,⟨Z1424,Z5276,Z1424,Z1424⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z5870 u60 60) u124 124),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3045,(R (R Z6826 u24 24) u68 68),Z3045,Z3045⟩⟩,⟨⟨Z942,Z4418,Z7835,Z942⟩,⟨Z1737,Z5378,Z1737,Z1737⟩,⟨(R u113 Z2549 113),(R Z6184 u74 74),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3399,(R (R Z6981 u24 24) u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R Z7324 u75 75),(R u1 Z45 1)⟩,⟨Z1140,Z4775,Z1140,Z1140⟩,⟨Z1972,Z5573,Z1972,Z1972⟩,⟨Z2763,(R Z6512 u92 92),Z2763,Z2763⟩⟩,⟨⟨Z300,Z3873,(R Z7560 u64 64),Z300⟩,⟨(R u93 Z1287 93),(R (R Z4902 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5737,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2883,(R (R Z6720 u68 68) u92 92),Z2883,Z2883⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z4266,(R Z7720 u92 92),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u93 Z1494 93),Z5303,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,(R Z5998 u68 68),Z2435,Z2435⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z6846 u68 68),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z980,(R (R Z4501 u60 60) u124 124),Z980,Z980⟩,⟨(R Z1788 u39 39),(R (R Z5409 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2586 49),(R (R Z6248 u24 24) u75 75),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3458,(R Z7035 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,(R Z7364 u75 75),(R u65 Z126 65)⟩,⟨(R Z1174 u31 31),Z4802,(R Z1174 u31 31),(R Z1174 u31 31)⟩,⟨(R u103 Z2022 103),Z5603,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2794,Z6560,Z2794,Z2794⟩⟩,⟨⟨(R u103 Z341 103),Z3982,(R Z7604 u64 64),(R u103 Z341 103)⟩,⟨Z1342,Z5217,Z1342,Z1342⟩,⟨Z2229,Z5773,Z2229,Z2229⟩,⟨(R u113 Z2928 113),(R (R Z6756 u68 68) u74 74),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4304 u60 60) u124 124),Z7746,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1592 93),Z5327,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2493 49),Z6052,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3314 u126 126),(R Z6876 u68 68),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z1005,(R (R Z4543 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1828,Z5455,Z1828,Z1828⟩,⟨Z2626,(R Z6360 u92 92),Z2626,Z2626⟩,⟨Z3503,Z7089,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,Z7165,(R u1 Z11 1)⟩,⟨(R u93 Z1077 93),(R (R Z4663 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1894 u39 39),(R (R Z5500 u60 60) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2677,Z6440,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z232 65),Z3797,(R Z7503 u24 24),(R u65 Z232 65)⟩,⟨Z1233,Z4837,Z1233,Z1233⟩,⟨(R Z2053 u39 39),Z5658,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2832 103),Z6624,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z393 80),(R (R Z4037 u60 60) u124 124),(R (R Z7659 u24 24) u64 64),(R u80 Z393 80)⟩,⟨(R Z1386 u31 31),Z5261,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u109 Z2318 109),Z5843,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3011,(R (R Z6807 u68 68) u92 92),Z3011,Z3011⟩⟩,⟨⟨Z922,Z4372,(R Z7795 u64 64),Z922⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5357,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6122 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3353,Z6953,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R (R Z7271 u64 64) u74 74),(R u65 Z32 65)⟩,⟨Z1125,Z4708,Z1125,Z1125⟩,⟨Z1956,Z5546,Z1956,Z1956⟩,⟨Z2737,(R Z6478 u24 24),Z2737,Z2737⟩⟩,⟨⟨Z277,Z3830,Z7527,Z277⟩,⟨Z1249,Z4872,Z1249,Z1249⟩,⟨(R u45 Z2084 45),Z5712,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2871,(R Z6686 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z525,Z4232,(R Z7688 u92 92),Z525⟩,⟨(R u29 Z1477 29),Z5281,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),(R Z5960 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3049 u124 124),(R (R Z6830 u68 68) u92 92),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z955,Z4436,(R Z7845 u64 64),Z955⟩,⟨Z1754,Z5384,Z1754,Z1754⟩,⟨(R u113 Z2553 113),(R Z6200 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3420,(R Z6987 u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3656,(R (R Z7335 u24 24) u75 75),(R (R Z87 u68 68) u74 74)⟩,⟨Z1145,Z4783,Z1145,Z1145⟩,⟨Z1976,(R (R Z5578 u60 60) u124 124),Z1976,Z1976⟩,⟨Z2773,(R Z6522 u92 92),Z2773,Z2773⟩⟩,⟨⟨Z306,Z3877,(R (R Z7567 u24 24) u92 92),Z306⟩,⟨Z1304,Z5197,Z1304,Z1304⟩,⟨(R u108 Z2174 108),Z5743,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2887,(R Z6726 u68 68),Z2887,Z2887⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z4277,(R (R Z7726 u64 64) u92 92),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1498 93),Z5309,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z6010 u68 68),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3244,(R Z6853 u68 68),Z3244,Z3244⟩⟩,⟨⟨Z985,Z4510,Z985,Z985⟩,⟨(R u103 Z1797 103),Z5420,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2590 49),(R Z6272 u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3464,(R (R Z7057 u75 75) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z147,Z3741,(R Z7371 u75 75),Z147⟩,⟨Z1182,Z4809,Z1182,Z1182⟩,⟨(R u103 Z2026 103),Z5612,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2808 u39 39),Z6572,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u103 Z346 103),Z3993,Z7618,(R u103 Z346 103)⟩,⟨(R (R Z1357 u74 74) u92 92),Z5226,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z5787 u60 60) u124 124),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2942,(R (R (R Z6767 u24 24) u68 68) u75 75),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4318,(R Z7758 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1604,Z5331,Z1604,Z1604⟩,⟨(R u49 Z2502 49),(R Z6060 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3318,(R (R Z6883 u64 64) u68 68),Z3318,Z3318⟩⟩,⟨⟨Z1019,(R (R Z4577 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1837,Z5460,Z1837,Z1837⟩,⟨Z2647,Z6390,Z2647,Z2647⟩,⟨Z3517,Z7099,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,(R (R Z7203 u24 24) u74 74),(R u65 Z20 65)⟩,⟨Z1095,Z4680,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5507 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2682 49),(R (R Z6450 u24 24) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z247,Z3810,(R Z7508 u24 24),Z247⟩,⟨Z1237,Z4845,Z1237,Z1237⟩,⟨(R u103 Z2057 103),Z5675,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2841,Z6656,Z2841,Z2841⟩⟩,⟨⟨(R Z402 u68 68),Z4045,(R Z7664 u24 24),(R Z402 u68 68)⟩,⟨(R Z1408 u92 92),(R (R Z5265 u60 60) u124 124),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2322 109),Z5853,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3018,(R Z6813 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z927,Z4386,(R Z7807 u64 64),Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5362,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),Z6146,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3372,(R Z6959 u24 24),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R (R Z7308 u24 24) u75 75),(R u1 Z37 1)⟩,⟨Z1132,Z4718,Z1132,Z1132⟩,⟨Z1964,Z5554,Z1964,Z1964⟩,⟨Z2747,(R Z6486 u24 24),Z2747,Z2747⟩⟩,⟨⟨Z289,Z3849,Z7541,Z289⟩,⟨Z1253,(R (R Z4886 u60 60) u124 124),Z1253,Z1253⟩,⟨(R u109 Z2121 109),Z5718,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2875,(R Z6700 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R Z533 u12 12),Z4240,(R (R Z7696 u64 64) u92 92),(R Z533 u12 12)⟩,⟨(R u93 Z1486 93),Z5293,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5978 u68 68),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6835 u68 68) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z962,(R (R Z4458 u60 60) u124 124),Z962,Z962⟩,⟨Z1758,Z5389,Z1758,Z1758⟩,⟨(R u113 Z2557 113),(R Z6216 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3427,Z6996,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R (R (R Z7352 u64 64) u75 75) u92 92),(R u1 Z91 1)⟩,⟨Z1160,Z4789,Z1160,Z1160⟩,⟨(R u103 Z2009 103),(R (R Z5585 u60 60) u124 124),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2782 u126 126),(R (R Z6532 u64 64) u92 92),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z322 u39 39),Z3881,(R Z7575 u24 24),(R Z322 u39 39)⟩,⟨Z1316,Z5203,Z1316,Z1316⟩,⟨Z2205,Z5749,Z2205,Z2205⟩,⟨Z2891,(R Z6735 u68 68),Z2891,Z2891⟩⟩,⟨⟨(R Z776 u75 75),Z4288,Z7733,(R Z776 u75 75)⟩,⟨(R u93 Z1531 93),Z5315,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z6022 u68 68),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3261,(R Z6858 u68 68),Z3261,Z3261⟩⟩,⟨⟨Z991,Z4525,Z991,Z991⟩,⟨(R u103 Z1810 103),Z5432,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2604 113),(R Z6284 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3489,(R Z7062 u75 75),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3761,(R (R Z7376 u64 64) u75 75),(R Z163 u12 12)⟩,⟨Z1193,Z4814,Z1193,Z1193⟩,⟨Z2030,(R (R Z5622 u60 60) u124 124),Z2030,Z2030⟩,⟨(R u103 Z2816 103),Z6584,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z357,Z4002,(R Z7629 u64 64),Z357⟩,⟨Z1362,Z5234,Z1362,Z1362⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5803,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u62 Z2963 62),(R (R Z6773 u68 68) u75 75),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4334,(R Z7765 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),Z5336,(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2508 113),Z6072,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3323,Z6898,Z3323,Z3323⟩⟩,⟨⟨(R Z1037 u92 92),Z4596,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u108 Z1846 108),Z5468,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2652 u60 60),(R Z6402 u24 24),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3525,(R Z7110 u24 24),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R (R Z7235 u24 24) u74 74),(R u65 Z24 65)⟩,⟨Z1114,Z4692,Z1114,Z1114⟩,⟨Z1936,Z5523,Z1936,Z1936⟩,⟨(R Z2705 u61 61),(R Z6458 u24 24),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u14 Z258 14),Z3818,(R Z7513 u92 92),(R u14 Z258 14)⟩,⟨Z1241,Z4855,Z1241,Z1241⟩,⟨(R u103 Z2062 103),Z5694,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6666,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4194,(R (R Z7677 u24 24) u64 64),(R (R Z455 u74 74) u75 75)⟩,⟨(R Z1412 u75 75),Z5271,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2326 109),(R (R Z5861 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3041,(R (R Z6820 u24 24) u68 68),Z3041,Z3041⟩⟩,⟨⟨Z933,Z4406,Z7812,Z933⟩,⟨Z1723,(R (R Z5370 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2529 49),(R Z6166 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3385,(R Z6974 u24 24),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R Z7314 u75 75),(R u1 Z41 1)⟩,⟨Z1136,Z4769,Z1136,Z1136⟩,⟨Z1968,Z5567,Z1968,Z1968⟩,⟨(R u62 Z2751 62),(R Z6496 u92 92),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z296,Z3857,(R Z7545 u64 64),Z296⟩,⟨(R u29 Z1267 29),Z4894,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2136,(R (R Z5722 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2879,(R (R Z6714 u68 68) u74 74),Z2879,Z2879⟩⟩,⟨⟨(R Z537 u12 12),Z4253,(R Z7707 u92 92),(R Z537 u12 12)⟩,⟨(R u93 Z1490 93),Z5298,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),(R (R Z5986 u68 68) u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R Z6842 u68 68),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z970,Z4476,Z970,Z970⟩,⟨Z1762,Z5403,Z1762,Z1762⟩,⟨(R u49 Z2576 49),(R Z6228 u74 74),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3452,Z7022,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3691,(R Z7357 u75 75),(R u1 Z101 1)⟩,⟨(R (R Z1169 u24 24) u31 31),(R (R Z4796 u60 60) u124 124),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R u103 Z2015 103),Z5598,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2786 u126 126),Z6548,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z332,Z3886,(R Z7582 u92 92),Z332⟩,⟨Z1323,Z5211,Z1323,Z1323⟩,⟨(R u108 Z2217 108),(R (R Z5758 u60 60) u124 124),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u49 Z2902 49),(R Z6745 u68 68),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 Z811 80),Z4295,(R Z7740 u64 64),(R u80 Z811 80)⟩,⟨(R u93 Z1582 93),Z5321,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z6030,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3300,(R Z6869 u68 68),Z3300,Z3300⟩⟩,⟨⟨Z998,Z4534,Z998,Z998⟩,⟨Z1821,Z5445,Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z6352,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3496,Z7082,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3765,(R Z7489 u24 24),(R Z167 u12 12)⟩,⟨Z1198,Z4820,Z1198,Z1198⟩,⟨Z2044,Z5643,Z2044,Z2044⟩,⟨(R u103 Z2821 103),(R Z6598 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4014,(R (R Z7640 u24 24) u92 92),(R (R Z377 u16 16) u24 24)⟩,⟨Z1370,Z5241,Z1370,Z1370⟩,⟨(R u45 Z2302 45),(R (R Z5808 u60 60) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2982,(R (R Z6795 u68 68) u92 92),Z2982,Z2982⟩⟩,⟨⟨Z894,Z4350,Z7773,Z894⟩,⟨Z1641,Z5342,Z1641,Z1641⟩,⟨(R u113 Z2512 113),Z6084,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3328,(R Z6912 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),Z4606,(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨(R u108 Z1852 108),Z5477,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2661,Z6412,Z2661,Z2661⟩,⟨Z3533,(R (R Z7117 u24 24) u64 64),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3553,Z7149,(R u1 Z8 1)⟩,⟨Z1065,Z4618,Z1065,Z1065⟩,⟨(R Z1867 u68 68),Z5494,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2673,Z6430,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z221 65),Z3774,(R Z7500 u64 64),(R u65 Z221 65)⟩,⟨Z1230,Z4828,Z1230,Z1230⟩,⟨Z2049,Z5653,Z2049,Z2049⟩,⟨(R u103 Z2829 103),Z6616,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z387 80),Z4032,(R (R Z7651 u24 24) u64 64),(R u80 Z387 80)⟩,⟨(R Z1381 u31 31),Z5253,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u109 Z2315 109),Z5838,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2996 u124 124),(R Z6802 u68 68),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z907,(R (R Z4358 u60 60) u124 124),(R Z7786 u64 64),Z907⟩,⟨(R u80 Z1652 80),Z5351,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2517 113),(R Z6108 u75 75),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3341,(R Z6948 u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R (R Z7264 u64 64) u74 74),(R u65 Z29 65)⟩,⟨(R (R Z1121 u24 24) u30 30),(R (R Z4699 u60 60) u124 124),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R Z1946 u46 46),(R (R Z5539 u60 60) u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2731,(R Z6472 u24 24),Z2731,Z2731⟩⟩,⟨⟨(R u14 Z267 14),Z3825,Z7523,(R u14 Z267 14)⟩,⟨Z1246,Z4864,Z1246,Z1246⟩,⟨Z2069,(R (R Z5702 u60 60) u124 124),Z2069,Z2069⟩,⟨Z2868,Z6680,Z2868,Z2868⟩⟩,⟨⟨(R u14 Z478 14),Z4210,(R Z7685 u24 24),(R u14 Z478 14)⟩,⟨(R Z1434 u12 12),Z5278,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2382,(R Z5954 u68 68),Z2382,Z2382⟩,⟨(R Z3046 u124 124),(R (R Z6827 u24 24) u68 68),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z944,Z4422,(R Z7836 u64 64),Z944⟩,⟨Z1749,(R (R Z5379 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u113 Z2550 113),(R (R Z6186 u24 24) u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3412,(R Z6982 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,(R (R Z7331 u64 64) u75 75),(R u65 Z67 65)⟩,⟨Z1142,Z4777,Z1142,Z1142⟩,⟨Z1973,(R (R Z5574 u60 60) u124 124),Z1973,Z1973⟩,⟨Z2764,(R Z6514 u92 92),Z2764,Z2764⟩⟩,⟨⟨Z302,Z3874,(R Z7563 u64 64),Z302⟩,⟨(R u93 Z1292 93),Z5193,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2164 108),Z5738,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2884,(R Z6721 u68 68),Z2884,Z2884⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z4270,(R (R Z7722 u64 64) u92 92),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u93 Z1495 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z6000 u68 68),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R Z6847 u64 64) u68 68),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z981,(R (R Z4502 u60 60) u124 124),Z981,Z981⟩,⟨Z1789,Z5411,Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R (R Z6252 u75 75) u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3460,(R Z7054 u75 75),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,(R Z7365 u75 75),(R u65 Z127 65)⟩,⟨Z1179,Z4803,Z1179,Z1179⟩,⟨(R u103 Z2023 103),Z5604,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2796,Z6564,Z2796,Z2796⟩⟩,⟨⟨(R u103 Z342 103),Z3986,Z7607,(R u103 Z342 103)⟩,⟨(R (R Z1354 u74 74) u92 92),Z5218,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R Z2241 u75 75),Z5779,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u113 Z2933 113),(R (R Z6758 u68 68) u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4310,(R Z7747 u64 64),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1593 93),Z5328,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2497 49),(R Z6054 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3315 u124 124),(R (R Z6877 u64 64) u68 68),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z1009,Z4550,Z1009,Z1009⟩,⟨Z1830,Z5457,Z1830,Z1830⟩,⟨Z2628,Z6378,Z2628,Z2628⟩,⟨Z3505,(R Z7094 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3569,(R Z7166 u64 64),(R u1 Z15 1)⟩,⟨(R u93 Z1082 93),(R (R Z4664 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5502,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2678 u124 124),Z6444,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3799,(R Z7504 u24 24),(R u65 Z233 65)⟩,⟨Z1234,Z4839,Z1234,Z1234⟩,⟨(R Z2054 u39 39),(R (R Z5660 u60 60) u124 124),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u103 Z2833 103),(R Z6626 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4038 u60 60) u124 124),(R Z7661 u24 24),(R u80 Z394 80)⟩,⟨Z1401,Z5262,Z1401,Z1401⟩,⟨(R u109 Z2319 109),(R (R Z5844 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3012,(R Z6809 u68 68),Z3012,Z3012⟩⟩,⟨⟨Z923,Z4374,(R Z7796 u64 64),Z923⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5358,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,(R Z6124 u24 24),Z2522,Z2522⟩,⟨Z3355,Z6954,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R Z7285 u74 74),(R u65 Z34 65)⟩,⟨Z1127,(R (R Z4710 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1961,(R (R Z5548 u60 60) u124 124),Z1961,Z1961⟩,⟨(R u62 Z2742 62),(R Z6480 u24 24),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z283,Z3837,(R Z7530 u64 64),Z283⟩,⟨Z1250,(R (R Z4873 u60 60) u124 124),Z1250,Z1250⟩,⟨(R u109 Z2110 109),Z5713,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2872,(R Z6688 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z529,Z4235,(R Z7689 u92 92),Z529⟩,⟨(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),(R (R Z5282 u60 60) u124 124),(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61)⟩,⟨(R u45 Z2394 45),(R (R Z5964 u68 68) u74 74),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3050 u124 124),(R (R Z6831 u68 68) u92 92),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z957,Z4449,Z7846,Z957⟩,⟨Z1755,Z5385,Z1755,Z1755⟩,⟨(R u113 Z2554 113),(R Z6204 u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3422,(R (R Z6991 u64 64) u92 92),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3661,(R (R Z7340 u24 24) u75 75),Z88⟩,⟨Z1146,Z4784,Z1146,Z1146⟩,⟨(R u103 Z2004 103),Z5580,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2776,(R Z6524 u92 92),Z2776,Z2776⟩⟩,⟨⟨Z308,Z3878,(R Z7568 u24 24),Z308⟩,⟨Z1307,Z5198,Z1307,Z1307⟩,⟨(R u108 Z2176 108),(R (R Z5744 u60 60) u124 124),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2888,(R Z6728 u68 68),Z2888,Z2888⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z4278,(R (R Z7729 u64 64) u92 92),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1499 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z6012 u68 68),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3258,(R Z6854 u68 68),Z3258,Z3258⟩⟩,⟨⟨Z986,Z4513,Z986,Z986⟩,⟨(R u103 Z1798 103),Z5425,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2591 49),(R Z6274 u75 75),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3465,(R Z7058 u75 75),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z148,Z3756,(R Z7372 u75 75),Z148⟩,⟨Z1184,(R (R Z4810 u60 60) u124 124),Z1184,Z1184⟩,⟨(R u103 Z2027 103),(R (R Z5614 u60 60) u124 124),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2810 u39 39),Z6578,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z347,Z3994,(R Z7622 u64 64),Z347⟩,⟨(R Z1358 u74 74),Z5229,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5797,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2946,(R (R Z6769 u68 68) u75 75),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4322,Z7759,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,Z5333,Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z6064,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,Z6888,Z3319,Z3319⟩⟩,⟨⟨Z1022,(R (R Z4579 u60 60) u124 124),Z1022,Z1022⟩,⟨(R Z1839 u44 44),(R (R Z5461 u60 60) u124 124),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2649 u60 60),Z6392,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3519,Z7101,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R Z7207 u74 74),(R u65 Z21 65)⟩,⟨Z1101,(R (R Z4682 u60 60) u124 124),Z1101,Z1101⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5516,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2688 49),(R (R Z6452 u24 24) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3811,(R Z7509 u24 24),(R u14 Z249 14)⟩,⟨Z1238,(R (R Z4846 u60 60) u124 124),Z1238,Z1238⟩,⟨(R u103 Z2058 103),(R (R Z5677 u60 60) u124 124),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2843,Z6658,Z2843,Z2843⟩⟩,⟨⟨Z406,Z4046,(R Z7665 u24 24),Z406⟩,⟨(R (R Z1409 u75 75) u92 92),Z5267,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2323 109),(R (R Z5854 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3023 u60 60),(R (R Z6817 u64 64) u68 68),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z930,Z4402,Z7809,Z930⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5364,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),Z6148,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3373,Z6966,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R Z7310 u75 75),(R u1 Z38 1)⟩,⟨Z1133,(R (R Z4726 u60 60) u124 124),Z1133,Z1133⟩,⟨Z1965,Z5555,Z1965,Z1965⟩,⟨(R u62 Z2748 62),(R Z6488 u24 24),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z292,Z3852,Z7542,Z292⟩,⟨Z1254,Z4888,Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z5719,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2876,Z6704,Z2876,Z2876⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4243 u60 60) u124 124),(R Z7697 u92 92),(R Z534 u12 12)⟩,⟨(R u93 Z1487 93),Z5294,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2411 109),(R Z5980 u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z6838 u64 64) u68 68) u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z967,(R (R Z4459 u60 60) u124 124),Z967,Z967⟩,⟨Z1759,Z5398,Z1759,Z1759⟩,⟨(R u113 Z2558 113),(R Z6220 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3428,(R Z7000 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3677,(R Z7353 u75 75),(R u1 Z92 1)⟩,⟨Z1161,Z4790,Z1161,Z1161⟩,⟨(R u103 Z2010 103),Z5592,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2783,Z6536,Z2783,Z2783⟩⟩,⟨⟨(R Z323 u39 39),Z3882,(R Z7576 u24 24),(R Z323 u39 39)⟩,⟨Z1317,Z5204,Z1317,Z1317⟩,⟨Z2209,(R (R Z5751 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2892,(R (R Z6736 u24 24) u68 68),Z2892,Z2892⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4290,Z7735,(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1552 u78 78) u126 126),Z5316,(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R u80 Z2476 80),(R Z6024 u68 68),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3263,(R Z6860 u68 68),Z3263,Z3263⟩⟩,⟨⟨Z992,Z4529,Z992,Z992⟩,⟨Z1815,Z5434,Z1815,Z1815⟩,⟨(R u113 Z2605 113),(R Z6288 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3491,(R Z7063 u75 75),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z164,Z3762,(R (R Z7387 u64 64) u75 75),Z164⟩,⟨Z1195,Z4815,Z1195,Z1195⟩,⟨Z2041,Z5638,Z2041,Z2041⟩,⟨Z2817,Z6588,Z2817,Z2817⟩⟩,⟨⟨Z360,Z4006,(R (R Z7635 u24 24) u92 92),Z360⟩,⟨Z1363,Z5236,Z1363,Z1363⟩,⟨(R u108 (R u76 Z2283 76) 108),(R (R Z5804 u60 60) u124 124),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u62 Z2964 62),(R (R (R Z6778 u64 64) u68 68) u75 75),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4336,(R Z7767 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),(R (R Z5337 u60 60) u124 124),(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2509 113),Z6078,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3324,(R Z6900 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R Z1038 u68 68),Z4597,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1847,(R (R Z5470 u60 60) u124 124),Z1847,Z1847⟩,⟨(R Z2653 u60 60),(R Z6404 u24 24),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3527,(R Z7112 u24 24),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R (R (R Z7237 u24 24) u64 64) u74 74),(R u65 Z25 65)⟩,⟨(R (R Z1116 u24 24) u30 30),Z4694,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z1937,Z5527,Z1937,Z1937⟩,⟨(R u113 Z2708 113),(R Z6460 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3820,(R Z7514 u92 92),(R u14 Z261 14)⟩,⟨Z1242,(R (R Z4856 u60 60) u124 124),Z1242,Z1242⟩,⟨(R u103 Z2063 103),Z5697,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6668,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z465 14),Z4196,(R Z7679 u24 24),(R u14 Z465 14)⟩,⟨Z1414,Z5272,Z1414,Z1414⟩,⟨(R u109 Z2328 109),(R (R Z5863 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3042,(R (R Z6821 u24 24) u68 68),Z3042,Z3042⟩⟩,⟨⟨Z934,(R (R Z4410 u60 60) u124 124),Z7815,Z934⟩,⟨Z1734,Z5373,Z1734,Z1734⟩,⟨(R u49 Z2530 49),(R Z6168 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3392,(R Z6978 u24 24),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R Z7316 u75 75),(R u1 Z42 1)⟩,⟨Z1137,Z4770,Z1137,Z1137⟩,⟨Z1969,(R (R Z5569 u60 60) u124 124),Z1969,Z1969⟩,⟨(R u62 Z2752 62),(R Z6500 u92 92),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z297 u78 78),Z3861,Z7552,(R Z297 u78 78)⟩,⟨Z1278,(R (R Z4895 u60 60) u124 124),Z1278,Z1278⟩,⟨Z2146,Z5733,Z2146,Z2146⟩,⟨Z2880,(R Z6717 u68 68),Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4254,(R Z7709 u92 92),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),Z5299,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5988 u68 68) u92 92),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R Z6843 u68 68),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z971,Z4478,Z971,Z971⟩,⟨Z1763,(R (R Z5405 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u49 Z2577 49),(R (R Z6232 u64 64) u74 74),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3454,Z7029,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3710,(R Z7358 u75 75),(R u1 Z102 1)⟩,⟨(R (R Z1170 u24 24) u31 31),Z4798,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R u103 Z2016 103),Z5599,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2787,Z6550,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z333 103),Z3895,(R Z7583 u92 92),(R u103 Z333 103)⟩,⟨Z1327,Z5213,Z1327,Z1327⟩,⟨(R u108 Z2218 108),Z5760,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z2916 u61 61),(R (R Z6747 u64 64) u68 68),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u80 Z812 80),Z4296,Z7742,(R u80 Z812 80)⟩,⟨(R u93 Z1583 93),Z5322,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2481 80),Z6032,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z6871 u68 68),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z999,Z4538,Z999,Z999⟩,⟨Z1822,Z5449,Z1822,Z1822⟩,⟨(R u113 Z2615 113),(R Z6354 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3498,(R Z7083 u24 24),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3767,(R Z7490 u92 92),(R u1 Z195 1)⟩,⟨Z1199,Z4822,Z1199,Z1199⟩,⟨Z2045,(R (R Z5644 u60 60) u124 124),Z2045,Z2045⟩,⟨Z2822,(R Z6600 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4016,(R (R (R Z7642 u24 24) u64 64) u92 92),(R (R Z378 u16 16) u24 24)⟩,⟨Z1374,Z5242,Z1374,Z1374⟩,⟨(R u45 Z2303 45),Z5810,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2992,(R Z6796 u68 68),Z2992,Z2992⟩⟩,⟨⟨Z895,Z4351,Z7774,Z895⟩,⟨(R u80 Z1642 80),Z5343,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2513 113),Z6092,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3331,(R Z6918 u75 75),Z3331,Z3331⟩⟩,⟨⟨Z1042,Z4608,Z1042,Z1042⟩,⟨(R u108 Z1855 108),(R (R Z5478 u60 60) u124 124),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2664,Z6416,Z2664,Z2664⟩,⟨Z3536,(R Z7120 u92 92),Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40577 ok40577)
