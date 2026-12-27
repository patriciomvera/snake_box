import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s23498 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 589891) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 6641602578033813061672) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358554259650) (lf 1130512368053829652) (lf 125358554259650) (lf 125358554259650)) (lf 1024123)) (node (node (lf 13356032135) (lf 1144008871808172048) (lf 13356032135) (lf 13356032135)) (node (lf 12684992653) (lf 117659287601196) (lf 12684992653) (lf 12684992653)) (node (lf 48934106488855) (lf 138003205652568) (lf 48934106488855) (lf 48934106488855)) (lf 3178789)) (node (node (lf 7748434236364146507923) (lf 819738703387082776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 98964368785460) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369885) (lf 134149948997646) (lf 8389369885) (lf 8389369885)) (lf 3195235)) (node (node (lf 48929945329673) (lf 1144000075715379228) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056371) (lf 117656066375756) (lf 2056371) (lf 2056371)) (node (lf 16577781959) (lf 9076897052742051069988) (lf 16577781959) (lf 16577781959)) (lf 10469269532))) (node (node (node (lf 1597575) (lf 1597536) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 105564391079976) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964745) (lf 16845684774) (lf 48933166964745) (lf 48933166964745)) (lf 1148555360443547838)) (node (node (lf 83572078723204) (lf 105558217064464) (lf 83572078723204) (lf 83572078723204)) (node (lf 1433773) (lf 819750798014988334) (lf 1433773) (lf 1433773)) (node (lf 9076798002144061472918) (lf 76974940848136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3359023)) (node (node (lf 86321931657349) (lf 9371900836136794882072) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 12214599734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695256) (lf 7305658333195195957270) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3244399)) (node (node (lf 828746454143238280) (lf 10469998620) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058221) (lf 14362312790) (lf 12685058221) (lf 12685058221)) (lf 68726792478765) (lf 13087522846))) (node (node (node (lf 4630814725) (lf 954846689523597328) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999369) (lf 7822203208151649861676) (lf 57728185999369) (lf 57728185999369)) (node (lf 1826959) (lf 1048699) (lf 1826959) (lf 1826959)) (lf 3449251)) (node (node (lf 42334217707533) (lf 1015824) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638579237) (lf 116559910174766) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311374647448) (lf 9127854088) (lf 119311374647448) (lf 119311374647448)) (lf 3440961)) (node (node (lf 47832447000599) (lf 86871887822876) (lf 47832447000599) (lf 47832447000599)) (node (lf 11511025036863824265240) (lf 1144019866924712000) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1892547) (lf 12348932152) (lf 1892547) (lf 1892547)) (lf 3416479)) (node (node (lf 85837127663780156267462668) (lf 783713203023888414) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 1130512367248523272) (lf 12953575599) (lf 12953575599)) (lf 16577880243) (lf 819749701120606252))) (node (node (node (lf 4764803079) (lf 86866519113744) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 105564659515436) (lf 15772000427) (lf 15772000427)) (node (lf 119311307530389) (lf 138001058218040) (lf 119311307530389) (lf 119311307530389)) (lf 3277079)) (node (node (lf 10671480971) (lf 7084324427007554584600) (lf 10671480971) (lf 10671480971)) (node (lf 134702859460757) (lf 864790090944610356) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827027) (lf 101164465455116) (lf 1827027) (lf 1827027)) (lf 3457357)) (node (node (lf 100615985488019) (lf 95667980976156) (lf 100615985488019) (lf 100615985488019)) (node (lf 516157) (lf 116554675683400) (lf 516157) (lf 516157)) (node (lf 7852564517) (lf 14496366680) (lf 7852564517) (lf 7852564517)) (lf 548880)) (node (node (lf 999903581552459926) (lf 963857187447865374) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575609) (lf 1130537656284774412) (lf 12953575609) (lf 12953575609)) (lf 69826975260759) (lf 13087653934)))) (node (node (node (node (lf 286727) (lf 1335372) (lf 286727) (lf 286727)) (node (lf 99517413499013) (lf 94569274638376) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276495052932) (lf 1130538756333289492) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2056427)) (node (node (lf 40133315338247) (lf 95663954444304) (lf 40133315338247) (lf 40133315338247)) (node (lf 61026049810447) (lf 1144008871808598060) (lf 61026049810447) (lf 61026049810447)) (node (lf 119311441748167) (lf 1130538760896692312) (lf 119311441748167) (lf 119311441748167)) (lf 3309861)) (node (node (lf 29139004497941) (lf 864774699660869656) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104703966975552176150) (lf 864791189114060854) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510338135) (lf 972855593428254734) (lf 6510338135) (lf 6510338135)) (lf 3342691)) (node (node (lf 10330573028832560988168) (lf 85770229088284) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362575925) (lf 139646433230924) (lf 4362575925) (lf 4362575925)) (node (lf 57731273269289) (lf 972868787567788070) (lf 57731273269289) (lf 57731273269289)) (lf 1144021518205829148))) (node (node (node (lf 1597587) (lf 17046683683) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 11274879016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 16845946950) (lf 57729259970569) (lf 57729259970569)) (lf 70927023841345)) (node (node (lf 92369178402948) (lf 116553870278672) (lf 92369178402948) (lf 92369178402948)) (node (lf 1417385) (lf 864786792409727022) (lf 1417385) (lf 1417385)) (node (lf 48934106603593) (lf 6124994647185017716744) (lf 48934106603593) (lf 48934106603593)) (lf 3408183)) (node (node (lf 117108257235077) (lf 83571205996568) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515577) (lf 139650191573046) (lf 1515577) (lf 1515577)) (node (lf 1585337444088922200) (lf 134151425392676) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3195253)) (node (node (lf 972878684850667656) (lf 756691603649003550) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564735) (lf 17046683744) (lf 1564735) (lf 1564735)) (lf 13429720636300764741676) (lf 774711505823563816))) (node (node (node (lf 13221568645) (lf 711654505045000208) (lf 13221568645) (lf 13221568645)) (node (lf 12416524455) (lf 7084360466799689891884) (lf 12416524455) (lf 12416524455)) (node (lf 102158438002440724053245970) (lf 1130512369261789222) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3211529)) (node (node (lf 95118293049477) (lf 702645111196188696) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864357) (lf 117659421818926) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564360344) (lf 6789149491433807593480) (lf 14564360344) (lf 14564360344)) (lf 3547567)) (node (node (lf 84022336846697872777953286) (lf 92369446043676) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115288719513) (lf 117660629778496) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990851) (lf 108864805060676) (lf 1990851) (lf 1990851)) (lf 3539325)) (node (node (lf 990878240020267148) (lf 98966650126366) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 137997836992520) (lf 12819292319) (lf 12819292319)) (lf 68727329415221) (lf 11543273516))) (node (node (node (lf 2617434119) (lf 1144001175226662928) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 954857684640301100) (lf 1417261) (lf 1417261)) (node (lf 134704738771141) (lf 1130512371275055172) (lf 134704738771141) (lf 134704738771141)) (lf 3490073)) (node (node (lf 11745353871) (lf 7822203197156533583896) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424759956) (lf 12080185396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056403) (lf 9396092940) (lf 2056403) (lf 2056403)) (lf 3178841)) (node (node (lf 118209782210711) (lf 98966515908636) (lf 118209782210711) (lf 118209782210711)) (node (lf 516139) (lf 14362001480) (lf 516139) (lf 516139)) (node (lf 15369543845) (lf 16509747304) (lf 15369543845) (lf 15369543845)) (lf 878287699444989976)) (node (node (lf 319523) (lf 116558836432926) (lf 319523) (lf 319523)) (node (lf 581699) (lf 10403037198) (lf 581699) (lf 581699)) (lf 13798700558169410289718) (lf 107214464090164)))) (node (node (node (node (lf 1106053) (lf 139646433067075) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 98967321215016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736550504384708614) (lf 1130511268676403222) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 114852565098911132447113276)) (node (node (lf 79790579942186610048679940) (lf 12080021520) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11142328850567594819598) (lf 7084360467899201519662) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804250415255) (lf 138005084799080) (lf 135804250415255) (lf 135804250415255)) (lf 3227943)) (node (node (lf 46732801187861) (lf 963853888912982040) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 864791192335286326) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376054815) (lf 134150351650836) (lf 6376054815) (lf 6376054815)) (lf 3309929)) (node (node (lf 119307280507029) (lf 954848891231698972) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074925) (lf 117661971955796) (lf 4094074925) (lf 4094074925)) (node (lf 13282128667113555558440) (lf 1107986671993798712) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 810737553727979550))) (node (node (node (lf 1409359877) (lf 139651063988348) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 11274911784) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663115) (lf 16375832692) (lf 1663115) (lf 1663115)) (lf 3187075)) (node (node (lf 13624254603) (lf 622608) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 11677532206) (lf 1466419) (lf 1466419)) (node (lf 48934106505241) (lf 101164197019656) (lf 48934106505241) (lf 48934106505241)) (lf 3277113)) (node (node (lf 117110136348821) (lf 1143997876692549656) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558569) (lf 12885491776) (lf 35737953558569) (lf 35737953558569)) (node (lf 876647) (lf 107763280150566) (lf 876647) (lf 876647)) (lf 3277175)) (node (node (lf 1286299) (lf 7084324430306089467934) (lf 1286299) (lf 1286299)) (node (lf 8523358271) (lf 1130481580922486792) (lf 8523358271) (lf 8523358271)) (lf 13503584176538450182190) (lf 92363809120296))) (node (node (node (lf 11074183301) (lf 864776894657298448) (lf 11074183301) (lf 11074183301)) (node (lf 11342749833) (lf 7084369473998944649260) (lf 11342749833) (lf 11342749833)) (node (lf 14430134419) (lf 137999850258470) (lf 14430134419) (lf 14430134419)) (lf 3408145)) (node (node (lf 94568470126730) (lf 711652310450946072) (lf 94568470126730) (lf 94568470126730)) (node (lf 93091568025198314593337364) (lf 95665833902126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778315) (lf 828737105206640648) (lf 778315) (lf 778315)) (lf 3342661)) (node (node (lf 84023517546408279848181766) (lf 774704904257503260) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101716973658265) (lf 1144019866924875840) (lf 101716973658265) (lf 101716973658265)) (node (lf 7315726437) (lf 135253084520516) (lf 7315726437) (lf 7315726437)) (lf 3506559)) (node (node (lf 1302559) (lf 864777994974527518) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 1130481581190922252) (lf 17114325151) (lf 17114325151)) (lf 134705544077493) (lf 810743601377476654))) (node (node (node (lf 10134560903) (lf 11274616848) (lf 10134560903) (lf 10134560903)) (node (lf 11068532857727317475340) (lf 94566322110508) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9003002018649834406084) (lf 138001863524420) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3473693)) (node (node (lf 1224988445433233416) (lf 783709906368053272) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1499191) (lf 12080218164) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 135249326424076) (lf 6510321749) (lf 6510321749)) (lf 3375457)) (node (node (lf 1253401) (lf 9371765730346996776988) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 1015880) (lf 1548467) (lf 1548467)) (node (lf 7047274567) (lf 16509747310) (lf 7047274567) (lf 7047274567)) (lf 13087473688)) (node (node (lf 1368227) (lf 963857189998084126) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 1130512367651176462) (lf 1630403) (lf 1630403)) (lf 140204310323383) (lf 13087719478)))) (node (node (node (node (lf 1597573) (lf 14362894422) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 100066832859176) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964805) (lf 137998776516630) (lf 48933166964805) (lf 48933166964805)) (lf 115457138711704186097745982)) (node (node (lf 79791760605869320014209030) (lf 100062001020944) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11745419407) (lf 819750794525327406) (lf 11745419407) (lf 11745419407)) (node (lf 9076798002144061571270) (lf 138005219033198) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326251)) (node (node (lf 99516071190675) (lf 1143997876692156440) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669463) (lf 12214435894) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038111) (lf 107762206408726) (lf 14967038111) (lf 14967038111)) (lf 3244397)) (node (node (lf 101715094446217) (lf 9371909845535072895004) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107757) (lf 139652204838996) (lf 8389107757) (lf 8389107757)) (node (lf 7315742763) (lf 108860241936454) (lf 7315742763) (lf 7315742763)) (lf 963859941058854942))) (node (node (node (lf 2483134469) (lf 783709901133381648) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 1144006672785342504) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939107644646129676) (lf 16509788278) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3293443)) (node (node (lf 15944059559947) (lf 1144030862041055248) (lf 15944059559947) (lf 15944059559947)) (node (lf 16308936883) (lf 11677564974) (lf 16308936883) (lf 16308936883)) (node (lf 53332287234073) (lf 9127657480) (lf 53332287234073) (lf 53332287234073)) (lf 3506491)) (node (node (lf 7822230220957885309060) (lf 7084261378811794538524) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953542169) (lf 963875879145537600) (lf 35737953542169) (lf 35737953542169)) (node (lf 1876163) (lf 11141120038) (lf 1876163) (lf 1876163)) (lf 3187075)) (node (node (lf 1286173) (lf 774706005648179230) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 16845438984) (lf 4228243487) (lf 4228243487)) (lf 1990771) (lf 11274838056))) (node (node (node (lf 1105927) (lf 783713199668314128) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 100067101294636) (lf 3154485291) (lf 3154485291)) (node (lf 64327403610133) (lf 1130512370469748792) (lf 64327403610133) (lf 64327403610133)) (lf 3195157)) (node (node (lf 17043571204103) (lf 756688305114120216) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702859493557) (lf 1144009971320455214) (lf 134702859493557) (lf 134702859493557)) (node (lf 1827037) (lf 7969660049559096819724) (lf 1827037) (lf 1827037)) (lf 3293511)) (node (node (lf 100615985504407) (lf 6715398554930970476572) (lf 100615985504407) (lf 100615985504407)) (node (lf 864792845495992472) (lf 116553870311496) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 7852630117) (lf 13288439878) (lf 7852630117) (lf 7852630117)) (lf 100059182293008)) (node (node (lf 10551960982613777399822) (lf 9371810767442782191646) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806492703664705601592) (lf 1130504670935449612) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1103514964915290292) (lf 954858784151683107))) (node (node (node (lf 11208351879) (lf 864785690750451728) (lf 11208351879) (lf 11208351879)) (node (lf 11611234469) (lf 116559775957036) (lf 11611234469) (lf 11611234469)) (node (lf 9003002017000365523092) (lf 1130522267014070342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440927)) (node (node (lf 1543675923) (lf 98966247473176) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 963869282746941492) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389369941) (lf 91268994875406) (lf 8389369941) (lf 8389369941)) (lf 3490145)) (node (node (lf 31337759301641) (lf 864776898684125212) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564843) (lf 116556554731596) (lf 1564843) (lf 1564843)) (node (lf 7449927719) (lf 16509829238) (lf 7449927719) (lf 7449927719)) (lf 783715955829489692)) (node (node (lf 29140078370853) (lf 1144001175227203614) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943860034904130) (lf 1130485979774369812) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1144050111280234678) (lf 13087801408))))) (node (node (node (node (node (lf 155653) (lf 1597512) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 6715389554328785485864) (lf 125905692598437) (lf 125905692598437)) (node (lf 116561454579844) (lf 1130522263658627092) (lf 116561454579844) (lf 116561454579844)) (lf 1040507)) (node (node (lf 1122313) (lf 819750793317302288) (lf 1122313) (lf 1122313)) (node (lf 846771849111306380) (lf 9371909854331165917228) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 65426915254295) (lf 138003205685336) (lf 65426915254295) (lf 65426915254295)) (lf 3195173)) (node (node (lf 1220629) (lf 864774696439644184) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 12080611380) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832803997) (lf 135249460641806) (lf 14832803997) (lf 14832803997)) (lf 3228003)) (node (node (lf 48932092846101) (lf 963856087936237596) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056347) (lf 1144031961552699468) (lf 2056347) (lf 2056347)) (node (lf 16577781927) (lf 828753597881057318) (lf 16577781927) (lf 16577781927)) (lf 10940022812))) (node (node (node (lf 1204363) (lf 1335420) (lf 1204363) (lf 1204363)) (node (lf 6715398561535624495238) (lf 954855485617012776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259986953) (lf 16845832248) (lf 57729259986953) (lf 57729259986953)) (lf 140204511576254)) (node (node (lf 92368171745412) (lf 12885426192) (lf 92368171745412) (lf 92368171745412)) (node (lf 1433769) (lf 9371765740242601426990) (lf 1433769) (lf 1433769)) (node (lf 9076798001593970114710) (lf 7969624018563054534664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457327)) (node (node (lf 99516339658901) (lf 117657945423896) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925158) (lf 100063880413238) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457348696) (lf 91270471270436) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3285391)) (node (node (lf 972861642219094152) (lf 139648446742556) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685058205) (lf 139652339056726) (lf 12685058205) (lf 12685058205)) (lf 68726792429645) (lf 89620801880094))) (node (node (node (lf 9463472261) (lf 10200743952) (lf 9463472261) (lf 9463472261)) (node (lf 11342766245) (lf 783720899605282860) (lf 11342766245) (lf 11342766245)) (node (lf 122059348295822) (lf 2056320) (lf 122059348295822) (lf 122059348295822)) (lf 3514795)) (node (node (lf 42333143932933) (lf 17046683664) (lf 42333143932933) (lf 42333143932933)) (node (lf 31339638579221) (lf 954858786836348974) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311374647448) (lf 6125057697579801018376) (lf 119311374647448) (lf 119311374647448)) (lf 3473729)) (node (node (lf 47830836371475) (lf 711654511353249820) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288719541) (lf 116561118134336) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892515) (lf 134152767569976) (lf 1892515) (lf 1892515)) (lf 3441021)) (node (node (lf 103914386137229) (lf 95668115193886) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575583) (lf 1130522262853320712) (lf 12953575583) (lf 12953575583)) (lf 9224480056519836713138) (lf 963864889196724268))) (node (node (node (lf 1543626759) (lf 954849988058529808) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 864785694777147436) (lf 11745452171) (lf 11745452171)) (node (lf 121510599237829) (lf 1130537659237564472) (lf 121510599237829) (lf 121510599237829)) (lf 3326231)) (node (node (lf 11745222795) (lf 774702705234247704) (lf 11745222795) (lf 11745222795)) (node (lf 134702322458773) (lf 105565196386356) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056415) (lf 107761535320076) (lf 2056415) (lf 2056415)) (lf 3162451)) (node (node (lf 118208171532435) (lf 9371729701549977747484) (lf 118208171532435) (lf 118208171532435)) (node (lf 499763) (lf 14227767368) (lf 499763) (lf 499763)) (node (lf 6778560549) (lf 134154915053656) (lf 6778560549) (lf 6778560549)) (lf 1597456)) (node (node (lf 999903581552459918) (lf 86867861667870) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559225) (lf 1130538755796418572) (lf 12953559225) (lf 12953559225)) (lf 69826975162455) (lf 95668451377198)))) (node (node (node (node (lf 548871) (lf 622659) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 783718700582027304) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 16845553686) (lf 1630279) (lf 1630279)) (lf 70926889558125)) (node (node (lf 22541666230281) (lf 11677319184) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049777679) (lf 11543740460) (lf 61026049777679) (lf 61026049777679)) (node (lf 122610110881991) (lf 138003205849176) (lf 122610110881991) (lf 122610110881991)) (lf 3326245)) (node (node (lf 46731190542357) (lf 954846689523990552) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 7822284278442500816950) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8523620447) (lf 101165002326036) (lf 8523620447) (lf 8523620447)) (lf 3178857)) (node (node (lf 10330573028832560971784) (lf 1144000075715411996) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362575917) (lf 1015884) (lf 4362575917) (lf 4362575917)) (node (lf 1621353597059760200) (lf 891813889879621688) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 756694358199435294))) (node (node (node (lf 7158066364012550996100) (lf 17046986878) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 92367298822184) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 2056296) (lf 57730333745161) (lf 57730333745161)) (lf 70927023611969)) (node (node (lf 1006739467) (lf 589840) (lf 1006739467) (lf 1006739467)) (node (lf 1581229) (lf 105564793733166) (lf 1581229) (lf 1581229)) (node (lf 48934106603545) (lf 7305586267904576503816) (lf 48934106603545) (lf 48934106603545)) (lf 3424567)) (node (node (lf 117110136316053) (lf 1143997876692320280) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953558581) (lf 1144014369366966326) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585337444088905816) (lf 135250937036836) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3211639)) (node (node (lf 972878684850651272) (lf 756691605259616286) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592311) (lf 139646433460320) (lf 4362592311) (lf 4362592311)) (lf 69826438324271) (lf 783718705078321192))) (node (node (node (lf 10000375941) (lf 774704900767711248) (lf 10000375941) (lf 10000375941)) (node (lf 11342766217) (lf 98967589650476) (lf 11342766217) (lf 11342766217)) (node (lf 14430150867) (lf 1130522264866586662) (lf 14430150867) (lf 14430150867)) (lf 3293449)) (node (node (lf 774704907278172292) (lf 85772107743256) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864341) (lf 963865986091106350) (lf 64325255864341) (lf 64325255864341)) (node (lf 778333) (lf 7305658325498614562824) (lf 778333) (lf 778333)) (lf 3178821)) (node (node (lf 84023517438318590189256710) (lf 6641602571436743295004) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107875993) (lf 963875881695756352) (lf 101717107875993) (lf 101717107875993)) (node (lf 1990819) (lf 118760409858116) (lf 1990819) (lf 1990819)) (lf 3359103)) (node (node (lf 990895282651873428) (lf 810734802667208734) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325175) (lf 1130537656016338952) (lf 17114325175) (lf 17114325175)) (lf 68727329300533) (lf 13087637548))) (node (node (node (lf 4764917767) (lf 810740295393411088) (lf 4764917767) (lf 4764917767)) (node (lf 59926403964965) (lf 963864884029259820) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311307415701) (lf 1130522266879852612) (lf 119311307415701) (lf 119311307415701)) (lf 3375389)) (node (node (lf 783713206178758790) (lf 7895990173451506008088) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 98964368588852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056395) (lf 9396125708) (lf 2056395) (lf 2056395)) (lf 3359067)) (node (node (lf 7895918115861830975622) (lf 810733703155580956) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417835) (lf 786504) (lf 417835) (lf 417835)) (node (lf 1892455) (lf 1048680) (lf 1892455) (lf 1892455)) (lf 107212585041944)) (node (node (lf 352291) (lf 9371900839435329765406) (lf 352291) (lf 352291)) (node (lf 614467) (lf 16845488142) (lf 614467) (lf 614467)) (lf 140204310421719) (lf 12080930868)))) (node (node (node (node (lf 1138821) (lf 14227767331) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 810740300225347624) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 1130512368188047382) (lf 15503909063) (lf 15503909063)) (lf 2089087)) (node (node (lf 79791760533807327459983364) (lf 1144013269854748688) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745452199) (lf 810743596881182766) (lf 11745452199) (lf 11745452199)) (node (lf 135804116164807) (lf 138005219033192) (lf 135804116164807) (lf 135804116164807)) (lf 3260711)) (node (node (lf 83417800140907063963435012) (lf 83569326784536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015777091751) (lf 9371810780636921724982) (lf 105015777091751) (lf 105015777091751)) (node (lf 8523603999) (lf 135249863294996) (lf 8523603999) (lf 8523603999)) (lf 3342697)) (node (node (lf 101715094462601) (lf 9371900838335818137628) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074909) (lf 9371909876321398472788) (lf 4094074909) (lf 4094074909)) (node (lf 1621353597059530792) (lf 891820486949388356) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 819744752982736926))) (node (node (node (lf 2483101701) (lf 702645106632753168) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 963862685677174824) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 16846323828) (lf 59928551661581) (lf 59928551661581)) (lf 3195139)) (node (node (lf 11476787339) (lf 8322121744) (lf 11476787339) (lf 11476787339)) (node (lf 3691421747) (lf 1144009971320029230) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 107761266884616) (lf 53332287332425) (lf 53332287332425)) (lf 3359035)) (node (node (lf 6641530511650192507012) (lf 6346391615862070296604) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558553) (lf 105561438355520) (lf 35737953558553) (lf 35737953558553)) (node (lf 106994141370981130044981282) (lf 108862791794726) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309943)) (node (node (lf 1302683) (lf 7895981169550786134046) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 1130484879457419272) (lf 4228309039) (lf 4228309039)) (lf 1648378493627318318) (lf 107213658587176))) (node (node (node (lf 13221666949) (lf 10469212176) (lf 13221666949) (lf 13221666949)) (node (lf 101716168319113) (lf 819749695013699628) (lf 101716168319113) (lf 101716168319113)) (node (lf 1744981) (lf 1130537658029604902) (lf 1744981) (lf 1744981)) (lf 3457297)) (node (node (lf 94568470126724) (lf 86871619387416) (lf 94568470126724) (lf 94568470126724)) (node (lf 101716973740197) (lf 1144009971320225838) (lf 101716973740197) (lf 101716973740197)) (node (lf 1007711) (lf 828737106817253384) (lf 1007711) (lf 1007711)) (lf 3162439)) (node (node (lf 87421443301523) (lf 94568469331996) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288604825) (lf 12885917760) (lf 106115288604825) (lf 106115288604825)) (node (lf 7852597349) (lf 13154385988) (lf 7852597349) (lf 7852597349)) (lf 3539327)) (node (node (lf 10551816850382935736334) (lf 864777996316704798) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 10403020812) (lf 1581121) (lf 1581121)) (lf 134706416615636) (lf 819750800632234030))) (node (node (node (lf 11208302727) (lf 1144006672784883728) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865973856059404) (lf 1144008871808434220) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8117540287063797563540) (lf 1130537660042870852) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3490077)) (node (node (lf 149534722342924) (lf 9371729699350954491928) (lf 149534722342924) (lf 149534722342924)) (node (lf 31339772796967) (lf 98964368621620) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321741) (lf 9396289548) (lf 6510321741) (lf 6510321741)) (lf 3408225)) (node (node (lf 13745439023113) (lf 864776895194464284) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548459) (lf 17046683720) (lf 1548459) (lf 1548459)) (node (lf 7047274535) (lf 1048686) (lf 7047274535) (lf 7047274535)) (lf 107212585271320)) (node (node (lf 1400995) (lf 9371909846634584522782) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 137998239596558) (lf 1663171) (lf 1663171)) (lf 140204310192311) (lf 107215269396544)))) (node (node (node (node (lf 1138823) (lf 1144031966183538774) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 9371765736944066543656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 1130537656955863062) (lf 57729259987013) (lf 57729259987013)) (lf 115457101795695841518534718)) (node (node (lf 79791760605869320014209028) (lf 12214255632) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 855780147877691534) (lf 7896026214343152943150) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191327264458147414166) (lf 16845373550) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375405)) (node (node (lf 117108257235091) (lf 954846690329395224) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968418983) (lf 100063880249398) (lf 135801968418983) (lf 135801968418983)) (node (lf 2089183) (lf 108861718052886) (lf 2089183) (lf 2089183)) (lf 3342701)) (node (node (lf 119307280490633) (lf 10469769244) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107741) (lf 1144030862041382996) (lf 8389107741) (lf 8389107741)) (node (lf 7449960523) (lf 118755846635608) (lf 7449960523) (lf 7449960523)) (lf 89620801650718))) (node (node (node (lf 4630618117) (lf 810731499300257808) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 11275305000) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663175) (lf 16846340214) (lf 1663175) (lf 1663175)) (lf 3326211)) (node (node (lf 42333143932939) (lf 14362001424) (lf 42333143932939) (lf 42333143932939)) (node (lf 12282388627) (lf 95665833738286) (lf 12282388627) (lf 12282388627)) (node (lf 12691760790363645214744) (lf 9127690248) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3350935)) (node (node (lf 1237015) (lf 7822131141761518780444) (lf 1237015) (lf 1237015)) (node (lf 31339638497305) (lf 105559559340096) (lf 31339638497305) (lf 31339638497305)) (node (lf 1876131) (lf 107764488110136) (lf 1876131) (lf 1876131)) (lf 3219847)) (node (node (lf 10478020865789331144716) (lf 9371720695450234617886) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341871) (lf 1130494775062216712) (lf 8523341871) (lf 8523341871)) (lf 7986913395) (lf 92369916493864))) (node (node (node (lf 1006706695) (lf 810734797835190288) (lf 1006706695) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 819749698503360556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135043605) (lf 1130522266074546232) (lf 64327135043605) (lf 64327135043605)) (lf 3277077)) (node (node (lf 25840603766799) (lf 756688306724732952) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973625493) (lf 819754094670823476) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810643) (lf 82472767504396) (lf 1810643) (lf 1810643)) (lf 3342663)) (node (node (lf 118208171548823) (lf 7084333436405832597532) (lf 118208171548823) (lf 118208171548823)) (node (lf 833265998702641304) (lf 622664) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 7315693637) (lf 13288456262) (lf 7315693637) (lf 7315693637)) (lf 13087014928)) (node (node (lf 86441664369572064459407374) (lf 10603790366) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441222253865320508) (lf 972862741059141644) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 1103514964915290292) (lf 963865988708352046))) (node (node (node (lf 13355835527) (lf 954857684640038928) (lf 13355835527) (lf 13355835527)) (node (lf 11611234445) (lf 954857687324721196) (lf 11611234445) (lf 11611234445)) (node (lf 9003002018649834291348) (lf 138001997692998) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3473695)) (node (node (lf 10134659219) (lf 810731504132325400) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 117659824472116) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820701) (lf 101164599672846) (lf 6241820701) (lf 6241820701)) (lf 3514795)) (node (node (lf 48929945346057) (lf 9371810766343270563868) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564827) (lf 1144030862041055308) (lf 1564827) (lf 1564827)) (node (lf 7986798663) (lf 6789149506826970382372) (lf 7986798663) (lf 7986798663)) (lf 819744752848519196)) (node (node (lf 88255274378863047984037892) (lf 10604216350) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 1130494775867523092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1112522164304265398) (lf 105561438289955))))) (node (node (node (node (node (lf 286725) (lf 13087244360) (lf 286725) (lf 286725)) (node (lf 99517145063557) (lf 774711499716657192) (lf 99517145063557) (lf 99517145063557)) (node (lf 125357547602052) (lf 137998642249748) (lf 125357547602052) (lf 125357547602052)) (lf 2089211)) (node (node (lf 13745036271623) (lf 95662612267024) (lf 13745036271623) (lf 13745036271623)) (node (lf 1433647) (lf 11543511084) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 138003205701720) (lf 65426780905495) (lf 65426780905495)) (lf 3227941)) (node (node (lf 15944596496403) (lf 864774697781821464) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407855654) (lf 139650057355316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832795804) (lf 9530507278) (lf 14832795804) (lf 14832795804)) (lf 3260771)) (node (node (lf 48932092846089) (lf 85768350040092) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227824150015983770) (lf 786508) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15503777959) (lf 9002839861568947552294) (lf 15503777959) (lf 15503777959)) (lf 10469531676))) (node (node (node (lf 1335435) (lf 1015875) (lf 1335435) (lf 1335435)) (node (lf 8486322024707362447522) (lf 963862685005971496) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745221) (lf 13154607172) (lf 57730333745221) (lf 57730333745221)) (lf 1148555360443547838)) (node (node (lf 756688309476966532) (lf 105561438289936) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1581231) (lf 864786790799114286) (lf 1581231) (lf 1581231)) (node (lf 1777753) (lf 78074452492296) (lf 1777753) (lf 1777753)) (lf 3424565)) (node (node (lf 117108525703317) (lf 9371909843336049639448) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925142) (lf 1144014369366736950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450695256) (lf 108862657576996) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3309935)) (node (node (lf 972878684850667668) (lf 1144000075715805212) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12684992669) (lf 1144031961553010774) (lf 12684992669) (lf 12684992669)) (lf 68726792429613) (lf 1144003926154002462))) (node (node (node (lf 10000343173) (lf 83571205406736) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335525) (lf 95669054717996) (lf 101716168335525) (lf 101716168335525)) (node (lf 1728595) (lf 1130504672680280102) (lf 1728595) (lf 1728595)) (lf 3547567)) (node (node (lf 42334217805837) (lf 139646433460240) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987412517) (lf 9371900848231422787630) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311374647448) (lf 6789140484234552836104) (lf 119311374647448) (lf 119311374647448)) (lf 3506497)) (node (node (lf 47830836371463) (lf 9371657643955939688476) (lf 47830836371463) (lf 47830836371463)) (node (lf 101717107974313) (lf 954868682440998976) (lf 101717107974313) (lf 101717107974313)) (node (lf 1990891) (lf 135252279214136) (lf 1990891) (lf 1990891)) (lf 3473789)) (node (node (lf 121506572181645) (lf 783713204902936606) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114341567) (lf 137997836943368) (lf 17114341567) (lf 17114341567)) (lf 2007157) (lf 11543085091))) (node (node (node (lf 2617368583) (lf 10603446288) (lf 2617368583) (lf 2617368583)) (node (lf 15772016811) (lf 9371810775139363586092) (lf 15772016811) (lf 15772016811)) (node (lf 134705007239381) (lf 1130538758749208632) (lf 134705007239381) (lf 134705007239381)) (lf 3408153)) (node (node (lf 10671480967) (lf 94568200896536) (lf 10671480967) (lf 10671480967)) (node (lf 6936804533563976614036) (lf 864790092823658548) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1826971) (lf 108861046964236) (lf 1826971) (lf 1826971)) (lf 3424597)) (node (node (lf 100615985488007) (lf 810733699934355484) (lf 100615985488007) (lf 100615985488007)) (node (lf 499755) (lf 116556554731592) (lf 499755) (lf 499755)) (node (lf 16443547845) (lf 135254426697816) (lf 16443547845) (lf 16443547845)) (lf 13087244304)) (node (node (lf 8191210140077751713934) (lf 10603823134) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115624304824) (lf 137998105575436) (lf 106115624304824) (lf 106115624304824)) (lf 69826975031351) (lf 1144009973803499566)))) (node (node (node (node (lf 286739) (lf 1597516) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 810740296735686696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736542807803314182) (lf 1130494776001740822) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 114852675792889672658288700)) (node (node (lf 40133852274697) (lf 1144009971319816208) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142112669538808283150) (lf 139649520484396) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135804250415303) (lf 16845209704) (lf 135804250415303) (lf 135804250415303)) (lf 3162407)) (node (node (lf 46732801155093) (lf 83569326751768) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730988573316399126) (lf 864791190456238134) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510338079) (lf 107762072190996) (lf 6510338079) (lf 6510338079)) (lf 3211625)) (node (node (lf 84122774184073) (lf 954848889352650780) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575901) (lf 17046683724) (lf 4362575901) (lf 4362575901)) (node (lf 1621353597059760168) (lf 9002983986652628320312) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 774708756708950046))) (node (node (node (lf 1089541) (lf 17046683715) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 1144006672785145896) (lf 1384489) (lf 1384489)) (node (lf 12175328511995280900106) (lf 2056300) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 70926889394241)) (node (node (lf 2885787659) (lf 139646433034256) (lf 2885787659) (lf 2885787659)) (node (lf 1581225) (lf 864786794288775214) (lf 1581225) (lf 1581225)) (node (lf 53332287348809) (lf 90169080578056) (lf 53332287348809) (lf 53332287348809)) (lf 3178809)) (node (node (lf 99516339626117) (lf 10201563160) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772813353) (lf 105558217130048) (lf 31339772813353) (lf 31339772813353)) (node (lf 843877) (lf 11006902308) (lf 843877) (lf 843877)) (lf 3228023)) (node (node (lf 237595) (lf 92369580261406) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 17046683772) (lf 4362592303) (lf 4362592303)) (lf 69826438291503) (lf 819747502097350696))) (node (node (node (lf 11074117765) (lf 810733698323546128) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335497) (lf 810742499248603180) (lf 101716168335497) (lf 101716168335497)) (node (lf 14295916691) (lf 137999850209318) (lf 14295916691) (lf 14295916691)) (lf 3326217)) (node (node (lf 85771370446980) (lf 6641539518842936737816) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325524299813) (lf 9371909855430677545006) (lf 64325524299813) (lf 64325524299813)) (node (lf 761939) (lf 747672311913824264) (lf 761939) (lf 761939)) (lf 3195205)) (node (node (lf 84023517546408279848181778) (lf 774704902915325980) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 106115288703145) (lf 12885688384) (lf 106115288703145) (lf 106115288703145)) (node (lf 8929278100447367282850) (lf 13154189380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3383707)) (node (node (lf 990895282651873420) (lf 819741998432305182) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 1130538755527983112) (lf 12819226783) (lf 12819226783)) (lf 68727329169461) (lf 94566321848355))) (node (node (node (lf 4765048839) (lf 819747494782369808) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 94564443062316) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704738771093) (lf 138001863475268) (lf 134704738771093) (lf 134704738771093)) (lf 3391773)) (node (node (lf 9346855575561) (lf 783709904489005080) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857884217955877012) (lf 1144013269854912564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956932425629850) (lf 9396142092) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391835)) (node (node (lf 7896026202252887867526) (lf 819740900531290140) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558540946620442) (lf 8322285640) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7449944167) (lf 16509747308) (lf 7449944167) (lf 7449944167)) (lf 10939990040)) (node (node (lf 417827) (lf 963857188119035934) (lf 417827) (lf 417827)) (node (lf 680003) (lf 1130494775464869902) (lf 680003) (lf 680003)) (lf 140204310421687) (lf 13087703092)))) (node (node (node (node (lf 1204357) (lf 14227767363) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 819747495990444072) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 1130522263792844822) (lf 14430036103) (lf 14430036103)) (lf 70927023792239)) (node (node (lf 79791760605864921497911300) (lf 864791188308672528) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452175) (lf 98967723868206) (lf 11745452175) (lf 11745452175)) (node (lf 135804653068487) (lf 138005084799084) (lf 135804653068487) (lf 135804653068487)) (lf 3309863)) (node (node (lf 83418980840614172431630340) (lf 10201169944) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 12214403126) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 9933160468) (lf 1827031) (lf 1827031)) (lf 3178861)) (node (node (lf 119307280507017) (lf 963856088607408156) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107765) (lf 14227865684) (lf 8389107765) (lf 8389107765)) (node (lf 1621353596925313064) (lf 107760730308676) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 864780749256523806))) (node (node (node (lf 4630585349) (lf 711652306021711888) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 11275075624) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249052438445024641036) (lf 16509747227) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3219847)) (node (node (lf 7453250302387237781643) (lf 139646433067024) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 954858784151928878) (lf 12282405043) (lf 12282405043)) (node (lf 53332287332377) (lf 108860778528776) (lf 53332287332377) (lf 53332287332377)) (lf 3391803)) (node (node (lf 7822230220957885309074) (lf 6641539521041959993372) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772715033) (lf 1144019866924679232) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892581) (lf 118758396592166) (lf 1892581) (lf 1892581)) (lf 3342711)) (node (node (lf 1269907) (lf 774706003769131038) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 1130485978969063432) (lf 4228309023) (lf 4228309023)) (lf 1648386740300103726) (lf 92369916100648))) (node (node (node (lf 13221798021) (lf 1144000075715018768) (lf 13221798021) (lf 13221798021)) (node (lf 12416524425) (lf 7822239236948668891180) (lf 12416524425) (lf 12416524425)) (node (lf 64327403610181) (lf 1130538757541249062) (lf 64327403610181) (lf 64327403610181)) (lf 3522833)) (node (node (lf 1171471) (lf 711652312329994264) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 11677958190) (lf 103916265447589) (lf 103916265447589)) (node (lf 778267) (lf 972852294893371400) (lf 778267) (lf 778267)) (lf 3211591)) (node (node (lf 118207768879251) (lf 774704906136551452) (lf 118207768879251) (lf 118207768879251)) (node (lf 7084382990303170461848) (lf 139650862661696) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 7047258181) (lf 118760544075846) (lf 7047258181) (lf 7047258181)) (lf 107212852920336)) (node (node (lf 10551960965571011592206) (lf 105563719991326) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 16845471756) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 134706416615604) (lf 864786796906020910))) (node (node (node (lf 13355786375) (lf 783720896249823248) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238057828838834188) (lf 7896161321232462676012) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9003002018649834406036) (lf 1130538759554515012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3359007)) (node (node (lf 149534722342920) (lf 810731500911099928) (lf 149534722342920) (lf 149534722342920)) (node (lf 31339772698647) (lf 954862083492184116) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389402717) (lf 82472901722126) (lf 8389402717) (lf 8389402717)) (lf 3440993)) (node (node (lf 31337759301653) (lf 864776896805077020) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056381) (lf 139646433460296) (lf 2056381) (lf 2056381)) (node (lf 7986864231) (lf 135256305746036) (lf 7986864231) (lf 7986864231)) (lf 734173611149213724)) (node (node (lf 1466531) (lf 10603986974) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 1130537656418992142) (lf 1728707) (lf 1728707)) (lf 1144050111280365782) (lf 12886237248)))) (node (node (node (node (lf 1204359) (lf 1335392) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 864783492264230952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 1130538756467507222) (lf 40136939708425) (lf 40136939708425)) (lf 140204511772894)) (node (node (lf 92919001325701) (lf 100063880069136) (lf 92919001325701) (lf 92919001325701)) (node (lf 11745468585) (lf 819750796135940142) (lf 11745468585) (lf 11745468585)) (node (lf 9076798002144061571222) (lf 1130538762775740532) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391789)) (node (node (lf 99516339626131) (lf 116558433779736) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642742935) (lf 116560447045686) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826975) (lf 135249997512726) (lf 1826975) (lf 1826975)) (lf 3162479)) (node (node (lf 119309428007061) (lf 85770229252124) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559221) (lf 14362083414) (lf 12953559221) (lf 12953559221)) (node (lf 137454725709994) (lf 1098997064925085784) (lf 137454725709994) (lf 137454725709994)) (lf 10940039198))) (node (node (node (lf 2483200005) (lf 819738698689216528) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 139649252048936) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663119) (lf 1048603) (lf 1663119) (lf 1663119)) (lf 3350935)) (node (node (lf 24740957921293) (lf 786448) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929043885775664726162) (lf 1144009971320061998) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441764505) (lf 9127706632) (lf 119311441764505) (lf 119311441764505)) (lf 3375425)) (node (node (lf 30238650343447) (lf 7895918118056491204636) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953443865) (lf 12885524544) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925351) (lf 108863999754296) (lf 1925351) (lf 1925351)) (lf 3375485)) (node (node (lf 10478164998020038606868) (lf 6715398556030482104350) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341855) (lf 1130504670667014152) (lf 8523341855) (lf 8523341855)) (lf 16577896691) (lf 1144006675268616232))) (node (node (node (lf 1543577607) (lf 819741997224149008) (lf 1543577607) (lf 1543577607)) (node (lf 11745468587) (lf 7822284272944942678060) (lf 11745468587) (lf 11745468587)) (node (lf 102762974726248130400632852) (lf 138001058168888) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3162391)) (node (node (lf 25840603750411) (lf 92369177608216) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702591025317) (lf 100067638165556) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810635) (lf 90169349013516) (lf 1810635) (lf 1810635)) (lf 3162443)) (node (node (lf 118207768879239) (lf 7895990175650529263644) (lf 118207768879239) (lf 118207768879239)) (node (lf 864792845495894168) (lf 8322121800) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 7315693605) (lf 135253218738246) (lf 7315693605) (lf 7315693605)) (lf 286736)) (node (node (lf 855771350710796430) (lf 86869740683294) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441222253865320504) (lf 1130522263121756172) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 134705476960436) (lf 95668451147822))) (node (node (node (lf 11208417415) (lf 11543085072) (lf 11208417415) (lf 11208417415)) (node (lf 12684992677) (lf 9371900847131911159852) (lf 12684992677) (lf 12684992677)) (node (lf 1761367) (lf 1130537660177088582) (lf 1761367) (lf 1761367)) (lf 3490079)) (node (node (lf 14161191059) (lf 819738701508034584) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 9371909858729212428340) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369933) (lf 108861181181966) (lf 8389369933) (lf 8389369933)) (lf 3539297)) (node (node (lf 48932092846103) (lf 10469572636) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056383) (lf 117654187327564) (lf 2056383) (lf 2056383)) (node (lf 7986798631) (lf 747687705076613156) (lf 7986798631) (lf 7986798631)) (lf 107212853280796)) (node (node (lf 88255274414891845003001860) (lf 139648580960286) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 1130504671472320532) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1144050110474928310) (lf 107215269625920))))) (node (node (node (node (node (lf 155655) (lf 622627) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 774711501327269928) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276495052932) (lf 1130537656821645332) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2056435)) (node (node (lf 22541129293831) (lf 954858784151683088) (lf 22541129293831) (lf 22541129293831)) (node (lf 61026049810471) (lf 94566322274348) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038939215151126) (lf 1130537661385048152) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260709)) (node (node (lf 29139004465171) (lf 105563317338136) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 864791188845625398) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 828740405352136718) (lf 1826911) (lf 1826911)) (lf 3309923)) (node (node (lf 10330428896601853558792) (lf 10469605404) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548349) (lf 8322285644) (lf 1548349) (lf 1548349)) (node (lf 135255433986214) (lf 828753599491670054) (lf 135255433986214) (lf 135255433986214)) (lf 13087506460))) (node (node (node (lf 1597579) (lf 1597564) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 92365419773992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166948361) (lf 13288824902) (lf 48933166948361) (lf 48933166948361)) (lf 70927023841377)) (node (node (lf 92369178402950) (lf 1144019866924613648) (lf 92369178402950) (lf 92369178402950)) (node (lf 12953428137) (lf 7822284274044454305838) (lf 12953428137) (lf 12953428137)) (node (lf 53332287348821) (lf 81372987424776) (lf 53332287348821) (lf 53332287348821)) (lf 3359031)) (node (node (lf 99516071190661) (lf 10201333784) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 12214829110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585337444088922204) (lf 118758262374436) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3482023)) (node (node (lf 7969822186296669536392) (lf 6715371534432717832222) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864795044384964764) (lf 1015904) (lf 864795044384964764) (lf 864795044384964764)) (lf 68726792233005) (lf 1144021518340046878))) (node (node (node (lf 11074084997) (lf 1143997876691730448) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 9371729710346070769708) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839167571) (lf 1130511269750145062) (lf 5839167571) (lf 5839167571)) (lf 3178761)) (node (node (lf 95118293049483) (lf 6420169582758764707864) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339638464533) (lf 963865984212058158) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564376728) (lf 738665112659066888) (lf 14564376728) (lf 14564376728)) (lf 3522881)) (node (node (lf 47832447049751) (lf 756690505747988508) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107974297) (lf 9371900858127027437632) (lf 101717107974297) (lf 101717107974297)) (node (lf 1925283) (lf 12349079608) (lf 1925283) (lf 1925283)) (lf 3506557)) (node (node (lf 846763051944411276) (lf 9371729702649489375262) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 137997836976136) (lf 12819292335) (lf 12819292335)) (lf 68727329415253) (lf 11544059948))) (node (node (node (lf 4764852231) (lf 86869740339216) (lf 4764852231) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 11543314476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510599237781) (lf 138001058365496) (lf 121510599237781) (lf 121510599237781)) (lf 3473689)) (node (node (lf 11745222791) (lf 783709903146827800) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759972) (lf 98962489540660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728715) (lf 118756651761676) (lf 1728715) (lf 1728715)) (lf 3424599)) (node (node (lf 118208171532423) (lf 810733701276532764) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 1144030862041055304) (lf 516147) (lf 516147)) (node (lf 16443547813) (lf 14496563288) (lf 16443547813) (lf 16443547813)) (lf 139646432993296)) (node (node (lf 303139) (lf 1144001175227039774) (lf 303139) (lf 303139)) (node (lf 565315) (lf 1130485979371716622) (lf 565315) (lf 565315)) (lf 13798732086116386390070) (lf 819754099167117364)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087244364) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 810740297004122152) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 1130504671606538262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 114852675792889672121417788)) (node (node (lf 40134926016521) (lf 819754091852234768) (lf 40134926016521) (lf 40134926016521)) (node (lf 11142328850567594852390) (lf 1144008871808827436) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311441649815) (lf 16845226088) (lf 119311441649815) (lf 119311441649815)) (lf 3211559)) (node (node (lf 29139004465157) (lf 10201137176) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957927) (lf 105565330604086) (lf 101717107957927) (lf 101717107957927)) (node (lf 8523604055) (lf 118757188632596) (lf 8523604055) (lf 8523604055)) (lf 3260777)) (node (node (lf 101715094462613) (lf 116558702215196) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389140541) (lf 139646433460300) (lf 8389140541) (lf 8389140541)) (node (lf 13282128667113555558440) (lf 101163660591160) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 783715955963707422))) (node (node (node (lf 872488965) (lf 17047249022) (lf 872488965) (lf 872488965)) (node (lf 31338833174565) (lf 92365419806760) (lf 31338833174565) (lf 31338833174565)) (node (lf 1925323) (lf 2056302) (lf 1925323) (lf 1925323)) (lf 3162371)) (node (node (lf 9597722763) (lf 116553870311440) (lf 9597722763) (lf 9597722763)) (node (lf 105564794618024) (lf 9371810776238875213870) (lf 105564794618024) (lf 105564794618024)) (node (lf 53332287348761) (lf 91268592222216) (lf 53332287348761) (lf 53332287348761)) (lf 3211577)) (node (node (lf 117108525670533) (lf 139648178307096) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813337) (lf 105559559307328) (lf 31339772813337) (lf 31339772813337)) (node (lf 942181) (lf 101166210285606) (lf 942181) (lf 942181)) (lf 3252619)) (node (node (lf 253979) (lf 6420241643651337650206) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 1130480481410842632) (lf 4362592287) (lf 4362592287)) (lf 1648386740300103782) (lf 92363808899107))) (node (node (node (lf 13221601413) (lf 819740897712504848) (lf 13221601413) (lf 13221601413)) (node (lf 12416524453) (lf 9371756731943835041836) (lf 12416524453) (lf 12416524453)) (node (lf 16309215443) (lf 137999850242086) (lf 16309215443) (lf 16309215443)) (lf 3375377)) (node (node (lf 94567463469188) (lf 711652309108768792) (lf 94567463469188) (lf 94567463469188)) (node (lf 64324987297813) (lf 11677728814) (lf 64324987297813) (lf 64324987297813)) (node (lf 778323) (lf 7969822176946659196936) (lf 778323) (lf 778323)) (lf 3293509)) (node (node (lf 84023517546404981246148614) (lf 7895981168451274506268) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288703129) (lf 105561438552128) (lf 106115288703129) (lf 106115288703129)) (node (lf 1876069) (lf 134153572876356) (lf 1876069) (lf 1876069)) (lf 3408255)) (node (node (lf 8117414155484147122316) (lf 100066161770526) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325167) (lf 137997837139976) (lf 17114325167) (lf 17114325167)) (lf 13724936101522781798484) (lf 107213927448620))) (node (node (node (lf 9597689991) (lf 92365419511824) (lf 9597689991) (lf 9597689991)) (node (lf 11068316684945203691532) (lf 11543347244) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 134704470204565) (lf 138001863508036) (lf 134704470204565) (lf 134704470204565)) (lf 3440925)) (node (node (lf 1224988445433233416) (lf 95667712540696) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002857885867424645268) (lf 98962489573428) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810525) (lf 134149814779916) (lf 1810525) (lf 1810525)) (lf 3318163)) (node (node (lf 7896026205551422750854) (lf 100066027552796) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 139646433230920) (lf 1564861) (lf 1564861)) (node (lf 7986815079) (lf 1048684) (lf 7986815079) (lf 7986815079)) (lf 10201096216)) (node (node (lf 1351843) (lf 117658348077086) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 1130511268139532302) (lf 1614019) (lf 1614019)) (lf 140204310323415) (lf 1144013272338382900)))) (node (node (node (node (lf 1335429) (lf 14228676692) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 819747497601056808) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 137998776467478) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 115457138711704186634616894)) (node (node (lf 79791760605869319544422404) (lf 954863182198259728) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12819226791) (lf 810743598760230958) (lf 12819226791) (lf 12819226791)) (node (lf 135804116066455) (lf 138005084799086) (lf 135804116066455) (lf 135804116066455)) (lf 3326247)) (node (node (lf 86321931657363) (lf 83571205832728) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669479) (lf 100062001201206) (lf 135802102669479) (lf 135802102669479)) (node (lf 17114587351) (lf 9002983966861419020308) (lf 17114587351) (lf 17114587351)) (lf 3195245)) (node (node (lf 119309428007063) (lf 117658213859356) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094009373) (lf 14228095060) (lf 4094009373) (lf 4094009373)) (node (lf 7449976939) (lf 1098986069808808004) (lf 7449976939) (lf 7449976939)) (lf 89620801454110))) (node (node (node (lf 1409392645) (lf 774702701744422928) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999399) (lf 92367299018792) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124504285601153036) (lf 16510050422) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3260675)) (node (node (lf 1155085) (lf 14227767312) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 95663954690094) (lf 12148170899) (lf 12148170899)) (node (lf 48933972287513) (lf 118756383326216) (lf 48933972287513) (lf 48933972287513)) (lf 3473723)) (node (node (lf 7822230218758660702340) (lf 6715326497336932417564) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953542185) (lf 954868679756578880) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990885) (lf 135251071254566) (lf 1990885) (lf 1990885)) (lf 3449251)) (node (node (lf 1269899) (lf 94568603549726) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 10402988040) (lf 8523341879) (lf 8523341879)) (lf 1648386740300070958) (lf 11275624488))) (node (node (node (lf 7231862348606289805445) (lf 774706000279355408) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 828755251310133384) (lf 819749696624312364) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933972254741) (lf 1130511270958104632) (lf 48933972254741) (lf 48933972254741)) (lf 3178773)) (node (node (lf 17043571204107) (lf 9371657641756916432920) (lf 17043571204107) (lf 17043571204107)) (node (lf 103916265447573) (lf 139649654702126) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825608356753915930) (lf 81373255860236) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3260743)) (node (node (lf 87421443301511) (lf 9371720694350722990108) (lf 87421443301511) (lf 87421443301511)) (node (lf 864792845495992488) (lf 1144019866925105216) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 7047258149) (lf 13288407110) (lf 7047258149) (lf 7047258149)) (lf 94560953065488)) (node (node (lf 10551960982613777399830) (lf 864777998195752990) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806492703664705601592) (lf 1130494775330652172) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 134706416484532) (lf 95668450951214))) (node (node (node (lf 10134610055) (lf 819749693805658128) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865973856010252) (lf 954857685445673004) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 9002984002601856041108) (lf 138001863671876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3408159)) (node (node (lf 149534722326536) (lf 810731502253277208) (lf 149534722326536) (lf 149534722326536)) (node (lf 65424767508519) (lf 116560312827956) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321693) (lf 90169483231246) (lf 6510321693) (lf 6510321693)) (lf 3473761)) (node (node (lf 48929945346069) (lf 105563585773596) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564851) (lf 14227767372) (lf 1564851) (lf 1564851)) (node (lf 7449927751) (lf 16375611508) (lf 7449927751) (lf 7449927751)) (lf 756694358065217564)) (node (node (lf 1351717) (lf 86869740879902) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1130538755930636302) (lf 46734412161093) (lf 46734412161093)) (lf 1144050111280365750) (lf 12885450816)))) (node (node (node (node (lf 1335431) (lf 786499) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 864783493874843688) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 16845668388) (lf 57730333745223) (lf 57730333745223)) (lf 140204511772862)) (node (node (lf 756688309476966532) (lf 1144014369366392848) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12953444525) (lf 100067235512366) (lf 12953444525) (lf 12953444525)) (node (lf 9076770979996205891734) (lf 138005084897396) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457325)) (node (node (lf 117108525670547) (lf 954846692208443416) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 963870382258569270) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587295) (lf 10067378198) (lf 17114587295) (lf 17114587295)) (lf 3211631)) (node (node (lf 119309428007049) (lf 1144000075715575836) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559197) (lf 1144031961552781398) (lf 12953559197) (lf 12953559197)) (node (lf 68726792478797) (lf 134149009473640) (lf 68726792478797) (lf 68726792478797)) (lf 10603749406))) (node (node (node (lf 4630683653) (lf 83567984181264) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 1144006672785571880) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630351) (lf 1269888) (lf 1630351) (lf 1630351)) (lf 3416479)) (node (node (lf 42333143965709) (lf 139646433230864) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482805) (lf 954858784957300782) (lf 1482805) (lf 1482805)) (node (lf 14564376788) (lf 135249057988616) (lf 14564376788) (lf 14564376788)) (lf 3408193)) (node (node (lf 47830836387863) (lf 711654509474201628) (lf 47830836387863) (lf 47830836387863)) (node (lf 94298575369917379513745432) (lf 105561438388288) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1990887) (lf 118759604551736) (lf 1990887) (lf 1990887)) (lf 3391869)) (node (node (lf 10478164998020038606860) (lf 783713201681711134) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575607) (lf 1130511267736879112) (lf 12953575607) (lf 12953575607)) (lf 16577880275) (lf 783720904101576748))) (node (node (node (lf 2617319431) (lf 864777994168942608) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 864785692898099244) (lf 11611234443) (lf 11611234443)) (node (lf 134704738771155) (lf 138001058201656) (lf 134704738771155) (lf 134704738771155)) (lf 3211543)) (node (node (lf 25840603750407) (lf 6641602569237720039448) (lf 25840603750407) (lf 25840603750407)) (node (lf 103915996881045) (lf 864790089602433076) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 91268860657676) (lf 2056413) (lf 2056413)) (lf 3293515)) (node (node (lf 118209782161559) (lf 783712103512260636) (lf 118209782161559) (lf 118209782161559)) (node (lf 864792845361676440) (lf 139646433067080) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 7852564549) (lf 13288603718) (lf 7852564549) (lf 7852564549)) (lf 1335312)) (node (node (lf 999886538786652302) (lf 954849988058906654) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441222253865304120) (lf 137998105378828) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 2023543) (lf 11678277678))) (node (node (node (lf 13355901063) (lf 94566321848336) (lf 13355901063) (lf 13355901063)) (node (lf 11611185293) (lf 963864884700430380) (lf 11611185293) (lf 11611185293)) (node (lf 65426915254343) (lf 1130538759688732742) (lf 65426915254343) (lf 65426915254343)) (lf 3522847)) (node (node (lf 12013723795) (lf 100065759117336) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258007) (lf 12080382004) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241755165) (lf 9530343438) (lf 6241755165) (lf 6241755165)) (lf 3162467)) (node (node (lf 31337759285257) (lf 85770229055516) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466539) (lf 14362001484) (lf 1466539) (lf 1466539)) (node (lf 6912794663) (lf 828752498369429540) (lf 6912794663) (lf 6912794663)) (lf 954870333855924252)) (node (node (lf 88255274414894044026257412) (lf 1144001175227432990) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 1130511268542185492) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9372058511608756486326) (lf 1144021520621748288))))))
set_option maxRecDepth 524288 in
private def p23498 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x124e24984ec9d0315dc2064e7f80c239ca73ec73b0e0214ca399c6ef0e6539ee0f882289c4b1b5470f409b83d2017c04cc57d1c49000604c8001013539e61f3803507f9380e0c78e02880f0fbc2034e778cda19da70dce1b0d99128601a84a0880f014c2034e7583d215fc10e4e7387d215ec23f840e9ce3067c12a80a69ca70f4428f81e085030bd416580d31ca509ee140827b070939b636c8e6d0b1518c631886ca9cdf39ac2c84e6d8dde1c42735ce0f0e1512861f3855f08aa0ff224fc49f09c21282734c4bd1ccf112c24e4e6588ae0ff270ac56508d238526dcc3ef1b71000e02e814f0006025a731c3011ca5398617786d69cbf15ec242840e9cbb38fc0308711012e192e377864a9cb7065403880a49cb3160403a84169caf010c2fe4e0983ce3822729c1e91ca539560f482f7046e087470c85929ca715cc034821c8cc307a407c817505ea08741b8c14f0d260bbe391866085d70bbc1b882ea9ca306bc301850b077a185c33e81d69bc302046f04e4f82b6146424e4e4d824a140c23a4ae58a361872526c3cf1bcd29265268ae507322922526c38f07120e2c5264d0f9a1e342c0c08d3e9a1f05fc0c28d0e9c9735dc69682cf1a2939260f7804d0419391e1d7850d1c0d391647c833d15c5177607d81328baf177429b85d69c87180427e80c11bf6169c1398e418e8a1a7e393869e9c7f15c42c84e3d8ad2084a71dc5bd0ba938e6070802a84570f241e6822a9c6f0f1c190498581822612389c6bb0e2538d603685911c6718c438541fb83ce00e413681fa9c6303ec09b4e2f815e03aa716c51509d917f605780ce8bf317e429f85fc823f047c71647378b0608aa355c7370d5538b628183dc83c70f340f14e2b8bee17d418f849a9c530c6424d41cd83620732713c0af01991ca639d872884bf07cc12f802a9c4b0bdc10e4e238c8e18c631886d30819388600f854c9c3f15fc206c3e9081938761f4806d081d1a0e3418e1b8e76192270ccdb70e15385e36987390c8d1b9639b86e49c2b0fbc02484068b7f153430385bf09d9384e1b686bd0e9a1aca39fc3ad07ad18fe39f863f0de614921fdc3e707f538463408e0f8e721b4a706c1e703f5382e03880a09c130b1c2ab803d03f91ab62aa84250b211a360f4806905ea086c069c3410d1a1ce435640d18a3e0f44311401381a2004c0694dbb879236ea703cd330a49188630285170be61882700c1af076a04f40eb4dfd875a381a6fdc3990b4e183a6fcc38f09ea356e2848d598a4e34ce1ed8d1b8df21bec36241e18366078267ec3c50c45094e24386410cf104e621786090a36188c1bc859c826b04d400a8138815307bc023856705ba094c10840a7815200440534cf580e2029a33fc053080518d621f849a8c67003c31a86328c4b02c406744418a4e186418ec74b0de1021e1e78dfe8013017402f806100b60224043867f19fa346c6998059053207c46148cf50ad6160c6ae8d5b0012088c18e84410c4a357c30a8a2c9a4b155c0fd40099aae002400082431bf933d602c8d5703e2002400082270456090c18f8d251aba155c2b78d588cff017402d867f087e33d233fc0850112017c02d867f1bf60fc402c85851bca105c0af890e8cff37e404380850112017c02d8dfb0b0a07c41f88059082e19fc70082288cff088458a400b8016000433f4e07871e0f6a357c68b0d5d38161ef89870182254a701c0fb02d938060af88d89bff181431246b18e461ac26fccdf905e2021c044805f00c2016c02c8009000233f4699829903e208ac111856b0486355c6fecd250aae35662c8870d0c6a1a0c0fd826d1ab137e602f805b1bf237ee21f8cf89bf301641788de503e21614151822888130fbc2044df79216164232cc73b0cb11c7639c871c92171a2c38646cf8ad20154202468b8e761a0a31ec457121506de31e868a816b06dc05a4293852e0a4c1c2467f8aaa16446ee83fc8ceb1b3c33a46458cfe149c32286fc9bdb37b433a4df58c0a08ac2c186249be7160c1144df183e208aa6f7c3a5039537b63a686f09bd704bc08f802a8253046c094802a8397140c0e54de98dce149a0f1c51d036603a40f14de78c0a146c3114de583e21614115465b8e46196a38cc72f0e31378e39d86cc9bc316141144ddf8cda1bca34ec7410d391b9e6d886f28d9f1d3439e46418c821b9a352c6cf0dde1a22337c6a50e6e19ba30fc6050c3d3776366873b0e192a961d883bb1549376e29a85f69bb3190c3a3436386c60c1a6ebc32706fe0a6a6eac1f303ea0e126dec6011b79374e1198d2a9ba31afc336c7410cd9373e6e183d69b9b0fcc1fa84ec9b97111c2434dc7856a371a6e4c38f071a25fa6e3c25d07420e126e2c1ad0a0206f26e1cdb10d7d37061d18dbf82460f7254cc3ad07562a626dec5010c1936ee0d9815903c136e62b284069b6f1ce434646c78c8a1b1a37fc6310dfe14ca351c7270d451a863a686a09b6b03ec0154db38366078a6d8c7410e7d36be35e8dad8e9a19d233ec7510df619f23a5c74d0e9536ae3a5874d0d7936a61d68673871a06b41ed80bd0d8a06fc321c6430ce5369e0d680bd037e36960798da38cda1d0432843df87be29bc05f887c87bf02f406288b0839706c409281ca87bb06c40e5436187be0d841ee4da1835a13dc1c681bc8a5706bc28683af03ad14a629584cb0a51) (q (ReplayFast.packedGroup 6 0x32ae6908ccb00d232aa690c05d00be01846904e1780be10842bf80971c2e103a6dac047041d1abe2da82c90d5d002603b8db48003025c00480009ccb116c7324efb8ad23a2a77cc5730b213bde026820e9d4f158c7534ecb8ad201547654ef580fa0c5473d4ef380a2159c17182109de3118c777c04f08053bb6018817f0e713b8e2b48ee29dd700d404b4095805e016c04a4ee981f60b6c09b4ee7891e369a772c24f05ba0842771c05508113b8621d848b8916122427646a985161aa276fc46b0cfd36e60298db88b6f0b6c10845b585923b7a298c5b50a6216da76fc56103f93b7615a83248d5f1abc1a043138af2086a114cedd045214d4108820f05a609e414983850626088a76ec27d05aa083276dc585044d3b6613c83848127016c73f8e1701253b5e03980a49c1706547054ed5807e0b1c0fe4ed380d20bd474e4ed18ace084275cceb90e193b3e15a83c706493b360aa81009c5b112c7164ecb9cf6089c1088dc7041d3b262b482109d8f15a41074ec584fe083a761c1771d831cd424084ba8c6703e405580370c653afe0388193013d18ce1f486330e693af6023820c9bef33f42ab8df69d7701cc125809e9d731a2c0fe4eb78a3a078275ac5570b213ace2b98e2a9d4f01041fe81fd08a63a9a354c5730472086a183c6370d520c1a233c8bb117a129c45b446188ce118239ac06b0e691a6634f86989d63149435b86f29d570ad41724ea58bd21b8c387426584ca153274dcddd0b1537d61e18df486230c440b64e8d80d23a32749ce0f1c1139be2b8840d0aaa39ba747c51f1b653a062aa821c9ccb157c1fe4e5f873e0f7272ec3c303b918c61e481dc8b2b0adc08045938ae218c2296c5950a5a164a6dcc46f1b71395628f81e49baf0f1c6eb4e438a3a077a715c5550b1d386617885fe9bf714741e88db29bf3196c007416b82d605b41e48df58a3a36ca6d3c585082d34960bb8e8e8e9b160c7154229849208a23a0c5731ca91ce62118e5c8e6318b46fc4727872e369a391c5731c311c260d98ea48e0f017c74d437180da0dc2382c3991c851c0e0f88df48df7010c75546f987d2397a377c06d1d251bb60f38d248dd718046fd41bd835a06f20e9c1af03a507660d781d88c23180430841ff83ce07fa0fec1e703f906fe0d681be838306b40e041bb835a06ea1fcc3e707f10ffe1f383fe83b706bc0ed41d7835e075a0eac1af03a9087e0f4821e881f0fa4207421b83d2086a30dc6030c35185e30186168c1b1804306441187d21042307c6010c1d186630186188d93109473246558d92195235dc6fb0df119a637d866884b71aec12d463b8d7618ea35ac6ef0d6918e637786388db31bbc36c46e18e4e1b82329c7270ca51ade3a086b68c6f1d0431b44d78e9a135a353c74d0d4d1b8e391873088931ce4224442d8e7210b2317c7390c5d14ce38485328dbf1c1c29946dd8e0a14ca35cc7030a65135e37584d68d6f1bb426b44498dc61122216c6dd08591ad636f842c86db1ae41b646998d6e0db231bc6b506d9096e34c825a801f18dc007462f8c5e003a31cc639001d18ee31d800e9c4b06c47124e7f80ce3a0273ac06d1ce939661f88e589c7b108473f422b83e208aa70fc1ef1c7907ee2ae81fa95cb18145724e0980da387a67ec23d1c1119fe1f7867e836b181467e4101836a04022e1c6070b85099e0f982668c3b181430e46238c0a188a113c1f1044d08960f88224838f06c40e341c9836207220e7c1b1039d084e0f78212842307bc108420f83de083a111c1f10445100e1f784028b3b18242ce441787e2105a15ec1f5057908360f7820c83bf06cc0ef41e5836607920eec1b303b936f61cd8dbc880b0fbc202440187de100218fc07d063d3abe28d80868e571604395462187961882068c60501a137960408de48d9f0fbc3674cf5849633d2756c15300553aae12a809e8e5f0934397421d8ae607a46f9821c9d5301cc0f8824b0532089a732c03f1cc9371e1e38dc69d4f0afc09b46978d761a5a746c2371d1938ce2b88e32850308dc1404e19846e02646f9ce190b210c7e0f8831f1be53a960f8822b03b918ce31986d4861f139c251422983e208a4113830f052539961f385551cc93786124872e8e5b017c2c8872d1bc13a8e6e883d48e6b0fa439a4ea183d20a2c10d43fd87ce0ff274fc5530b213a760f4821c9d1b07a42b98e8c9c4715c4711409581da025239bc07d03e20c7c39b4e958ae21032397c1f10e5d37860188181012d1cee071802a8e6b1204207472f862a3782389c0b109d9193632687130b1d1cb6389864c892b066474a4493892a124a230c46109d91cae1f8807f092e105a380c5b30a661c7c39d87008e43165c2d987210e5e1cb42f4466180d21982220c50b0881198e259891c801b15d42cb85e90e561cd439d86bb0e02198c299800d029d1c5e39d87169d3708d417b80d301313a66397872086e30c0424283711ce93a5e0cd8e95808a0292203c46b080d1ace3a686b306d93a4e17a8e748dd3066c369c045014112ee36987390dd212ea748c1f11bc111ee0c680a488ef11dc26d847a9c4b140c0e446cd8d9a1cec0368e249d1f00fc22b80f907fa053c365865d8e721972746c2f504393a2e1f7804f08091cce17c86d90e6617a2744c2850b6502660f480989d0f165c2d44e8588fa17e2741c0f9029d) (ReplayFast.packedGroup 6 0xc7c14d442f885e1672805c2b70055402614682fb03a517c61c785f0a00f1afc3368fd8a00b02dc0e750038b8a0bb22f8cff507aa17b635f869d200109961e786050be217b41324ffd87ba3ff40e642659baa09941c25001959e2a145c282591fa93fd61d68ff49fff2a143828b849ffb012c0674ffb839a0f7402585fc9ff337441b049519b6219b47938fa912a13fde10b8cf89feb0eac54e4ff381b607627f8c9f516422e747f7c14703a53fb656780db13e914de29b85350bf53f5e7eb82ec9fd728d47f4c08b124d282e7c48e009357282c46d8a1713560eb47ee8ed99b5e0f52169c3a105a63b627f3c02302d9077606a813b03b939560378e5484cf01cc11140b38166099a7f2c131039d3f1e2818fc69fab169c7ea4fe38756373a7f0c6c707b13f7e28881d89fbb036c09e81d28e0b0e3c79387050e920da436383da9d8b01347624f0587463c127edc1470a22075a7ecc5011e953f5e1bf82828b8f171c73e4fd5818209ca7b2c3a307b93bf60608f64848b0ee477e4229848a08a2220c60308810c2e20d830a9f4310ac7d0463d884e18f27c6c5731f193e0602f8f809d0310947404e6f883639ba7cfc5650801372e2848dca9f3b15b47cf4f438ac23e72206c06108193cc61e58f309e2b112c7a14e738a2239ca784c5131e113c4e1d18f149e0f0e4c7834001805e0002354c3a11e250c4602f86a881ff03fc188444987da112212dc1eb04b51ad61f586b4885b0fac216428182ea0a027b8c3971ee13f162898fc48ccb0edc3324fab87363eaa7e9c0751f213c8627c8f209fa3109c2504e65807e3992308c3990c213c162818f049dcf01fc77346f980d61be27ddc39f03953b1e28e8fba9b4f015476340818102369a70fc0551c3d3f361de8dad0e963f327e7c3c31eb53f362898fc503ae177c09d849c9f9713cc2934f7189fe3dc27e4c4ff1d463dc27e3c3dd039a02bc6f5412f825e073a7e2c3bd0c2d3c3e1cd85010cda36c40de8f0f1b793f0e27c810b073606f2332c50f0cc93f061c583d49f7f13ec7a54fbd8a2636b43a581d705f2185a7d4c4ff1f513eee1e680e903c93ee6315850b0a492f7609e852a97b7142427b85248c632f745ed84ec82d305a4318425384a6075a7dbc33106c137e61d181ca815702ac01b8df89f6b144409f81d686c736b435e86790d560ccc1b183d49f67149418ec31d0c2d372e2538dca9f63147c1e88dfe9f5f346c2934fad82b20f241904fab8a0206fa7d4c0bf037d3e9e1e28b309cab0f4472a4fa586d60eac71f83d486db0eac12c83d506da38fe179828c86cf01cc12580a2861700d42aa87390ae2155471f80350e1a1c2c6f18e0f07fa12ac7c1430986160d9c18445b18b2e16c2115c22b03c13e8e01985570e713e862aa8e9b09413a9e6f1868b1d4d3e7e2a8858a9d0308dc7404f9d859e07f27b9cf7303f93e6e6f9821a9f3311545b14f9785ea0872706c0410ac63832710c0211c4118f60c0863c9dab158c76a4f958aaa0fea7c9c04301493b962b38ee48ef31de405e87be8d071a0c67e4f858aca3e12206c41d0819176623485d89f23010c051447585b611d27c7c51303b13e362a882390b1d3e2e280839b0c1d3e266d783d89db7020476d43df87be214a70bc62d187d37e66fc8114984f05ec2408e16984b309420e8c269ecf01447b34f879c1e11f47c14f8588d210027c1c061081d3e0611a8185012d3dfe20d8e3e9efb10cc21483fa9ef714341b24e8388fa0bc402e81731d053de624683249eef0ebc1ec4f758dda3dce345870d0b1939ce09f81d4897711fc25d8e729d9716140408eca9ee303140df4f6f896622aa360c6ab0d813db627b8f069ed7058c0b3802a8d6f142c30181ad09ee1ada7b4c49f0946112c2644f6785c63d1a7b2c08b01ed3d8e1e4851902d207827b0c4f71e953d7e1e4815903b93d7628c815b03bd3d6e28c815b03c13d6627b8f4b1bbe14927abc4f71e963d566ef85269ea714a407986558caa1bf27a8c08f01ed0d960ec82779bda1492138c27706ca09c27a1c4bd1e853d3e6d683bd1e9b076406a8442861f145418784429ca3177c09d8e509e970e5c05e81be93b3142c28689d89e93048c1754f478ace084a7a2c1251c493cae1d18f2a8dd713cc31f86ea9e6317cc7984b1595d20cac58a4f43824a11ca7a0c3cf0c453cfe6d586169e7b1a841464f3b8b06089279cc2590e090b462e682d09e6f114408041db8a260ef42f281da9e6b0e741a783e49e6701e411147438e56369c191445d88ba1d0a798c15f06493cbe1de85130c313cb621880b49e57048c0e34f0f82063c3a30dc39d07c9076e0a3861b0cfa076a794c217051918462d384fd0c213c9e27e86ea8dcb13e4306445d8dca1172792c5d71b393c8e1d886169e430e542e6860c9e3f370c3064f1d9b9e183278dcdc30c1d3c663558678880b15942024f178e961862226c44d02013c5609182e89e2708041734f118896126a787c5c505d13c3610b83049e1704ac1744f09877a185c33e81d89e0f04240de4f0582620f7222fc45f09d909ae13586368ccb179430b44359e0a10d20c3c665030d3c1637086709e07011c05244378e8a1b8421b46658cda1992780c05104193bfe09d85df06490d261df834907c93bf606080db1a430764665c0f31957194c33d4ca99a4232ac036806b1951))) (q (ReplayFast.packedGroup 6 0x34e417b8d46a0870ad41904e5580e23952820c51d207b078403b8db2a0730e8409680c9038d402604f8f93008a071a801c23114693fb626c84dd08853f9602180a08ccf194c3334e7b9f56368c077467d8a220ef433281470cf900e61558038830f0e6c0c38dc49c9b0cd44934dff8a3a07847f68db2807300e45a64cd5811a2cba486c3c507c9157600a816c861301cc73d403987a60a8401c42918cf6036c351828c851f0a441b5828d051e035430a830903c90a461818305027618540f280d5052100e65d382a9071e24341d8862907b61af46d68a350aba0ad401c80ad014e33541e4900899ab06c41d0892701162f3c13d8a270992335425bcb6b096e2e52513c5031fc9243605680a7146a1574493808b16d624343108ba893570f2c6ff490d898e2e742588cb68abb02b41ae855c91fb144c70045c380fa0c3a2aec55d0c5239322aec0ad06ba02b4053838f1fd232c44d5855d01160234513455d814e23b447e88db1256243410b85c3011e3322169c3ab06660f6201cc2a1174e40e481e904106520ec41c7862907aa30fc35e8dad20120ec4194838f07aa1afc6d8866d0d7a1d2c3148c43056a0e8413482bf1ec60f24169827b1a5a33cc01c8d6f0aba07fc34287192006257c8218994a00737146de81032005410e1d8850f133618647d485ab0b51410681e80ad207540fe146836b060540f681c8ba7015a18a46a382a920550d8e09e8362a0770aa41ae50399752293405680d120531a6c8144fe99fd20cf41998a169fd323f419888da9357029c4d58fe9196140de4948ad113ee3f74591495192a22c8a81ac38f0c1937fe2f98dfea057249c19e8a34a04b1a7c33d501b936a3fcc5215009959e3fcc4fa500586ee0adc7ffce391b653a8e4cd8b85071a3a8a7f8c51501012e1e0608b869fdb054c71c4eff9b5a036c7d284d303b13b1e8078fa89d5b07dc1734ea39d463ea22e1c3d10a3e170a55bc12705c902b60568ba694db0e347d44951946e085c56840ad94da18a405682a11ffd02b653680ad06520d1c1a88b210c520e3c1d883d90d7a28d436186530e9619945b58b9d12a203547ae8fec94db02b41a3835106520e3c5b58b21175228d41d583d50d86194c4a88a4d01a23fb24a8c08f01e91aa603780770345089e0cb81e0815b089c05686291ffd02b635480ac927f3f1433ec67d03ad1cee7e28eff03ad1c6e0fa900a8d5329345d4436d82b63b1a113c2a1015b0db453680ad1d5a089c55b838f07620f6c35f8db10d3a1af46d682b51fe61aa41d181231e261cec17285c5136a07dc306825904de13bc80246a987620e3c1ed86bd1b5a3fcc35f866d1fe20e3c1d883db0d7a1d2c15a83c91f5a056410a83250bbe185c28381e501aa1c6a113ca890e0a2e22056ca6d056a0db40568f130b8a3ab41c7822707620f6c35f8db10c1a132e2778dc0844f0e3c5698b891bfa13f478f40ad86da0e3c1138ad312be18a41d880ad07b5089e536836d1d5a0eb41d082b5071e0f6c35e86bf1b5a1d2c6d88f0f133e089c4a8893e844f0ad41e48fad02b20c942ef85830c2e141c26581e50c1a03942e286a9044d29b61b68ead14d93e960d78dad0d4240243594a6d9f4a29b455bca430e0a2ada536cff51f4a0e3c1ed86bf1b620db480d873b14da036c8124a6d9fea0e3c1ed86bd1b5a29b47c79025936a36fe38289e294db0e3c1ed86bd1b5a18045928a8914da27e239dc3a31e5636fc26c84ef0c1a17147898f4906ee1cea7f9c5131fe5406e80d8fa586da3e94756c629175124fe7c7893e84b7055c75640ad8a020e8413486bf206a19b46d88fab1f5236f430780ad0ab2096a7d2c2a91c993cf603780a29c9b40ac6a34a6d835e074c12c90251e79254649f80db12bd1c6e1c78f3d1bfa1afc4a88a6c86db0db434dc3cb1bcd0db60688fed1c9a0db45908ae501a217b47fa838f07aa048c1d18601205627d45428acf0a3606bc12c862306ee3c4c17285bd03ee081c2e98503039e02dc137869b0d423e9435945ed871e17b21b6cb211c9a03441b68a4312be1404393436d8e360e3c30089f5150a266c0d78fd90cd6190c350836c8e370e3c38d899aa04b0bec3594ff1936a3f6449f444d82a6113271cc0e51c7139367268ae49e1b1a9c350821706623c32726c0d11fea0e3c7f6903702463fc46d686bd1c993fc6410881d07423fc428d85ef0bd6188c1bb8139204a0b9281bcff5071e266c38d8e4d87aa0aa4815471b8d7e19b47d48b848b3312f42258e4c84b7166412d871b0b5140d635f86bd0c0206b478782b10d65404e1dc81d88e7736cc02685fc81cf039c39d430d851a0dac1864265866a40c2043c2b503620e8c0918f1305ca159c132820f010e0134809503383ee0b927efc0db07723f7a818c2171a5d40be6ec8dbca05b1a7c338502b946a0cc45904f0d9e1a0dac14650299fea2b942ef8acf1642249c4fa813d06c63f72813ce2f002217f2812c20b0a99408e1d0820b0505408603e8226a03f147c6dd4f3d875a37f412c8f3d0d7940762558b94a0372b3c542899b0a0236a280cc6c71bf9405e2e982e8a02b0474096802a861304ec184501389b2073a808cb210666249a807cdd107b540366d783da9d1f0bac6d384768e070eb41d789c08b871c0c03c8e8e85730ae42e146698cd21b122cec3cf1f6209740748ec7053a) (q (ReplayFast.packedGroup 6 0x2f1a17fc5450a7a17ea131c2631e590b5678c8302851f0b94521820e83ef0edc2898fc505fe075a077c03903ee03bc1a18345055d03be16a833503ee00e415f80ef0746071c16d82af04920954116828f00720d8c5c38a8686c70b540fb8039065233342f880c116750a3e66f8ce91942337467685791c8103be0fb803905aa0abc12a8ddb066a03bc6f383a9007207dc194828f19423a8c66a433581de034416a81f700720abc56782550492376c0778de715ca409c1d485df066a17b4591892913ee40dc1b18b4e8bdb0b540fb80391bb60ca466a8ccd0bda3f0219acca5195e0a2c65e42d980de028216ad05901df07dc07782d5073a0b5c16c8335045a23f46968d151aee00f42b08f4304921a2c69c8d6b0e1a15cc2c6433583ee03bc1ce89c081df00e40fb82bf066a03bc6ed86fb045a23f4679824904aa093c69c8d6b198234b42b98557005e07f4345870d1ade163c136808d11c51bee0fb89c101df0cd401c81f7069e0d3437d83c301de33cc39d84d9207a088c38188ed018234e46b58239145d1c0e19a86fb078600e40fb834f069a1c0a39dc3c301de33cc0e6873b11da02f4464808b128d1cee1e1870381de1a9e0538cc081df2a1438184d9207a36cc06a88d101dd0a3e4c28a8481df088c567905d1fd6328466f80ef201225443278e7b0d421a9c147899e8e072a140e689851fd632841338eb719be3afc0388951002a05b428c8db301aa39ec4cd46fb80721cec4688a84866b07dc15f80b7066a1bec3818a9d045a23f41248255049e34e46b58cc11a5a15cc2ab803303fa1a2c386858f085210ac6a98ef11acd2a7654e870389b22afc05b803903ee0d341e18703207a36cc1118b89198234e42fe804d200634b25c4c4d91b66035481e8223159e2a147f5905d04b232bc07789510c9e19441cc86a10d4e1a741478fd517111bee0fb82bf0df623f454e822d049209541278d391ad633046968e558ae639062ab80331ee52a760fb89c1957e0d7247ecb17174d23b6471808b140d1c0e75b80711f251bee05b8335078607dc1a68abf03663fac37d8dd520ae3d940968a9c8df7138c5dc903d0df50cd601c81f706521cec6ed88ed13821c0c47e833493832aa452f8b4f161a2d444e9905d04b218041cc89c091db3904381833507163f0435e8dad11da40dc12c8eff0c5227e2720cb17169d376e0fb80391b7f0d44157473b807207dc1a7834d159e2a14493825920d60e6439d4985817a2612664ce5501412c5e5d4862916992b462de8ddb0ba52afe0fb834f20a12a7608e851d1b9a3ffa53bc38b07b5278e5218ef705c927060d780db1fe63c2433b867b0c6e1a8c17e828c91fb1c0c1c583db0d7a36b481b870511da096477f89e291db270456988ed11fa2a72148c513077a0a4239dd06f13e90a466d6874b0e7507de14880d103ed290e172856705d107de14881f7015a40a2308c5df09450a465d482910c2207dc0568e41174e147448983a3036218a46218d472022208415a83c905d236cc6ea811d1c7107de0fb8b4c936b14748024913874604b4175804d038d1b9603f816c8c232ea45678e41007207dc3088ba71e0a17141cc8b4d0c52418c35f8b951b621b92308c5c514be2a1c5448629071e37f435f8db10c1a13e47828a76852300e40fb8acf19920cd414889f713a627e43148dbe85230a4401c81f7159e332419a8e4107462e9c30083990c2223460608b848c2306bc12c86110cee3fcc5d446118d3a3ab431b4291807207dc2e28e411e0a0a44664833504b2419c5d34085810a023410e433594be2a1c544838f20c636bc80d429195522b445218ad3157e0e2c314906309f23c7a0fbce41074624340fb8e410746410c4fa41f7855a39041d183e5159e036c72083a32086332466682590c222c5c4688377077e0b9c4da829103ee19dc33d86790d3a1a8c35583350182169c13848d1925223b449588d1073209646648ff30cee1a747ea8912962f3c4c1bb8f34866b28bc19a8b168c232b3c3088ccd170e09642e29066936b3fcc7ee8b24866b04f410b8335207d184672083a3121a0ab401c8e4120ca2b3c2e283a32086249c4da906b04b21844836506f81b6332477f8a350c9e022c077506b999227dc5d5906b146d41b66648b8913c628bc835cff301b641aa148c9f7206e254414849b5999226d45448a0701b6406c835c08b195541a612c8610a0cf18445c250658746048c7958f3506ee0ab417285671ded32ae65580eea05b40b41395063876218a41ed4ead85623ab413750019b860f6a66accd5120939361e18db29c8339344cd4611873218447208fd49c9b333401c8ba7072e3f64338869f20010a3e51a8b211c9a147410b828ea0c316042fb505f8be63b7282ec3b307762c9282dc51d1b753bfe6d68eff1fe62c9282cc3c51bcd40be8178fd89c7f19dc33d86370d4638fa666c039150933261dc83bb13f102ce059838499873324661823d1999415e01c8012a0ab13a426f8472a0a719c405e82590d3e09ba6e8cdd107b1094e28882529c4f38bc0088e269c873a44221415782ae390a7f4cfe91c9a287a828c0ad169940ae8158b4ca0870f0c1f24e4d9c9a2c8249fc513077a0ad419190430bbe04ec49f504f81b62b3a826c0c70169412e1cd8fa8a09338e4721504787363712217c42f0a993fde06d8ff6a08b) (ReplayFast.packedGroup 6 0xad41a38f0aa06313dc429502b895a14a2814cd1b0a5121361c4884c88bb3c842e6845c9fdf0e4c0de4fa38776360a7b6c23f1f45298e1c68a629e9f0ed47f7444d873e410a08dc11b08993d0e01e8f4284c70e4c7b640e381c6098a289c5131e9d18ce03386329a4b0f9c692474380fe1d0a15bc38d056d406e28589fc9e2f142c78b852495470ec41d683ab1545405e47284af1501404e1cc860ca0230e5c0df4a63872e298a805c5810bfd37467b88940856f37440df411982320ada804c50b0a1a14244f94d9181b63642803c50b0a1a21a26eccdd91e4d40161d78fb4a00714341de8fb2a00322944508f2710f13ffe06d90129fe72a3c82589569713145424d44e189c22e227f5ccc70a4d3fa62c2854c9fcf14347aa4fe18de6149a766c92f09722dca735cf9d1cd61032217cecd080509862a68261085d3f762858d589fb70e346ac4fd7872e06f2757ceaf0ea10c7618e85269e2f3c5c3784fc986ee0dbc1734fbd9a360d82011c023002a033a7c9c3b108813e3e27a84f712fd298e1cd8a62944f0e8c51349e193c222aa7b9c50b0a4d3d461fa85490a8217dc2514f1f871a06fa49ccf5912713c661c7906299db018473742b788a20ada457c4f309e222ba33fcced10ad100636784010cfe159417548a99ede2784454412d825a100a5a2c4f509e22d1278ac5e516913c264bd8b41017e229a766c0551e11386e1cb8fc89b8b2e8c2538b989b07142c7d94b6985ee2862096c3a3025a013c0e3471b87461c6c17482e703de40524f8cd7b1eed1cde28d83d113e20782115c5830e6e08aa430c87d10923dc44304b17817e24ca0eac50d0c8a07524f8c51b07a23ec47ad8dbb1b062c5a4f0c4b9108526ce4d989f10b4e278215bc2b71d9909de286827703a9290e27a84f709e62622459c4f509e622ca232ca43095e12e45b4445f88ca117a6c1c54b0a8617ea6bfce1b1f01264627a84f709e226426becb3d14c23dc44bb49ad93aa37144d64d7b871a0e2c1c7895499a301d402380a2998f37b40eb4cc58a1a09dc0eb4cc3998e33446628233047e330a668ccc7048208dc6614cc5998a08e46bd4cc7998e3344117823b198533466c1823119a1331e6bf8d7d046a331a093c127023238e2784c3a1009e014c7eb4eff875a390a666cccd16913bde25a84b916c51f5606d87d49de313d42798b8a9d9313d42798b3e9d8f375480583849d5f1aec2934ead9ede22da29fc53f0a6a174a751c22d0b1939ee2e28e43871e400481a4e4191a612d44f44e2d93de129c4f44cd58a1a0ebc66a4e21968612cc5984ddb936e3c9c4fd4dc58662273a6e1c907096a2d0a6c8c3b91ef533b6793886696f313d427984f116f1335632281d8999b129c5a14ca596a2290a1b2c50d075e0d925c4c4e708852e1e19e833310d9290e49184ad121d16f617485bd1486405a5a8c4af096a2e425a7c38b071e21fa597c01b1fcd2c5e0ad8dff0a9215042fd4abf87620ebc4fc4ab785660e4254ece491e02071a18dc31b05252a1e2b385d494bf140c78a4a2f8a060732486c39f1219170649485c10a9927de28184728e7f032409081c68c370d646a340eb8046007407545c19c42009c07542bd8b820af2160c38f06563c846e1873e84df0d3430d41c1835a0b0413781c093c70cdc5a6412f8a060e94064812e93a70f0c75b49c187763fca476c10911d926361969030930b14547e6495187120f6a49fc38f0c1d1b062818e2c82af38e40ab802a8b7f16042df439184b20e4431b430585660eac38186c1060924ae0368e6e9253009400f80ea8cdf012c09942d1872613ec33782d08d332d3434c8b208a7b14f4590415180460054066414d871a3b1a003c151000e0532476c10d1319238e27d8dd91e41234619c8dd11e0d1cee1b58fe08d330cac57f463b87560ec459245f38be63aba161c5bd0bed09be16382c30d3209ba160c391058108861108dd686d70e6c39d42c18cd619c4359869f06d60b04137410f820e043c31d41878212061a3f9c15f0a2a39a239dc66d1b6237141658dbc85a3044416844fb872613ec08881bc8e070eac1ec46fb876a3f6a353c0551d911a46022801d026517c600a801d013d17b61fa83ef08e115765908545975214f62f28b9c86c70cd42ae80ce84e70e2c13943358036004406743278bf2364216bc205156d0a5628983bd03ad0a461de8fbc851f010c1b340ef877a3e3a01cc0ef03c600e2056c3a30a89021e147804705c900e65d380ef149a0cd41b18087175227d458b8c3f188603bc1e382b505e20a1401c83a3070a0a4c14a8d391ae634142bc80d9043e1a4474c85b30b2e35ba01ccb17187e310c01c8345068e03bc1e382b50a260ef414880ad0bda36b43a581d71f8a04ec2ef832705260b5c68a81730d4d0a4647686a6810f0cd407780870546029c815853c815b0e6433586bd1fb2418c4ba4087866a03bc1b180ad13a60a8c0568291165e03bc3f9803914be287c0438975017a3f6433886531ea10a4605680ef078e0ad401c8b51052225d41d1854504422c5c49f4291815a2d4401c8a5f01de0f1c15a8fd90cd623f414845458246278c7954363866a1514077836305460d7225bc4b7124d17b61cc8905119224ac80390628a8b0d8c19a80ef05463fa4053853d9fd632c21dbce4305350d8e8288335854a03ba181cbcb0c16)))) (q (q (ReplayFast.packedGroup 6 0xbc211852d08460184719402f8d9e308c001822d005e311c2b9807f013636dc385908518dd01fe634872b18e900be1168555085200bc6f1870d0b223be42b68c50805f08b40018c23005e01fc21485550406192c3888ef90281080e1168003184600bc03f84290406101c1028c531cca2fea102c4290aaa181c302805f043a191c178817f04263004248900a8407155401a84291cf2114c1168003184600bc03f81ef00a203ec0a0805f0406087432382f102e204dc1038c290c1213ac1c184e309be0fc437285bf091e32220a0c6070c0a31240a08c5480ff10a42aa837d0702177c2b783230b221c343858de31b6e026c6248c5300fe3f447328c4b17f6123c07d819102d900be2148555006a08b43038567084215bc2c8870d0e161c446f18db70c9639e404d84530bb6081410082e317f6313c0bf802f012e2f5c02d85fd17d910862b384290aaa182427586070706138c26f81ef08420fc42a685bf0ad6164438687111bc6192c73c840708a60b8c2ed4421885215543038c491df21c346f18e7908a6174a203cc551812017c0bf864685ef1824275838309c6137c63a8c6907e216fa109c18502fe300a101c42b1f01050624b85810be9000e128822d0c0e0df430283810642000c5de8c4518ba303c02f85730406319410982f718ae38ac38881410c963164323858102f617fc2468c5a828315cc02f870b0e2236dc707864b1cea103c0a0864685ef09445de8c5d0426017c30484eb0706138c26f81ef07de15a42df8c591c6609445de8c5d042608b4303840718c60bdc1008a86880f15cc74f42f79c3e138c0f783ef09be182427583830ad216fc62c837507023d9c5fe8031184e316c23485bc842710a42118c5718b21604839420380063174622822d181e398c6db870b0ae6421462f402f805e15447be409188660fea001c251045a182430381ef0006177c20382f7189a305c02f809b02f21a3c34a864b0a5e31b41f38035012e024483783f10e0e0afc2c38213040610842a642138afa07a47a382131922153c2dd8c8d1cfa179e2cb8c8e8b0f01345ef80ed087e2fca297c22d189a026c34a864b02f2177c83984211c3e0afc3834421989a017c116827f17be00bc04880ed17e610fc2c342f7800610842b78407045a0aa4324852d0b1a10a4297866105ee026c34986e30bce185463b8ee31c3e0afc383817920f119863678c468c931c2c38787111b6e1ac4325809b181a017417c81790682191c15f8e1f188d108600184070552314402f87410852108415f870702f23062210ce1f18e1101e1288bc517762ed41168e631b6e1c2c34986e305ee15cc128858d0a5e15542a985e9177e2f2c2418ee308d22f0a001c38106fa0c84128822d0c0e1814001840720c22f32203c3f10c1213ac303838309c6137c30281ef080e31346068c5500ba05e42c085bf20e617fc2b38c47091a314c3238c4b08421922203c05f080e15ac2c08c93183a3a340bc86951b6e192c385864718ea19842158ee3191211ac234907c8c8f10a4775440780be0fc430486070c0a07bc839854d0a9e159c203864717c617fc24686ee97c73e5c60e46ef8c0e138c30284e90bee1272323c4070c0e181460b8c9318da32440bc85ff006a025c2468649190210866f18fd0880f181c3028407192631b42ff8427091a3202203c6070c0a10ac2148c7518d612342ff400387020df41908251045a181c302840720e6000c63f8c7920de10842ff907108fa191c211842918d1191e12890871781000e65486070c0a000c2fb8bcc80071bbc00186468ddf181c30285f71839000e17a817900061bbc7468c7a8007181c30286930d2a0bbc3258003012e11f401a85ff18e9191e303860520ed101e1288ca907020df4190822d0c0a15ac2038c4d177630346248c5508462f8c3238e0f1d0a103a5f1c1790846000404b8bd7006a3bec62346618002025c74f8be30062327413f8f671811101e1288ca907020df4190822d0c0a161c20382f5176a305c33085f8a0f306140bf8c1508d62fe2330cc13084614d42b5860709c613a423e849b081e1b5436c8de30e223a7c60d85d308d2114c60885551cf1101e2b58251045a138c2748e9d0d261a54177864b0db241e423e849b211231ec6098bc10cc205e460080030852101c634508984a208b420790870846305c83786611dc611ac602508784a208b45e28bb5083619845df8407176542162a8858ca10718a42874c7f979a31fc20e8c7498f32eec624841d188d10862108bc318f210746354421a1062efc2108c68a10710642138bc0a103316c20f8c58a0ff11b42e9507d98120a0464e44078ad2101a83dd07b0836107c635507b98f2109463450798c0a17e283bc5f718a941d62c084970bfd38c60c68e30a0e7182430381ef07de15a42a650718ae215cc624506f98f631b420e8bc4a0db15542a98c72a0d701cc02382470145419e3158f229eff15547bf5065873e071a831c47f0af617a282ec06b090a1042724c2db1c913e6e2b98f9aa0af18ac7dc8d1b0e0541461d7850d1ab1408601a855b07f93876026827f0486083c29a902088f701c4022847a81a7034c73a457f8afe3872821c2f1061107fe02081fe9e7f403c6d0450f8762143c79f8f189d5f3abc791503f9e7a110a352c50b06390ffe35283fea06f04f41da8cc49e17) (q (ReplayFast.packedGroup 6 0xfa62b8806f1cd905f60be8ec086331c2c7078318800b00141ba837d07ca01bc3028b7316e22cc43148c42863315c4206431780c200c40bf8096862b383c30486070f6615342c18e09188d081600184eb09c6137c2748474800b00140378003062a01fc1028c91193a15c4836831718a60c64385858f047216fc5e54319862e314c03685710c0a36dc707840f08fa17e41788e75047239c45e54205800a30ec18a806f040a0fa418c8c0487d30fa46364205840a308418bc6070c0a160c18b85f6840b01fc836857100de000c302831907fa15fc23e85f905e20fec73a8239080e116c74d820488b716fc5df44078b7e2eca1fed06d0ae239b21fdd06d0ae201bc6db870b0b150fa673286cb1c1e0fa42c18e0918990fa630386050bea17dc23e83170afe313218cc06f0006181c30285b705b60674780854f0a6a0d6c2fa8319062e11f405383e918da2f146468c4d006a15fc36a8de304fe0fec2198bde87d315c430286070bea11f42058ca91cda103a18ac005081601bc001860709c618142748c6b191201fc6438315180616dc29a85f51c5217da18ac40b0c0e13a430284e30e9a312c3668e64840728ac51185cd1419026602382db033217c409b4005840615ec037800309be13a418a807f000a31b4836858b0e16383c37c8c110bfa2efc7c1809908f216dc29a8ef5188e08e4514409988fa065c262400580fe15ec03780030b6217f40cb855f0aaa0014229840701322f2c1fc870b1c1e0fa21fcc06f0b150fa62bd840c813315542bd845b0b161c2c707840d176500162af85550b62065c00185fd00fe15ec1f4806f09be13a400285b708f202645e58bb31d36399204cce7909823e1c36540058aaa01bc00185351dea00145e58c9518a639e46ee8f8c800b15542dd858b0e1a378c394809907fa0fe42e78005178d157e2d88197000617f403f857b07d201bc26f84e919222f142af85bb0bfe1b2c7078f8308fa130423c85b70a6a3bd46468c4d03d2179c37f45ff8abe01bc7328e79180a114c20345b1985601bc2bd85550b161c2c70786f918150c562bd806f190231ac2aa8315182a39b437c431598d6320410185ff178600d42aa806f00060c542d883fb1bc6320c642870d1f390c56271840b0bbe13a424c857b0c0a38ac5168a250e1617946db8e75142a0c5462545b1800613ac27184df09d208e46258ef50a6a11d66418ec508e9080e03780030c92080c6408c5b0aaa18c46258a29048241ac5e141e58ace0792101cc2b0c9215ec03780030aaa198410186150b161c343858de31c1e1c7437c8c0f0bfa2ef401a82391f2a311462f8c61086616c45ec82851c3918562bd806f0482162c3858e0f0df21a345dc42038aaa15ec03786150482162c3858e0f0df21a341018bce8c2b319c30a8c608cc301bc0018605145a198430a8c428d1b000c2fe8c0a8cc3326c037800306ea0df4515862907ca2872324cc770c921854638464998da315c32480030c0a28f2324c241046e2efc8358c468c6301b439145ff808e31ac2aa857b00de137c27480a908e2321c2c5870d0e16378c70782050df2300c60a82db1c6117f60238e5a8b7f067c05345b780a216da2c6cc5f04822f1a2c4c4e909be11c4271840b093232546378c83042635b204dc235013512867e886cb1c1e10320f2c0030c0e3bcc0f24475886618c217acc771916128464f421388aa11fc5c842038c2a2f220f2d0550ba501be615820300de30a42118bb880df080c001804704260bd43538ed108ea31ec63e907b014e01cc8388071182631240378bf109c60df41c08171033e066c62c81e5180111d6101800305ea1a9c0238ed1042601bc038807308ea106c6154475814e05c4271837d070231b46238bef182231cc838907b1ce2066c62b8bff03cb0b2c0f242f58006029c101858918f6084c0388203182601cc624806f17e205c415f800309c60df41c0907103ca31640cf847483cb0794194823705ea0c8443689a701b61a322c4c21302e20afc03880731856107c20d858d065217f42df8375070230542c48c108bfb0dd41c08c4b188e16260cd85888b7f0bd411b80d28b1b0dd41c08475033e066c62b85899c2a0ba223ac20309be13a483d90811dc602a423a4213808e000c05142038006080c66882128407080c2fe86cf18d9080e2fe8003085617fc1c18589048208e43678c6b18ae311c101807f1db63a440408c6f18ea31cc14282f108fa16ec3908c7087071b3c0018c6b070631cc2df8c471d220204178847d091a31c463a856d0b1a16ec75245bf8ae631c42c6870b1b6e0c4421f8bee87070fc420580030c1213ac1c184e306fa137c1c081ef0ace01fc29785bf05ee0c8c62b8b69188d17fe2fe85510d9e31ba109c2130bfb30ac2148587977215be0018cd08ad73a447bc80808007090c001417980ba05e4323452f8c12181c1f88fe888432f2c2388f98800b167c0028e7c880f014477442038c0e181410142e38c0e181483042138d9e2efa102c41b1cc9080e2c0848d0be902662aa84291cf1000e127800280ff181c16e8a868007000c615402f962a2cc2001cc2300060944367802f17762efc03f8bc10132019421f8bb08283013413f85fc8133094403f8bc10ae608b4303860502821c2c6db80991d3a2f341789074828315542b98ea280ff08b4495402f845a) (ReplayFast.packedGroup 6 0x110c16c8dcd041a30945db43758ed206d410983f100320fcc1f784d908860b643aa83750419102e3c38021104d06d628d81b50ff1101e27b872687fb13d4279880e87f737b429143f986860f921f4c5390a920e0e2ea8f050ba50e061f8851902b63d8c7a84375811a32d4659841b19710d0635f8fc0864b14e42a485d4863f0fbc1fa89f6862b140c23c43118a8215242fd85f706170f447ad4303871e3c7217cc3951b9e3c82169c38f05a50bde176819d05cd0bd666082311a710b8e6b18d3f0592349a16ec13b0bbe127a14cc6f31b623c8211ac50b20cd084e3168826841b2014010877c840b200c0f2c1e5040a0fc410684251aad08361f883ef1a9108161f78419083e3532101c56d210907961f88d5507de358420d8d4a834f15ec82e40998a2e13b2037c8270c5a189c3fc9059105d00a628683b51fd5008640183f1004200641f780991a9235342118cb301460fbc04c83f11a92200c6a6841f005214a4379866d208e108c6598d4b1b6236f4037819f1a76065468c8281049634c2037c02100320282014c06f01320fbc1f88d491006353420f8d4b084632cc0dc82bf0052343408481a70ed6067c69d4029805200640cd8132834f0afc29c854907de0b2c2ea8d4e8133200c04c841b1ad5026640183f11aae109441085290de60264406417d9bb23dc20a5c091209505060f581ed0c6d026e15a83431e1d02663368db11f5610cc7c54091817e10d203fc3b107b101be3ad80390fd100ee0398494806b0e7c7e3400b8ab6002a002c14b1cc21042001c6cf185630bc03f803b0ada30b42a8806f000618142c380991bc605f400284a5184609045158a2d070600d40058f950b4e281413f82ab17ca18a450e4005985a1544002806f03de069c120858f0e161c446db864b012231cc2b3852f05ee026c62340918aa201bc01a800b1f2a02446438567040902460378035048206143648f810c8e016c0488be102822fd2048c00303de159c7798090834f000c62b8c5b18c61b247798bfc82fb30b401d807f0b0e02646f1806f000605f40d38c571fa2316a0d3c241147617146f1860b05e905f6616803b00fe15b42c380991bc6165c2a8806f000612946118241070628ac3d787b10b8e408204cc56d0b2e154403780030e1a1c7c2c78f8d0482080c622407f807605f42b68c2d0b2e15440378003034e1c343858de31b6e1c7403f820d01322efc5e5800b1cca2ebc0f28bb2841b000c101ce891db5026603f8de3185a1544037800301320c446238c53001639945eb8bfb03cb09fc7244099985a01fc2b68003040602640f4823900be3a7417881e4840710fc5fa41e58ada165c171855103ca16ec3dc8e7c83cb10fc5fb41a7985a15441fc417d8ade011c00184eb09c640fa04cc43f17d902462978bfa80770014614400b80760242002c005094a0794615857101320014252806f0006181c26f860509d207bc238906d001631cc2c8870b0e1e383c35887351822069c22c8bff02fa2efc1018e3d1f060afc16d8c7508fa12ac62b8315068214d470c41a7894a13a426f847100de000c511400b98560264002830b0ae201bc005845508ae2f2c603817d0d5a306c3858e0f0e69002e615809900de15c40058e6e81330014252806f0006181c04c820d18da2f1403082130ace3bcc82a8c050bb618f40c0845705ba069c25d8c5d192608d418f8c4c842708346368005094a01bc26f84e908e23e64648420d8ae20264002806f000608345df8239188e31c46378f9d0e16383c71e873518ea0c7c608420d841a15c400284a50132000c30382130532159c77982dd20aa176a14cc0050ae2026414c8c9509422f1a14cc099000a129427484df08e201bc14c8bcb08aa2d941818bce8533129427484df08e215c403782991cd6325a14cc06f1f31084e5de858d04263e846314213894a01bc00185671de63b1482a8bfd04262f62106c005094a0264037800304822efc5e3820d0ace3bcc762905517662ebc109c45708662d62106cbbf094a137c27484208133001425281e5013230aa0bec071000606347814099800a011c03780030ae202640be873518363afc04c800500de15c40be87351836011c0018c63046e314c18f8c951d76083464b417d80de1b643888c951f3a325a04cc005094a13a426f84710816138c10980990276120424d8299000a01bc2b887350db21c440be823718c23e7462f417d988a311c22a817c8133084c00284a509d2137c2388099184208dc6114099808e0014037800305f20c94606806d01322fe42c986c8864b011c0018ebe85f33afc6084213800a41b42b884a509d2137c238806f00060fa410987350dae1b8c192845508b231d45ff85bb20c60bc417c830918ae14d42db43258902138c20584a509d212645c8421389c6102c00284a509d2137c238906d07d21264023800304263afc60e847f05332e845c885cd08aa116457d82db17fd084e271840b000a129427484df08e241b41f4849900de0a642c486d90e223e741094299800a1294271840b09d2126426f8471008e162475d820d042732641098c70841b41b4023806f00060dd41c08f9d1cfe165c3868717053206341748211041a14d4134827f1d5216a45e8843317dd0a661be8381064a2f9c14c826687d315c4002806f0006160c18f83e90e6a3aa460c8e7f17cd))) (q (ReplayFast.packedGroup 6 0x41fa069c53b0a9607d40f783908083070c042861d045a181c29d81f1002e152c0fa81ef004a0bc419183210696032c66e8cdf19c2174c020846d08d2335c6718ed50d0236dc73a872b19c901063038017004a070c1a580cb17a607cc2a5853b17aa0bc430e808503ea07c41918321070a174c6708cdf03de33741168ce70082335c16381830eda057c0d58e5901a63392020c45305c211bc2ee8ce3031a01042b18ca1084e35fc73c434b8a76152c1c141c3804a005c042860719de032c61985ff0696070c1e583c7125234042ea87d50f291756411882b0f3a084c3ef452f8f22036c3e841c3804a005c00f852f186607bc6948d43186207cc0fa81c28697009400b801f0a5e30cc0f78d291a8630c40f981f50792070e1c281c31a220b1c3f540858c3a181c00b802505e20d141a580cf0a76152c2ea8cef0eda07bc66e856103e2337c116825519d2021465045ff836217fa318c1f103de337466f822f19c1187630381f103de185466e8cdf0f6e08cc6744615802e0094067460b81b61f7a304c0ed1981181e3e380c1101117fe1df839f1ba90f8e1f18dd48bfb1ea405e87768bf71e0c05e87c68bef17bc2b345f59f12075a15bc4ff017e0ada2f8c3af201a3ffa2f6c4f320a104fe09f84af1989179e0508cb08bb7195407a45cf895e14922e3c51d0b6336cc81e84948b27142429c4591895e2f6a2c6c50d1ffd16261c78f1b07b5161e28584f10c4e160e31f8f208ab718ac2ad457f820619b4823418b831619a41ec42138c52084a2b7cdad0a55159e28b861c8abf0ec41c485010c5223422adc3b11b051536057804b001115266d9836f039915067fc8f4a8a7313c429240aba08e02ac7d540198a1a331c29140098032002201ac019006914be00c871a84c3006413041278032049a27cc0191d8d13ae00c901482af00640ab425b8032096a262c019209112ee00c8dfe895700644da40e78032039a24fc0191c71125600c8fc6890300647b54129803204a223fc0191bd5097e00c825e88eb00642a6402b803200aa238c57300be155c11d803308e23a7423a8097065e3ae477c44758aae1932238c5730aae08ec6f9424384863b2a22ec25119a1115e27a850b0901110e039824b1d2d108627c845c88330124201440b81f606340228ea687eb15b4485908487e70cac38143f1853a028a1f7cb7513022bb44718b6687230b942ea4381885628a2192c28b00ca3e6a18fc3910d7d0c560018c1e84e30e3427b8fe7037d084e6fe8daf138108160fc8270826323745088339144103365c6862b1679006641080cd00321294102401984260c7c19283810bbe0c5400c84c5105e0ec4410862b02620fc41fa881709e2331409d83ef1b81084e18f83810bbe0c5400c84c5105e0ec4410862b07e2084c1b28cc501aa04ec187438180320e040984325803204c41928381897a0812192c5df064a20bc41084c50fe2205c3f684f107120cac82b4325803204c41f883f502be009a106c3471d9d006600c87a1041a206418f8821095a200a18fc82f1042131400c842120ce1d4435d862b0a51083640c84751042200c2568763098a20bc1d888210c560fc41f985290de21bf46d685130d8e270427184e5041a1f843e58dc712a21fb218ac0190f41083626283b1104218ac53b4019904212ec10680190886102a106c315026212ac1064159879205641a38edc841b208428e81311b76078c1c0831f042608342628aa30032110c7ed8786863f04c425583811042006422181310a8214e42a485f50ba635e46bb8475092a0ad41a38f12862b3c1409885390a92175418a4131803204c423888208263208424f878708ae1294098841908fd04c622b84a5064a11fc098831e88af00643fc84eb08ad146e2788e0689d7209c207c3b10a1613d4207449f8372127a274c4f71f72346c03f44c580321fe2250c38909410b766d6874b0a560b7483344c187b213cc7d744a186720f62219c38f1c8d0fa61c48f7680ff0e3403f406f877e01ba18dcd371ae20a2c681401985560062188c6550a450bd618d8e3680330064250406f86863b72013c5150945006601380190622200a013c503073e009c7fe402185ea34b200cc0190a720ab4107882100423eec1f4806f086612546bb4433869e3d22010c787104212ec03784330a16008225dc0cd104112ae00c87368943208424fc06f0815083628585091035008627b80211eaa083224ac8270fda173440b44818c7e183a23fc771096a205a23ac7f1105e179440c4471819a110a22dc62b1f250fbe26c84a2862b0fbc1fa81250629115e066882e8887110c418862d0ffd110e31586270ff910d61d683da886720c401087888843142c28687a68833140c2f6440f871e381a206c4f7071a41421fec4f506eb0e3c828421389ee13c43bf41e5895e0fec80241b58c5a40d2066c3fd036a084c06681b10c0a006428d8dcd1006140c0f2837509921cdc3d04375836a0fc41f9851b0886035466a43118992079216ccd1b07b108363b28f610f9d03360668787036a13dc40181e5094a146c7a087e1075a08343d0850d07f61e841f883f31e9908367d88dbb062103360da821307e200641f9802706ea00843b9820d09b2110c16c8765100a203c066808d017e3282106c1b5042608321bac1b504260dd4106c60507e200641f983ef0a36) (q (ReplayFast.packedGroup 6 0x632000c329000628a46b28083030a095c000890f1dc633c4095827f1c3d01860018d4500f234ac127806080f335140498d37049201e2049cd45012601e401e80031b7235d42a98c35187215cc12a8cbf0066017c04a8d651df20874386870b0e221a2c6db864b0dda07f410d8097058a0b341d9825902f60c1a049c0790006095465f842b012501e603c8cbf007a02541c08d64812b3b7c00140939dbe359203cc0030332029a01ec003045a00f46a280611a5608fc1198cbf007634da030c5690b6d00f6116800300a6090411e8237197e34ac69b864d0ad23b8c0958210800735a403080031a8a00f41168241047a08dc65f8d2b1a6e012470a864d0ad23b8c107821100e609f41f88f0b04cd00f601e8d5d00f2347404980031a8a35a468980951aea17fc1408cbf1a6e01241b34095807a35740018d4500c235a46898e1508d232fc7718423062e1a0c695407980f2024e0308d690aae154c69586691ae901e60018d451ad2344c01e8d5d00c217fc65f80491c1500f622a8061000635146b48d13007a08f403c8cbf009238546ba8e0b1a3a0a040ba8d370d5e1614125904280f301540018d451ad201e469b818108e101e60018d451a2605fc6b48cfd0d0219740308ee70102347423e805d01f2053c1788e910546379202ac3f51ad1000e6b483f500c235a46898c37012a34dc1248177197e028c0188d2b00aa15a400182291d8a357403c807d19e2108c6818d1d01da05cc04940a3812a34dc0f38d6900c209240bb8cbf047e344c051865f0d163d0c7c28d7483cf025469b824900c205dc65f8d711ad208fc6b685970aae344c01e81e70f623ad4386868b1cfa3d0c0fe85b91aea0afc2b285d882ef01240cf8ed6814709242118d5d1bc23a440408e831a3902566b48d130d9e34ac11980a308c632fc16d804f19e210246ba8f430d021a2432580951a063a4c0bb44099f0a018216dc6cf1a56028c2318cbf00c20b6c6ba856508d2102216dc05f1ad208cc6898f430d02105c16d44639ce20182051c6cf1a56018405181819ad208cc10a805f0846357420b804f19e206040fd8d6c882f018461b8c3b1ada18cc134826d19e23a2c29a8eef066a1894231848b082d18ce6b482331a2600f410a86ed03031a046db821b087e0c6a051ce71197d01866b48d13186e35940518cbf085601846ae86331a8a0fd40c08d2b00aa3b940018d751a6e154c11c872c830335a41fa8d65014632fc2158d130aae08fc0c0872d1a6d06066b480a3197e08fc0308d5d0c6635146898d65030210ac6f0824903462362319cd691aca028c65f842b1a2609043678d2b1bee0fd62b68d7080c3344c6b280a3197e35a4215806107ea35141208e23062d0fd66b485711a2635940518cbf030210ac0188c3707ea34ac02a8ee51aea154c22c87391d8608e468e8d3700fa08a21fac1811ed9028e6b286331a56028c6ae8d690ae20fd468986950d4e351435686d90e2235c47ce8d6c8d5b35a42b880490e6a3afc68e46a7847a37da34ac22d04aa1a52051cd650c6634ac6898d6900920fd403a80a31ae208b412a856d0d2b37dc6a243f5809235a4689841f1aba01d46b680a31ae208b412a8d4507ea33f2319cd651ad218cc20f868c8c673594319868d88ba3572319cd690ae215a41288ec519e201246898f3d20d6028c6818d3700e207a43198d1c8cd311a477146619dce3592049c0931ae111563678d2a85b73a4c6ae4177887e3572054c571045a08cc11b8d2b1a8a011c0548ebf1ada35d468e84550e6a3b0436a81771bc6344c00582db19e209fc75e440b9a26102c386416d802a00440b6464d808e3b5a324c9431e4224ea131c2631bbe164231fc3af094118f61c68e068bff0904776430587120c12034c0690bfd090e1d98f0c8007000c1214179848205e230ec5511d0d091628682448077093401d41ff8ac607fa0e0c3970381182e1d98e3e8c0f0ecc7d2430d87660c32182c32b060917fe11b8f9686c72cbc1b145dd87323f52114c003045104b6782812c85af0d4416b44ab83ea12aa2eac3af14ed174e27a8a3a85b30b6429243c583e607d430283c5070915fe6e98d368a730e2c2f8452f8ef602f43e044278762109a237c3931f51109e3158fdc87af0f8467d43918b1a036c6654383832e0d72167c39b09ea3cfc1678e4286d318b41cd84f51ab61f0a1a5c501071a0f6c72185c50d7e15fc17541b589ea06d2191c50b0c310c8625a853885c713d472142d189ea189c80942738e8a1d2434f86c704e60da41eb42c783e207bc69681c39a7208cc6b540d385660b42042c39311a101060f88017003e07d40f780850082171406982c70642070c175818d831a02820e1c1c30fd50b1e0e180d3010601042e280850c0e07bc1e583c9078e3f243f787910a5e1f4465589c08387007c04281f103ea034c00b80a11f5a01041638e0b02be070c151861c838707bc2e282e31252070c19180db0f2e1e64256879a86471f5c3ed84ad0fb90b1e04281f103ea034c00b801f01423eb402081ef1c6e24a40e1860b0f39070e67d82c919ed034e30e808506450106042861d0c0e0bc40e1804106de034c163838308de07c40f7825703e2005c00f80250142072c1a543838a76152c2e9434b831a032c66d8cdf19c2339c67180691d0233a2191c1f103de095a163c53b0a96) (ReplayFast.packedGroup 6 0x616293850b0a1a27f20c0c5270a52142c6e2417fa01e06fa00fc62d003d05ee2798f7282f30e2c2134177805604cc09b80c7145d05d61d281cc82e7142c27a8526802f005c2e34157802e15320a7c0170b61002600b8008806b005c01a4129802e0982093c017024d03f600b84ea81cf005c0ab40e3802e096a065c017098902a600b84ba814b005c07340a3802e127a04fc0170929025e00b8480812b005c0944093802e11fa040c01708e900ae00b802a80f30f3c1e5822480db071c0e4836f00d313640f0405f8712109a02ac13b0be901061bd84e50c45009631683fc803f14342f84017803e0aac152875f0a8e150c29d81f1002e152c01280790b8202040208055019601a402f852f1fee1de202fcbd300be0f843184069808207c43c6878f0eea01a43c940558ebe007c155804100f2152c29d8547054a150c2e0808103e20e7c03680550126036c3d187a50f261e6c10b86271a71024e3f187e50fba189c163405583e207bc67c8cf700aa08bc1eb408185560ab415287bb0f561e2c0d787a904b20e6406d860100822fa45f587ad0c0e19ac7ec8777073e01b46ea87bd07c227043058cfa80f3007c15687b70ebe007c15583c303660ab400b802500f2032c2fd805e80f30f0c0d981f1002e0e7c2268dd509c60c5461081e104623afc5dc4069817a085c66f403d89ea160a00fc7f51046207400f82a90c5a0e3c27a82c70f6a17b42138094803f2074411862d071e1d7c0208079055e020400f83ab07b61af435f8dad0e9601a200fc1ef1a5a07c400b801f0f5a1f040fc80210fce00f404f406983e218b469c838f002e07bc049806905fa0bec17982351a3e14ac6a38ebf004202563de80d10f15024e31682c70f510206020862d03e2005c00f81ef004a1e0c0658cf3081a17f429780bd0f1a00841d58369079a3d6c04f40798ebe01040f7881d104618b469681f11a72005c01280790f06032c679852f07560b3c3f5808106520d2a03cc2a30ebe01040f7881d104618b469681f11a72310c61e8e17071e13d430080790f8e020419480930fa21f9c1d682591bfa0bcc7094093802e07cc00f81f503de00941d184f905ce0ea473d4081845a351c12a8cc11caa35aa03cc2a3045a1d7c02081ef103a208c3168d2d03e234e427a80811a8e01e412a87bf0f8233046b582190066155c7ba408186560b2477f87d280f307bc40e88230c5a34b427a8017004a0d8435f8db1127e09b40678cf280db06c41cf83c480d330f46968c4104d635ba030c13b0c21017e5ea83e30c61016e05e8cf280ab2fa45f58dd4807b1854795403b83f234a200ac4f50c5a1622005cd050c1233ca001cb8f1f522692000c0011aa235a4001841b085210946ae8cbf1aca002c030845d0afd002e6b480011aa2000c2148cbf08363574005845d1a55002e0058d45000600046a88d690836357402a84251aca10a465f8015032a066c68e8d1319fa1a046db8ed300c234da00ac00b1a8a000c0008d511ad2106c6ae8055085232fc03a84251aca018469b86e90142344c00a8cfd0d0236dc7698d1d091e10fc0b5400b9ad200046a88003085232fc212806c800700046a88d690aaa30dc01d8cbf0006090411c823f1a8a34dc69580551ada162c3868de3001633c4026827f066a08a2001c079007632fc02f8d5d00b600f421f870b1b6e000c1248a2880bf00046a8803b197e33b46b4405b9a8a00046a8803b197e35a403c870b0e220c646db8d5d0c9605e468e843f1a06016c3238003030a198201ec05f00ba34dc6f08d1c807700f401d8a28807b00ec6b480691aba15c401e8d3700023544123824d1a5635140408f7f1bee102a040cd1d00d635a40008e6f1aa100ee6b4822d010234ac11e8d45007616fc6b2403b807a34dc6b480811a5608f46a2803b1a2601a46ae85710002354436486cb1c1e1cd468e819319e9020601e906b1a6d01e62968d6880d300f469b808108fa16147f8807303e200046a88d690aaa092c1478ea91d223b6c68182f101c601846b280691a261b2436881b700f2011c6958cfd1a8a1cbc68e80631a4901e603981f11d7600ac0af82bb1e6d01a6022847b005603f424e4061851e092c76d80e3052e3a4417885851d52340c040847d00e607c46b48443091e344c68e80f900c639c46a2856b02ea0aec0a7802b0cbe011c3458cfd1a5500f601e8d2b0d1a00046a8803d1a5635a40308d6d00d233c400586cb1c1e08b402382371a8a3afc68e85730e6a01b67388d6480d335a403082371a8a08b40008d511fa639c46ae80a91ac901866b6803d1a5635a42b980011aa215542c7870d1bc6002c67880611aba09447e94061800235446b485730aaa38d201ec03d1aba35a411980610e1636dc10a843f1a06019400140619ad200047598d50807b00046a88d69046600f436c87111efd00f66b4806d1d29000e69b8d7106360c4a000cd69000636e46ba803d00c2000465f86cf1a5600cc2da868b0e1a01a46b640018002000c029807300f234ac2b48ee3048e084409580a480f3000401e8d6d00f207ec1478cf080f335b401e868b0e1a01a61018d708003000c76f8d370006018401e80531aca0004215841f197e357403a8d6d1ae2080c3858db71d1a063468e400180c2000c6dc8d370ae635d401e855300a63a7c03487111a3a192c0008cbf00e2))))) (q (q (q (ReplayFast.packedGroup 6 0x113c0b38ae2889f10ac6e18b530b0e2d0a224c50b02f6149459b84b51205110e1c489ca887313c427989de885b13cc5bd4043874a072c5bc8f5b07523d740ad851907ea010a215c3e313aa27f44f284f31ee61bf43638f1913f510a6285811d87123562021c11d1b82048c79584db018e010c01584a500f618446c144238532149a210cf210dce3dca20fc1550055106e46184178c4e2302205c9fd0c4e27ea204c02b018e05d21c2c5150a160fd46e081191e56136c063802b02ba105425183851711097e2e6891c83bf04bc0ef4167823a40e406580a302ce025c12f831887fb0cac43643e387ea039e7ad83771eba056c07080e7046e3cda08dcf5b06ee056c08d80ca87c31434322858c879b249425a8b92869732945ce417f871a05fa138c0bf04e10c86064802a83ff38440ff42c99a3605ea0f3c38f06d63dda055c559015500ee8258ddf03cd007e5d0801f07a600ea00fcb9d064200ec00f82a107c20b22190c1e3003d0b2600a862d071e26cc2f68b7e803f2e745a480b91176007c45d80d1064218b41a586c50d760b241f143218c5a0c841a586bf0cda0ff44cb8a6d07990ff6316834b0d7e36c40da84f5071e37bc2138b93058a173457e43218c5a0e3c1e8851f1b760c841ed86bf0cda0ff44cb8a6d16fd0c861d6832087fb02a41fac3a50e7d007e1c78ac9003e27ba1e6c4f5071e0f32055c0ab1d0d0f362138b8287030e7c1c043858bbe12947d943819b760fb47af4367818e136c07380e3020100ee01d82a516910c561c083cc859b13d429386e71e4d09f67ff82799cee3d820c0c27904fa0e1201dc8bb1692060401d82cd158e2df44ca89ed209619ac6d6905913822e7a166c8bb20b20d9c5bf403b830202e445d8fbb073e0b3401c8af9031a175c15682ab14662a7401d8a7e830306045ce88bb0556004c1fa80d1062633ca0c0c0b9073e41640c083151ebe36ec15583ed89b23fea0c0d0591f760fb45bf831309ea06043798db11e4e2a021b3c3fd03ce27cc4cc8acd017e036c1b343fd8de21bcc6d6866d209625742c6893c87eb0fd406080bf129d0fd653580bd13050fb61e183ed01510fc609181a487db0484064906487d716ec1e743e7817e0d9a1e7c5b31d320f3a1f1cb830e0a2a0a1f0c3af13dd02ae38c83ce81230244055410f8122043a007c091001d0f5e048862e801b024400643cf81221ae21e6c0910dbd0f2e0488532878b024436e4381812218e21bec6290e090dee12c85dc86d3023407b43679b4a3eaa18dc5011e0d02e605c8b9c859f0e9400b40b997420b3c18d80b8869737f478c8acc86430eac54d431b81a20e3c27a8427174502e605c8b48863310c48264317871e13d42134315963e17e42a28000817302e45ce42978bae358a05cc0b903c60b3a05cd05917420b3c45d8923062602e41cf83c3002e0416652829681730c4c5d18315159209a427a850b0a4e1bcc6d8866d0de21d2c30083bb0882185c2d58997035a412c7d58fc3208e36f47c580b9020a15642dd85a90e2a10b422484d6862b13d428585270de619b44cb8f57209629aa189c62717450b3e1678b9c860f0ccc50542fd812213d41d78f190b12390c35e85590b421d2c11a8f2f0b7615d438042cf974227bc01282cf16910bee0488399077a13d429384410de21bcc3a58db11f8a404c30785bb0aea15642d0870085e7140c0ba42db871e007a167cb9d054a0b3616788bb13de0b3445d89ef159627046d686f1058e05ec5c042cfa0b22e8a166c2c90de236b44e08ac88593079c5bf42c78c4e2e8203ecf33044601f472e42c5a0723704795812309b6031c071806906ee040407342978986359a0fbc3ad1ab106de1de8603035e36b43a581f70d65052e3788fca8123052c3fb81b701221d820a5c825052e41643b38811036e207c27b814a85730f2c82f4297903e142c14b81b709ee0fb41f586b71fc10a5e4128297103e189c82c882c852f207c3fb862d10490a3e22589848503113c15c427f875a05320dbc81f036e1e12135c4151711091e0e5836f1eb506de4128247036e09aa114c50d09ea18b429341b7836e202c40a8def1f763d1405b87f709ea18b411485a70f9106de12384b3100102be2e6832b036d010e05781a30d52010c015426b8ede12e440041df8a32112c28181b103be36cc2a4809706fa1c4a123c247103e209427a86270a16180c1f683eb187a3ac2133c4bd1acd091e412882d103e091c13390590fed04762288163023a1652133c50d09ea099a114c3e707d608a449f42678c0218b41f683eb035e3ac2130c39f002d096e0498e24829f0e7c1e1814e84a30f0c0348e5e849b18ac1ec424781a21e7a0a5c3e707d6052a0c5c08d031508fe2418fc4847b112c31a42318c260bc411842398bf2000211bc11701cd0246048880a846317e42f28000845f0ad41a38f3084531d14370843881230f9c1f58a6d09fe024210ec38f1eed086e31484830a1d086628c8f10842323f410882158c5a18ac5d6421191fa08445a941898116062433380f68423189c5aa420f841e365420e8d98841f10a42118d928407140c049847883eb192449a41f382f607c66ef846e83df0ecc79441e789fa189c7b941c9896a3c842108747099e1aec19041b7871e3f8c81a419b83360cbc1998ae2833723e41958906831b2bfc5ca85cd174d) (q (ReplayFast.packedGroup 6 0x9c28685250de636c404f402790be009c433420f841e0ff4435420f866e0cc444741c3801a070c13b8093812604bc01f800d0126070e78286210642066e16e819b161d024e006820f16f2070c18582a10126188471083f3005e3ef4293850d13b5024e1d2800d0386024c19482f2812700340e1811902460e9418582a116f2083c25285171bce0ddc1bc83a915ca17dc2f581290416408c17680c7019201542e28093082a126c71084e107e60c0c06a8cd513b9070e5bc820f001a370c0e182bb1c82143431082dd1f7a149a0e1c20f1b8600340688e4105420fcc28683af0c42379c2b385f71ae60de415485eb044a04a469c854f0416408c6968d6b016e070c1928d2087e712cc5cb8ac107c70b6c4f4436593aa143429386f11b5a1634555420f801a0e9415d820f0652097c1508b79076e188417983e306ca036c54f832b15290f8e29483d78dfa1b1c4e183ad1bfa110c1ed43b7955614a41c2c6f11b5a16344ea42f39bce048c57283770b790b760cd82f2841f0b7410743218c42186a107c20f0bae0b246a1800d0c420aa41ab43199a8618841ac420f801a0e945bc8319024604641908de715ca17dc1bb8379075217ac094820b20460bb405b80550b8a159420a830303be083c5b8432186320464091800d074a379c57285f706ee0de42f581290416408c17680b700aa159420a81df041e3e9a18cc00d0c4240ec6a342f391fe0ce456e42dda0520d82086cb8b15e224540868b7685932b8c5a985cd16850aee068800c815f0cc441e402790c62174057885a801b00340978027007f0aec52f4027801a009c01f88b313c2010c0b490071e0a149437e86c711462194421863f1121010e4f088b300850036013803f116611f4756827702e23d7480381770a4a1bc437986fd1b5a36c4363886511860a54031874b1e5e228c00688c0813f0b2446040439186142c29286fd0d8e228c460884305a6226a013c3a5004e072c01380d5007e010c04f42c991223c8445b409f8bae35dc03dc8b7118217344484027804e01ec1d2809f007e09de454825f8992359a013c03f004e097c13b82c394be04bc15dc4050b3109de7568d66808700fc4598ead008605da12fc25f004f035401f88b3094a009c1f18177a00e14943788dad10ca0d9407788a6808708a40218d53116a22e41fb88ac804f129406a803f1166132422582f304ee05dc2ef802684ef230c2ad88a284bf00fc1d2825f04ee01dc04f427788962e2212fc8a91acd05de01f813b02ee09dc432425d8bb614a2114cf9f085d05de063817683930b0c176410d821a07220efc5290caa03da0c5c3b1085105de0648096816b137405a416789c22e2425184a50bbe156a096c4e11711047e37e86c7135a0d82080c7470d7608a206cc38907e5024e0ae841e80ab031c190403f8362059c621809301b200fc02a8f0502ea01641b280db125e2b5c81b8dc71651016649784b51731015622a83af0a1a015429286fd0d8e24bc2508b0480ab0ebc1d284a500b2140c08f812f07ba05dc1d7850d125e2c1428a841507120ce402a8f1080b3097c497403f82ce036404983a5037205c40e583f502ea040415f8dc10246046479584db09b2031c68a802b00b2057468f80f9031612941b2812d01ae354c01f81130cae20a41eb418b82ba126c03a81a282eb13c4216410182ce024c080850d074a072c5cc8b05026f00f45d64101874a072c5cc84b316e503665aa809382ce036416480931e0a2de481c8f050a1a040429286f109920972080c1d1094a0aea049c3bd074a040427784f109e605d41ee80c702062ddc2258093082a0b74252891515e22d6c19c8389031504061de83a50a2a04042258503023e04bc1ee8177082a0b742528d8300c23312080c5150a1a04dc0ef852502021bc20efc51503a212947e681de859303640b382c91e0a132423142c99d920ef41d282c90896140c08f812f07ba05dc28a841505ba12946c18cc50bbe04ec7b442dd8a2a2e247288498859304dc22486f10a2a04062648fcc81b3059c06c83a503962de41de838481b30e940e58b7902ce04041fa83a5039605c41de850d08fa0b2425283650a4a3c5c20180d90de21bcc37e8d531b621b1c0068b8b16e20fdc5cb42c987ea074415dc1df04bb14542868fcd05ba136c22884150811077e378818482030e940e58b4507ea0ef40ef858d01de0a5416480d50276097418c851508c612946c185df061e1054244802b022e0f7408084dd06ee0aec14e83b688c738846b3445589ea13cc5c7442b8aea06d449f85bb0e4104de1d284db08a205d41ee80c9026d1086293828f0de10fa62868f930a4e335437886f30dfa03646d886c700190a465508a9706560fa2006c74b1f8a36b429581b5127e08742dd855905220032164cb79155a2a442108aa683bf19dc6d68db10de205ec59f8b371e422b7a0b3c16713fa059c21589d503be3c1472084391f721bf436381b111a60b244e7844f93f6310c6fe8dc713850b2616989fa83bf27541d889e50592234c25089c882cf077c0b3425f960a2e6425084b52051059e227842b04be059c22a445d871e13d41d88fdc88ab3d8c1ac8d4711f20ccc56e425f889e3d8c21582bf06b2097c15f83591a8e0ce4195890084bf0afc2eb8d471aee0ce412f444f96aa113c0efc3a5023e04bc05181de889f) (ReplayFast.packedGroup 6 0xcac1c4800d01a227ea006c3af1db21632002c005004e228a002c00d005e0014521802700ae062c4ec80930a4d015e006802f01a200147b1802700ae01ac29480938de619b4049897716a600ec59e409392f62d5c7848faa80d7129425c80cb120d001601388a3054200140138e21076d0016013802f03a211f47108d67099205c47ae815b024e10fc68f8d151ae6357c07c806b0aee001202bc1c31669010e28b8f40804f0a840178093008612f41148d5300ae30fc6218515094a003401390310a0a034c0bb80d510ca230c1d78cc50276059a069c4bd0452354c02b811902e20e847b18f5b1eba056c072812701460ddc1bc8d1f1a2a082416b80f905ee3ccc141843f1f222b4469c8d5f00420dc40004057857e09a423e8ae5091a17ac2f784911ae6357c0948d1f0aee082c035841103fe34b2021c027005e024c02b84a5001a40c41d084c900860ad47b190070a4a1bf436380d304020d14172846d05cd034e1b08871067a210a02bc6210552015a057c3ab075a220a049c093015e177c00680272062017c46140af805e062c06940938126034c2258e4f001a009c818851515ca1fcc7349007027602ba069cd67004e3ab2057c527034e1bf4433901910b1024e01389e11acd015e1ae8d47170e02bc438402785420034049802f00ae062c61f85151886290c22582770762009c2528d831f72177c37e86c701a60ad408f84a302760064227411f8a2a0e84209843b08c2117c14082ed041604a2069c00d005e015c049818b04ee290c01384a51f721bc46d683b11b06177c78b85150896034c251813b00320aa408f40d3891e10fc6f28d1f1a0a34e4180828b01a610344de4027831609dc28585151486112c29386f10e9608d42ef80271cce12640af81951bca34e20cac50b08b6149c21f86f11a0a0a3c14589c2804f09dc2858c3f0a2a290c22580270a4e1bc437e828f0d8e113a0c5c5150742379c2fb89ab0552159c1bb85eb0252082c2e882ed05ce04ac1ae4093805e015c00681e301a23d8c0c584a50a521bcc37e866d0d8e024c1c68a6d086a2ae2049c5290dfa1b1c0ca80928317034428c844b004e032e22583a1025604640ad8f5b1c9e032c10c8377041216040e440279ace290c0c585df004e12e416188cb125e065e01d8914831712646f2843f1a7235cc682828b01270b0c22e8ad680af0a840498057081a0e340c580570d7e19b4049840d14da27920c5c4351385024e15080d100ae024c7b1838d15460f6a049c0d100ae13dc35f866d1b4229b436286bb1b62003404985270a52142c22c818a81273dcc049418b836a2e3a069c9370b1a256202bc00d00ae034c150818b12c1015e006802f01a61bf4363808904be046402b8f5c832b37f44d0405781aa049c051820906c23d4c12e8329016e020c200805683171bf436386f11b5a16346fe894281a70034294808992fa12cc4c7407f89ea13dc4bc405f8a163aba017c02f114600bc006807f14860a841b2402f801a017c017807f2062219428685250de61bf436388c110a6079c448402f81121294006807f005e290c02f900705761084432405f801a01fc04482a11486034c02f827681131884006807f011240c4432850d0a4e1bf436382a9041e0d82044ca4d0c42003406982a906ae351c19b832b143101fe03f80d1001a228c59e8b5516a600ec4bb407f81a200bc150800d00fe112c28a8a43011212f40ad8e4f1e22177c2098415087e156c6cd87091a1236241458ad680ff1294068802f0542112c28a800d148602240ad8e4f1e22177c21f816903160aa403f418b81a6062c5c689a304fe2b5a0c8cb3d017e25da069ca9512d209fc57840899ec601ee1ac819b1a8d00be2eb8d7700f60034148802f0bae35dc1648c3f188614144c8847d030a1bc43798dad0e9619b46d880d3050a35cc1128d6709923b846af8089046a177c0c88197061e0ca406a84e919aa07d2044c57707de14c439286d9082202240358cc1032a347a112cef7044a0b7425982cb04e200ec4be42dd932227a41f48b96844b0fbc259822481a726440c286f11b5a175c6bb82c9187e310c282851504ee034c1eb829501de359c09d80d502cf3b840b3402f801a0a4401742cb97162bc447189868523175c14882c91aed0a4615080d1001a034c29486f30dfa19b46d886c705210b0e5c58ad504fe2682148c2c305962c0c27d89a081a7264406983ef1b92109a017c621054200bc1648e210a521bcc1c28db112b636f4556402f805e0fcc29486f10de61bf41eb8dad1b621b1c2868fff05860a44165cdfd1e422a52161cb971bfa2b02017c02f1b922a641ec86bf0cda36c41388b631e422ba215dd007148621a442a8893118a149c37986fd0d8e079a13bc277081a279c13f89c684ef258c4d282db128901fe551820f04ee142c79187530d8e093403f884c84ef224c446889f10e6085c182427196ba25fc2378aea844b2dec4f582711325070e596897300762cca0d3c50d0a4e00a4378856f1129065e6a3857b0b76064468f8733034d064609d8191032e14ac68a8d4705962722069ce2109662bdc02f8b98813f0cac0694027804e2cd45598b5f04fe2602049cb7b13262d1c13f8ac4804f142c552831c801b070c161800d0c4200340e1830b01260e94756802705e60ca429486fd0d8e0d844514027915e))) (q (ReplayFast.packedGroup 6 0x7bc1e18519029e1134097805903c20aac1568329083604ec5458a3b018206220f7c06108fa189c0ff81ef082d047e1dd8603156d034e0308627125a0184069807503d2189c30989a115163dc4338865306d2047a0f7c9fb048a2a2a0f4c0c1017e254a069c41700c3018455c80d300c208c2069c061122a0014030825f20b22e2c5c6827f116208941cc82590776142c28a847d1f46149478b81910de21bcc2d585ad0b4a36b43508db11ffe0b442e285bb13ca0f0c726814f01aa034c14681e9078a1b8c2f4810d03de244c1a68a3084bf0014030825e84ff01d4537425f80ea41644588b8d14de261c2858f56849b13dc4c34237a0b227f2103d059134505ee279820680c30184002824d00c201d4279850b0a4e1bcc6d88ad51e4e2912030c075000a416411b806113c23b3428a84f302f61bcc33681f5029e09fc47284b914cd01860308d66846f13cc12f89e107c208da12fc00520b201d427985290dee194c12f83e1136e3ce406088d506d2277212fc075200e21f437588c080c3001482c8515094a018412f814f0991097e29486f30cda01d4279825f05023fcc7a58f3913490a0629486f30cda13cc138827f9e963ce44d0427192a600ec545425f80ea097a030c27100c109de4608f2710ed09ce4628f27110109c6002839f00ea13240d885150a060f747fe8c4308621182030c4a500ea13cc009806107c233cc0bbc0c1162d059e1ce816680c314a4379866d0de21d2c6d6800520b201d42798861118605dc03080ef05160ab476d8d3884bf21f412ec8c102fa214a126d05915ad08de4ed84b911a508d64dd8f71128901863a58dad0a2a144c14a8fc509ce01820facef703e908c627a8b8a84530e2c1c78a70844b12e45ad42238762093210ec121046d086631682e2841f06c4360420b869e0fc2104c4a70b25080623e823080830e2402041ff80ea007a0f2c38b04e507261d785f48323189c22b41838c5a103a09cc51103c9030e1d683af1385017e3168b8a80330e3c1c68988800b001400c805f015f18b456a405f95560066002805f015e0844316892d13f618841d6862d17162c9c279813d003212e45b840af9d92017c002890713aa08441dc8621161e04f40e48018800b02bc09c805f01862ae4286800515aa0b3452240c3937e271c4e2850b059a00144d740bb9b7a16ec7d58f8b018602ec2cf85a3062904e67788191015e060c28585270dfa1b1c0cd80050271060e0c883ad015e017c4fe850d07c201d40c141919d92064204bc075012d06460c881e787c2228a057c0af03ce14341d781ff004e149c37886fd1b5a1b1c0eb813b11de2f741d784a1040208741948a9f05722a52100c621154107fe77880af03ce07fc310850d0a4e1bc46d68bdd0dfa1b1c0cd800514b107fe0f383e1108507d6331890e83cf017c4f2805f138602bc02f8005136e27ec00ac3ad0029025e04b88a0815f188405781908387143476485270de236b40e186f31b6208047008b111e4e29420e1c9031c022c22057cec9015d003e32d800e8323017c4ea40af8a1a149c3788dad120e3804587405f80be01ee068821080bf11f40f380750322009c56a81f500f60bc405781c30a16116c02f85270dce10aa0e1cabd0e0a291a057c875110a070c446407b80f602bc446850b03fd07d6310819100f6222a0c8cf6301a207d427a807503ce01ec0c886bf0d8a36c435d893f0a4e142c44085a7116906460cd819083eb079c03a820903ea23144598b4f084d0826310807b1181081e1668f270b4e134421b42019206242416688e083ff01d403d888310ea221441c8333071613020facf6300f5079e7b1807b1145072625c8b308387142c16640158b4e00520cdc3ad14ed025e45282cd10f1020604b81e080f701d40408a61033601ec28586130422069e1668b5280f701d40408a61033601ec1088aab01a209144ea407b80ea02045aa8ae50bee17ac03d419b967a020603a808104220656778813902f22e343828bac82732a2c18b8a8c810301d40688ae50bee17ac03d862d17162a2c56a824513f501ee03d82bf1ae6184c15781391ade08b46b580810b2e15b42a882070b5e34b438f868b03f607f46798033066a3f94660419190fe20dc169887683072d3c6ac40b59b660de405a854882ef3c5c79783bb10b1059e1df83f882c7085c69a412f925a189c497412995ae189c56a4127947a189c51d411f96e6189c5b840e58c4e2e2a02cc0590c4e24b425a8b96814316f403740998c0a026203ac2ab000901c6225804900e20282024c049008a11ca038c07100ea3c42069c51503c2058c05140cb9a1e329c6588183196d024e27a84f3122d01e66f28f3304463cec2e1406b8a1a0fec2c6402789ea13cc55d4005800a009c02bc8a30c5a2302013c00500d6009c10885171e822aac0688ae51bce015c4ea406b800a009c31682110a2e3d0456a80d115ca379c4fd80578bd617bc1bc8391025202dc8114041872a0e4c4bc402f83360d6467d4027800a084428b8f410c42009c5558ae301a22b946f382a90bde0d5c03c802f008228841968b0e80833504697828b19f6389c0c88ce0805f0014108862105520d5c02080d10a2e3d040138aab0c0a275428680db0b1a36b4378802f0896140c09784ed007e066c21e8cfa805f2de47108522804f18b45938b0315aa) (q (ReplayFast.packedGroup 6 0x2d5416281231eca13646dd80ab0bf2088400040ab87463d6c073837705ae0aba02cc0ab0006065c14582dd05720f0c7828231089a09bc1a180590986049c03e816316510b7631389a10c4e08c4226801f06860804593428b800608440cbc19704be241a0cbc25f108624b448a8f3905562392055c0ab02ff006409740ab803205fc002801f108602ac0cb828a81570eec27b8f171f4616ac2d685e1125a142c27b85250de619b47ac904b015505fe00c800509ee211c48c89250a12149c379866d209605fa055c50b09ee14943798db11e2e180c0d6839b032218340a080aa85ab12bc2538920851712bc496413995e604e447d417f813624c2001c003152a000c44580d100062b5456b817f12c20a2c16282d1813623ba145cad509ea05e4522417f80762ae2001c00302fe07be3168b0282ff000c0bf81ff075a1cc4581417f80060f4c52484350d7e36c40f78af082e7214c1ef817f116102e653c84b314cd000e0b9800301720b141e9805704be210a10cc8c110fa005445840b9800602e44604173800623041e98057075a05cc0ff8509071e40c46ac417391820eb41e98057071e0f6c35f866d2062214c1ef8f1e81730344461817310f9000e1e980b9000601ec1d683d3051608642e282c51b7e0b42145cdc109b236ec1d181cb16f23cac1e982c5066a0344157835105a22b4429f80011be24114595817914b5000e1e9807b000607fc14582d3875a1cc2145c509075a26840fbc4f71fb5000e0fb831701a2000a0fbc3ad1af60f6c35f866d020b2a2c7b089a081730f4c0fb807b017204141d681ff0a120b5416940b987a601ec08283ad000a02e4284828b05ab13d41c78e07095e0344497428b817214247828ca501a20a2c28d8b9a85a703445d6423589e23562082c62b1e0a001408241f783ee08d406889a2851b18b44d04235875a18ac146807508ca08d2146c62b1af60f6c36286bb000a02e4465828d09ea26820fbc3d305a607fc03d8509071a13dc0fb42d387a601ec1c684f7075a0f6c6d486c50d76001405c901717b50b46789891309550b3e27b862b076219ca165c8b90cca225a164c4a716f5000e1d68d7b086a1afc336869d00060b244ab814d14e50b267b0837b13150b1e27b863c82e718b40cd86c50d7618b40b942c3828e0b547a7424384862e7215dc171057500460088132857740741a54291823e1d3a130cad3164a085c51c424d975217e429e8000848712c45b5422587a607b457f422383f2285a0bfc4ff02fd02b615a80ac83db278c51a400f801e04520f5c1eb03da1aca10ac5e511fd020628c8080840b090c35e83ad06620f520e1c205066e1a741a041c1938240941bd410d875a0cac159831f0429031627f80c50382386a048c0f90121026e04d825f0272017e02f8b3c819b13d449f409ba0b2006600c84f502722e2a00cc1c302722e3400c8139000a2dfc25781831715006609c8b8d0032026c09c800516fe0a3409886f10e96279459e8665044a2c6204dc00502722dfc14686f10e96199458c8139000a2dfc09889e507922cf4130810c803304e4126809b07a604e406680050272026c5bf8b8d003212bc1d8850b1c0d026e09c824d0136070e09c80e4813704e411181c3167a261c14686f30de21d2c5c68665073a2e2c04d8b1883870a34379866d038503960728b8c842b0e2c1d683d48273097c1488005042a03443168ba109e604e44fd4291852203441488a4d000a0aec00f84af04be13cc4ea805700d62aaa15dd05905210a4e0fc82171a450a46149825f000a13cc0698211052212bc28482ad0836049c1888efc8573268431389a285230c4c148429384be0aac1084291858e2e92146c5090b9d010e021888a85170e2c1c78a8e85070e2c1c48a4e8503406437e427f86fe0dcc174427790f23dc4428427187920b3a12fc005003e12bc11ac4c71acd08961a1844c8447001400f42219e2a2c3a098c3bd027d010e1dc813e800b025c48a8231012e0014021813100ea088404b8223000a088404b82850be601d45c68a6f100e279417e8b8a844708a44f28b190a1a0ebc18342218462025c59e4043808603320e1c9871e0e2bc2098c1e30009025e00281e3012e234c00280430262025c097419591ca3dc44654189871617b2098c09700ea143447282cd1259025e0028a4d0462084404b40d3951a189c5454097812e145c7a08004817702ec0c4409789e6089404b86f31b6201d46ed40978de636c403a80d30462310c3788dad0a1a38043a5823500ea001414a80ef1f8a04ec06a85df012e04c40ca81c2826306c41108dd702620e8c15a8292812f1bf436386f31b6201d4002809704ee2d3c1108223067a21c211ac4f3046a08967e5850d044908d603a86f30cda097c43082351ba209c212fc6fd0d8e01d412f83af1af60f6a12fc2310de619b403a8d7c84630a940024225a036149a069c0d3175907be5818f271495062680d8fca829f0e2c499413186be351c098833b1c89034e7938a8c817714347e540618aea02ea002c00520b20184094800520b2034c5c680d300c200141128075083604bc546840b04b203041e1851903de268c226814f03c20ab419480590276062409341ef872e07bc2d38bac844b018406980750836091454641ef9ee2031481640d381a6039403040d380c2189c309800501a6) (ReplayFast.packedGroup 6 0x2ee21c83610d8a1aec52680bb1f72279a08ac267012d00c604b8007069e078c19480310a16044c52689d88227078c16383610d7e03e63368a4d04a101764a084f703f900ce6bd81c880630b4429286fd0d8e0d840f34021857e025c003834f003e0d1c19481e3050a29342fc8cc1000200840ca818a80430ca40b88d670706067468f8d1501f2017424280311abe3a4469c83010afa087c34786930cb20bbc0898115029213dc2298021006507f64a0886513aa15044db41e7936224e442f41b796162c4c2788221200500ce51085090ba60ebc66282d9028e00ca0cac195161e19f45aa419586c21af46d686fb0a562ca410d8b26831727f44ea89cf13f6179484141858a1a3ef429240218a12061429286f10dfa36b436386fb00422c3a0c2c4390a4a1bf4363802113a902b6027840480670e2c5014007800e33040198d46800f078c04b80070356048c52685d3030a1bcc336818a800f12940f18a4d054a001c056418b83162822056c0971982351c4d680ad034204ec01985d3198a0ef41da8a1a815b143404b812b0246264429286fd0d8e00cc51085d51411001e1528097015a0ad41e38a4d094a078c6608d47000e04ac25e81e7034240243a18d530276357c20e8f8f0a4a1bc46d681b7006709046b540079886025c0568991000e057c25f40079a8e330461f82f1094a0afc04b81710342347c0ca838705c20b7c6bb8d2d0ac200cc11d81fd0d021a1c25f865d0d6211f40038e47067d05be37e86c702de3edc598416f939a294c2ea8b06804300841b040239e56008c19a816e83cf11a40f341b7935214ac50e4021804226b20cac2b505ea0832010c33100422c9a0c5c9491ec221c20bfcb410cca2c2204dc2771141025e15f806f013605fc0c5829f012d062e04d82bf00de310c0c58c3f1b8d062e04d81ff02fe0afc0378a4d036d05fe0bf825f057e01bc526821082ff026c15f829f00dd026e15f806f149a05fc15f806f149a0014137809b0316405c48a892d02fa3c14465418b800a062c804826f0136024c29286f30cda3c1404d819484df0afc0378a4d01360afc037828503160014652826e84e70b541e64097812e241a137c26f11a640240d78525125e1bcc30183bd1b623c5c6c18575125a23941cc81910c1a05042d0855907d509be27a84f1123d09761c58a8a84a325144348f4b137508561cb902d2021079e6d3846b05d506de23e85f9000208544974195832a24520c5c2bf03c601be037809b03164164097418b80de059c04d803b0006234c47f86fb1b5a1bc4072c5090126149a04bc62d125901be137809b02c6000c469892d05b6210a01dc01f002b0054072800302c600ec03a9059012e09f482c80750772143427983e1031621fc42588810736052c6d6874b03b2075c7e28323051204ec2ef81b700dd062e27983e104b9025e0b180030076416403a809708360914069409780ea058c001803b09e60f8443e816309e6000c01d83e1012e3cac05b8075024641641dc81af069e0e7412c81e70c0623040c58f2683cf2314139860103170e642d381e680df01bc43b403b84a201d482c82b104ea062c28582e910ae00ec4dc42e982fa3d5c43342b1a0b201d404b834f1b82048c79580b7204e02ec37986f71b62194c33f80f7010606ac0d0848f1fd909d642489331e72250a072c01504ea4164072427d8a1a0ae4069827d083509d6002816304ea0ba46e084ef05610ba652182b187c222c2147cb290c4e2c9a13ac00313c9094682c840a8453406c7ac4219813624420f3c73d0e8a1acc34f82b1206609d200ac015003d062e4ff89bb02fa251200ac163002a062c10c862d00be079c0ff8a8a843300540c58163045207fc27983e1043108a600a818b02c607fc28682290be222c20c5c01502c6062c02f807514c2079e1228056831700140f384bd002a14341288b3d05d2062c0a5828f16a90ba65a9897702fa2982173c39b0a1a3dec66285251bbe00da128cdf90009079e0b18015168a079a00ac00302c609444fd807513ca00544db42e584b23ca216ec9d50c5a27ea163c4f509ee250a0a7ce07058e053a168c4f709e224ea128c00313a905de0bb89e482c72a54048c2d101222b5400189c305561434522825112c2058c522888b05af14347ab4251869e2ae4166890d025106066e084df024606c41a7839d077e0ad40c08eaa812302bc00189c315560b4456a8091033310344b04091812237e45604091804212cc558403780c602440de400f806e003a0c9c38b20a1058e82c8128815f02bc555402189ea10ca001c0030042064c54a81631555016682d8058832703440c9405980b22b220c9c021003223ba02cc5f900022b5c2f28a9e8043008415582d68043008402c88908043008402c82d720b20b12010c02105ba0b5c7e78059003e0b942848f571495008616b82dd00b20e041cf844d06a62a74173807d0042064c0cc825085cf28045098f39141d0b964a5896b1e72259216ec059013623e216bc05900062b8a162cb050c4e2c0a157c8a3080e2982145c40715150166068805884df026c48340ab969212b4598405980b2000c0b180aa82b3080444d40ab91462d5405583bb04de01d40ac8211051505662ef815904410a2e27b86a484df0844055850b1eae2982055c1630155065e253898e82c70f0c79a40ab92ee)))) (q (q (ReplayFast.packedGroup 6 0x1afc21a8ad480ff00947e78977004a00840f1800310a6188404183610d7e19b46d88f21020900960f1800300420f4428f8db3003e035410486f31b623c8401240218042026c27b807f1f9e078c00180a1014a142c0f980b91eae297205cc2cf14d102960528b4680ff026c010807f0172142c06c8f5714e9036682d80d90402295206ccf610cd61d2c3328b1c81732e4c53e85091b8a3d6203fc1e30006026c0d68021110e22ec03f887a814b29f46d48ac48143008445b409b931e008627880210142026c285800f1eaa13ea04dc007013619b43798209003e3f3c5aa40a1804213c40f1800309f619b43798f73000613ec33686bf071a10d456b409b89f6224c7df8a4e8043416c04d80211f9e25da010c4f11346142c01085250de21d2c00f866512dd026e28e8dbb03c6000c04d84d309aa142c4ab8971021a258a04dc1e30006026c1c4823481370eb41d8896281230e2470340898cca36ac06c4083865625ba03fd05b1172225c14882ca80bb1484378874b16a61bac03f40478bca25ba012c9a105162302007c1e30005001e023805d001e0afc0038003010600944fd4083857e026c007c00f008e01766fc8096806f2a2c53082db10f9003e15f80070076003c256805d012200dc04483990a1202840414089895a2dc2041c8530be225da01bc2bf000e00ec00784ad14cd003e04b80471bf2290c02380971bf20afc003803b0a12149437e86c70de619b404883b9198a050c3788f7b01be037402e804708a6025c0b88083033625dc53180371fae40443fd800e81070ee415f809702e2254c5318037037a06fc3e6800e80bb011c15f80971f76001c01d8083148612b41ce80910772114c284817101123c2c2e2805d0142268442990130cea3f7a02eca8b12a60e6c02e8dbc81133eec2568089014225bc33e8206814302ec455408994860f8443e4083812e011c7dd8a43057e001c01d85090a4a1bcc6d880910772364404b839d008e3eec229817101063c2c2e2808920262302044c87f10961d5c1734083877233140a38d91113a02243ac82e6808f0afc00380030076142402389b713f60b344f2404781060afc003803b0a1211f404880470142119c2538ccd05b62e5a023c047168a14e445740a1857e001c048803b010614242928d910dfa228c363819b10f9020e15f8097014a001c01d80910142020a052c4cb1321028623e800b08ce129c1228b7681070afc04b800701220ee4041803b08fa36446628853027612fc1054089877233146c88147109d020e15f80070076142423e8003011238b404180a4811313dc15f8007007611f404880970772022415a8347017202ec2338bdb198a1bcc37e813b0cda1b1c7eb819b0206228c1ce80a0817709e47ef40b989ee11f40058d9110f9029615f809b800e000c4db408989ee0ee4044809b05ae226a04dc4f708fa051c66282d708cd02261dc847d00163644662814710ed020e7ac886480ff05fc59c405d8e7a1d1c6d6864303ae00de6d68601035e07640f5803680b72d2c0a38b10800f0a8c003404789ea13c453d40299eae228a012c94102fa2792010c197132d002e0128a80800f001c7828028800f00844608097005204ac00580070042228c1a784a51d1e17140f1804710ca1434818805c805300847568006804300a47828097005204ac00384a50016011c010850d00b60d3c74785c500fe3d5c4d0407f89ea01766f4901280b7004c02d8976808f002c1528a60806713d427b89548053001c005809700520e8c710834f07820f92014c007004202e42868f57011100962538a788043002c0f182a513a9001e0058007054a228a003c0071e0a00a2003c00b000e00a4012802116a5009604b812301060092010c0210a1a13d429286f31b621bc46d68097000e00a4019800b149a298480985c500ba0464023819f1acd011e01981230746021c7a4827f06ee011c6da80a50a6a0c2414d405d803e1bec0db403382460e8c15a8347010d00a6010850d00160a945308f5912ed008600580070106008404b812303c62754012d065016e077a010c1e3136e25047ac82290a0e3d02005c00b1e0a00845bc802503262a2a010c3d303c600ca005c00b00420ebc0b940218016078c432400b8016290c6bd90508017002c1e981e3012e0b1c01083d3128226dc0fe82cf135a08bc4fe4021894a025c716812b13f601744a089b7065240bc2e28e8e801735ec00590311c8e078c4338183149a21a2005cd7b0042002c28583d303c600a400f8097022626b41178945045226ea014cd7b0a12002c010ca431c8d002e0f182c7029e14941d880f90de5001e04b8007068e0d3c19481e30042129400581231b82068c277813b006601fc0148b0e80ff14340e4838f04b900ce4f289fb13aa26dc018c70510c9002e01084a5012e001c1a783290062143404d812b034604ec01988a300fe025c09581a30276004c00580d503a9026e0188021012e001c1a783291c4226442868faf13e100c604b8007069e0ca40f1805c8043025c0038347069e0ca40f180310a1a00846e084ef0a4a1bcc6d88185144233040b7808f20010086010809704ce00c42868097000e0d1c1a7832903c6264429286f30dfa19b436389f1144233040b7808f013500c60108097000e0d3c19481e3022a00c479580b70176275c4d8817b13a1) (q (ReplayFast.packedGroup 6 0x27ec00585f105422b52018d05916a50036006800b00424164483884311ca1c1448a402389ea002c021401589ea002c1f0400d80160084496400b801a0344005802305b9002e005800d80460842005ca4d001600340b1802300ae16346d686f103fe017c279806b01bd002e526802300ae00340b1858d1b5a1bc40738015012e1434018806f02460e8c01b80b7144e073c277852300be0914005403780460e4402b40318046015c006816301ce00c405d8036804741640068023054a000c20540238046416415580d28047018c006805b012e0a940b180150062074482c826901760ae41a7839d02463cd41a4802303420ddc156808680c7416420d405ba0b20034162401b80c6045c10e805b00360152031c3f501520ddc1d281c706ce0f7202dc51d0242045c10e80a3016900360068211054a0034108800d02520ab40068019025e0afc02d839f00c60aac54e800d0692049c069828f00fa0a4a02dc2ab1486016c00681270572034c0fc839320a63d2a031c00d0032016c0068127081604bc2c680db0cee19ec33686a30556034c7b0806305720a3c04dc39f069101ae28484ad0a45016e20d800da0b2034402b82dd1bce2934572869b075202bc2ef800d00b601d4530824500bd016e00f80ab00b601aa006c62d0712026c006405b899a13d402d825281cf07bc57140df966218b45b840d989b2073206ac0291229033601488d281730e4c379873b0df90286159832d014102ce27a838920a10296002821881430ed4161409d87a607b2037c28d12ed018e1d982e480c32d4415d405d83ea12da00ac47d002900f631680cc8077058c5494033857e01ba018c2bf007500660b88018805305c412f40259eaa412a010c02920b200c40148021007a3eec4db803314de017428685270de21bcc6d6874b0cda36c401289530f8a2a3482383bd088203bc14a8fc5020e018c030405d951600c602e8031013a05f42868f571161027602e850d00623d5c4604031813a13d402e8029007a3eec42987810062081a04ec029007a3eec4d0405d805200f47dd802100ba4164014405d93fa142c4328f57128100f601e8a7900ba1434278803d000e2a2c2118a4a80bb00844db803d8052416401e805d013a204c5cb8b9909ea00c204ec03d004227a202ec8b7007b008401e89db16e214341668b5a807b017401484f109660274035850d014200f41528ad481430a940b1409d800e12cc014802113f6272401e850b046d0176010800710ca22442868f6f007a2302014c02914c200a401089d500ba14340d3405d80522cf2018c50d07c20bea014c02914de00c428684f300ba149c1c483af1a650176014802480630174014c031031200a2018c0310051026e1958b268053026c014802113ca0ebc04e85990b8a0b8c5c5409d800e175c5788b771aee17345c5409b8136062404d8031804200c44fd409b96fe00844f28b8b09ea026c2568b5a81370e2c7234095894e2dda044c59b0b661ad4392407f85320822027c4f307c100a603f8a61011201fc027850d0051013e03f804e811325dc03fc09500fe10340108177002633ca03fc0890a1a025427b807f0a4d0256010885300260254003809b129625341c485ec81370e2c2f68986812b05dc679407f89ee1bcc336807f1e3d0226010886481070574135405d804226da027c02113a901366d6874b047e0a52012c007149500860079059001e0f4428f8021000e187c2ef8025048e049400f8dbb03c637ec729903d1e8a02a411585090a6e038409d8e57009a013c71d820308ee11142528227090e190437a8cc304ae0172012c00f07a2187c00383a71bf603a41e88f5b07a218140d98e53203e054c012407f9c0a0f7a02ec5d30a41009617f82bd0165003e00780251f9e007a012c021001e007c25e844b02b609ac0038f5d01c202547b181a3034a046c04e8356801f00840078fbb00fe01740f1905b004a000a02ec07f001e00847dd81e320b6000c23e850901063b24055805c810705e4044831709e62c6a03fc00f004211540e583871f76078c82d850916aa2a8c6ac402594c2022452c400f804a003c284800700fe292c43e81f314dd01fe27b8007110229cc527806d83e2149a012c953001f003c2848f57004a416c23e80470471009600785091eae268a007c87d1186003c4298025035a19943a7811f03c6222a012d05b11350086010830b004a007c28481e3172e2ddc03f87470d762de4036852100163ce4233407f9e4e29e2012c0211ca604ec1e8830b003e187c2ef8dcb0c821bd41044021804222dc0128b9716ee3ce453c40258042078c45b80250a1601b65208ab5059a2b0a012cb9b14fa2dec79c8ac480430084003802503c6000c03f801f02b6175c073812100da0134725407f8006416c253850b09e2148401e86f10e9619945934025804a01fc7e7836d1682229c5328aaf1e722d5a03fc01f0a12129c0f18137000500960038283004a007c7ae8f5b06da3d8c06a83a9000601fc1ed86bf0d8636c432980f31e422a3c0608b8e80ff01fc462402583c6129c28484f120b62a8c012407f911a0b0444f4025800e0a0c70340218042009403f8fcf168501fe01088b7003e263c53c85091ead00960f18021116e29e44c784f71b522b02010c021004a3f3c6fd80d500fe0abc03f838d03c6000c27d88e30cda) (ReplayFast.packedGroup 6 0x3404d802300022b3c1cf82bf08fa41642fc8021055a2a740058d810036000400a40238002413a010c0010ab9006e1dc81af072a18040a382b30bca3d3c0ed86770cf619e431b86a30d560a1c1864019875a3b647ef401780022b3a00ac22314ad003e0008b94801b000445e400b800222fc4fc8ad304c228e459280db0141001e0008ba8800b00045d34003969a00060038019001a0004002850b0006002c47282cd12290036001892c800b000c043400185420002001c06d0003001c00c8001001a001c005800303fe001400788ea8007000423e88ef0002003400380588003001c00c80010046005c00a800d0006002c46581f31229000600d800b004200347e78023002e0054001905b03fe001c00582010bf2000402381f31631008e421800d002a002c010905b02b207fa00dc017002a142c00680030036290c012401b801a00dc0014017801a008c00d801f073e0f0c001800b0086005c496807f1239008e0068043002a000c2858093004a241a00dcfcf046100560038019010e005400582ab00410056005802103fe0054169806e802b001c00a892f000e002c01081ff0a12006c1d681f71349006e0058021001a008c153905b000e28fc006800b00fa2cac10b8d38802b006c00a80868037006c0068003000e002c002801f00fe2e6200dc01b002a001c498402580160eb408e401b8016001c002801f0a1205d40068003004a0e2400d83ad000e002c1398e06804b1474003800b00460f0c72681e101c224c407183f50041008e0038b56801b00344e1800d004600cc0138941005200940038019106900a6003801911ad00960058029119e07cc4664023804e00340188023001600840ff850909ea002c4f28025128100c600689fa804f0034013800b0199009e01383bb001a002c01081ff13f600c47dd873100ad00c64fd800b004201d40ff83bb09ea002c0108e2d0e6227a42c38d8313aa27242f28181139d009e00680888047003443240158016016a006c023002a009c00680970146058c003800b12c6098c479400d804e0054005804f014a009c005800d00160054013858d1b5a1bc4018859101c900c601189a0804f222c01180150062025401e8097001640c422981311066009c41f403d800e006442240158a1a002c01081ff007a058c00a83bd15aa13d40488526807b00f4005804f17160b6c00580210556015a01ec88b004600c402f803d1181009e1cd8603077214340d7800b029607ac013403da062002c01081ff02e2114c429875d1162009e1cd8603077214340d7800b029636b43a5804d052a03bc30c861717b60644173814501ba16b42d585e10de6168c03583ca804700c4011803d012e005400588ef004e04c2048c3950c0614340d7800b0de21bcc3a5804d03d636c430c8617032218342f185e10b2e172c1e740238046025a043c007125d008e01880871f76002c011804f00160352011c84300462302043c0870016013c0488b3d04262e2a048c00b009e001c5c782db1681021e00588b311460dd4460406f800e2d5201ec16300163eec55583890bda2ae2018c0a9001600a4002801f015602440b1806f00160084155816300162de405583bd00622ad43ec8aa71586040401e81b508821a942d1859f0b9215d41e7403182c6002c04384a700fe00c45564091800a007c1de809081572de4003800b0156058c56c807f158902ae003800b009e0b246c840a9801602ac01082ab015102ae002801f001600a40198841107601fc42240a9800a22bc00588c108ce10cc45140a3801600a40b188e703e6231a04ac00b0052001c48c88f3009e211a048c00b009e036c04a8b791ef5022600389fc810f0ef4301850d035e002c27884a7088e360c7bd8f171d62178c06b808880df23a403f88f080d719b41c98fef0282043a031c20f003d017e00388c28063002c27983bd0a1a024200ac00715ad003627a83e0800f0034005805f000e00541508002802b29340068163002a0eb4005805f000e07fc398800d02c623044fd800b009e2e2a00ac00d02c6416401888a3002a275202bc00b00ae228a02fc06f00d6018c006805f0006002c01488f510761c1415088de80df01bc035c00d00be000c005806a80bf00344e4806300be021c04bc005003d021e1d7800d001601bc27a813f11f101be006813880bf017c036c00b0542008202fc00d02c6002c01081ff00c6017c1d6806d0e62272a036c00b009e0b6c579406b8b3a0082031d059001a2b8a02fc00d1121016e6f780208087002c00dc01b004100de002801f0a12290c0058977114601b459e40058016001403a8020801b002c014800d008600dc27a9059001607fc28489070542149c14088ee8087010c150800c8087003402d801b008600dc005800d00ea007c28484f500be0b4c4b080251571017e01b800d00ea007c005850909ea214c44583ad0172149a02dc043001600dc0068075003e01fc02d8def15820f8c45b405b808600dc00580c300b6017c16d8941029a279202dc05b006d017e00581991385016e00580b310c9010e005803720b2003403a801f00fe2d0c0218def12ed015e59e804f13a9010e0059059006e003403a801f1146142427a8025167900de0068075003e00c401b80430b3a2b52021c389001610d436286bb20562dc201bc031071201d400f85091182))) (q (q (ReplayFast.packedGroup 6 0xa412c85a7042a00ca01bc00b006e01d47dd8076806f002c04e82ab055a017406d803701ea022c0359059009e070402f40378016036c1dc82ab0c9e19446d6869d13823ed40e9801f027a01bc310803706f600fa037c00506f601ba03bc2ab0072027400280b120d200a2032c6bf0cda29b404e403d811e00f201dc4a900790076032803a802300740084069811a00f202ec1b900d1016e01c801480b31a44369402180420c9a02bc1510cdd015626380b31a7d0006000807b010e044404a4001800201e402b404d846607ec13686850e321872023c6050422319a020c04100fe0e3402b403b8af23a8200dc01b0076140c2258009008e10ec00d8009003201f401d844b0a060034023843d02d20d6403a80b508fa03441088d8b1b1e341c2bb806708221b6c34b8d8f007a023466980a7045a3a841258d86808f14640d984ed01320844621403b8036002403e80b5003200ec31080b10bae0d64264805d1b1900ee00d800900fa0064264805d042202c4792401b9ec6006c02a803a8037027400d800500fa01d4018800d065e00ec1e1803d017e0c6c3388653011a03c40ee818680770014006801900fa078c7b1804700ae021c01d809700fe0e6c1d6833307aa1afc3368a6d0111011e03e807500fa3d8c0f180050c020064068807700b2016c0268047013630f408682a912a501de0688211000a3d8c0f18003015201da03cc10b01050136023809b06aa013403c898c80fb3f3c03e84bd06160064015407d9f9e000c7ae836d010201f400b40819f9e006405c402b842200aa03ec38d00323f3c055815b0a320eb411e83d50d7e19b400a84fb001d016602c80a080ef14040424069804a01560048032809303dc6d181ba806b32ec67580ed19fd0026004800c80170a9400b4009807200247e78f63089a0ab41ad4009803e002c01a89d3165e0124034839f0a3a0d8c00481c6809300d400f800b07860e7c024816d019203640f04049803e002c03a81e3006a0154153807d13a62cbc03b80a5014609940244077873e01dc07d80090176036203bc08120c901561e18eb7073e0f0c01a8055003e002c0d88df502ae01dc72f80ff09be09ea034c035003e002c1e1839f02da39741f681e080ab073403484d9207900d61e18eb7003e002c0b0816502d6007c005816102ca01d401a80c520ca015472b84c301960d0c06140c582ca00d400f800b00ea038407e80c280d3071c0e68e0300d100261e18e4d00120782040c0c7078603240408e5f0a06007c00580750072030e2618061018302c414b40bb8786410402a40b5816e01d2055c0b50d3602aa05cc027006502ae00c80aa816b02dc03a80030032001c1d880270066180c05a8015017200a4151801704b2031404e40b981720a7400b40b984220eb41c683db0d7e0dac00240b780060ce400d405980b618a402c4001800223b205ac001044902ce0008242816300040c640af80022afa056c0010c7502ae00086988073000401c40a980023fd2052c0011131028e0008888814300044ce409d80022e1204dc00112d9025e0008ada812b000448d409380022412048c001167502260008aee810f000447b408380022bd203fc00115c101ee00088c880eb0004493406f8002295a036c00111b501ae0008a0680bf000451b405b800225d202cc001133d015e0008966809f000451c404d8002251a024c00110dd011e000895e80870004554403f80022eaa01bc001151100ce000899a8057000401940278016007c01f8027033e00ac28185990896297c02484048057000401f8027033e0ca42eb818d005608446cf8d9d000600dc5738b6d16c22dbc1d882f8806f109420c8d96805700fc013800b003e188412a8356804f002c00f80430002175c0c6804f0016007c0238037004e00fc18585171e8218145728de706de0de40268121031e015c0e684db0936020c015843f1e59015e0d881c5066a38bc067812d0162124a026c00b003e068c1ee81c702ba125c7178fec808f009c01f800b003e0c2c0ce85171e822b946f3848d06de0f740e390271fd9010e2cc8f45015a297a01fc00b003e011c01f80010bae06340278001031a175c0058043003d011e005801f008e12f4000818d0bae0134027c2111aed0136000818d0bae010e3108042808f0004005801f035206ac0af81250d32011a01fc503089612f401f40478bae06346a140438d32350a01fc049007d00f60008b6a806f045c0aa81a2804f0aac1508001074a002c00f81cb031a175c01b82110616003401e8017004e009201ec0010c422c345548699055201e41ab8a1f042e361201bc001074a072c019c5d7031a35da013c62115ca0aa42ef800101b6009c1c78b21040a28d2013c00116022c8c51b83890409002e00c800115fe002c1528026806300045904027806200040068003000a002c03d802705462e1451a89f5150a169c06083af038500c6000800d00060014005802700520a8c04e8b850b4e03040f28f268053000454240278542002a012c00113e9002e005801b802a00660008039117900560008afe80170004005847d002a03440054015a0b60932005c00113ea000400a800500160f4c10883950a2222f42f88ace802b00044fa80050016003400083d3072a0afc56780190d361a62005c003000227d40008fbb057e00142eb818d0556) (ReplayFast.packedGroup 4 0x32cc65680bf017a158c1ff8e0c800f000c03a804f0156342c003804500d232c2003c003007202ac03a804f1a16004403485e68003000c000801b015600e41ac80071ca605b403a80b3098e01a46648cce800f084401040038072000c013805b000e00cc0558211007d001e057800101590016526800d000e00cc002801701b60f9c04e4007801a008c00483d3001a00e4013800f001a001c03a4009801a00e40078009007a010c01380db0126001e03480f50c9e36b40034009a0b200cc0068043000a036c1f38090800f00643028e73003e018c310843d005d000634d80070002416c00c8009001a01d470280130036003402784c700d202cc66c80591945001e1558001800e00c40018019002a0004019855f00090006001800d000209c4014800506fa0272018d05b00e9000601d803120b63d8c000403b82ce00aa018c00900570064015800f806212fc00780190181003e018801f0076003a000c0b10986000403080748063001400c90590c42017403a802700660054001800f013e00c202ec0b10bae02dc0b88318806f003405380371961013e027803280b7000c019800d015629341c68017075a01941ea404f8212016a000c5d7000204d468b403f856e027201ec00b001900de01e806900d9002e01b809d0556001427e800b03d2)) (q (ReplayFast.packedGroup 3 0x954001807501560154000802b000e140c00180090a2a01c2004c0ab008e00141168001000e000c015847d0a0606c40318ee1086210f469e8d4119f615dc03384110db61a5c00e8d2f00e63f9412d40058156000c01c835f006d0006001800100ea01a46608211000a0092003c003007201d40198041009e001c1af800f0022002402b835f0492093c0348049197232b401a8cbd195e02fc0264009800600e400480750002013c003835f001e04cc15180ea8023000c03a804f000e00e41af8059001d00260158453000601d40198039000e0d7c004804f001f01a412a8ca6801300b4116804b008a014c02880691942) (ReplayFast.packedGroup 0 0x3400580050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23498 : (runProg 6 (evenMask 217) (s23498,get4 s23498 0) p23498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h60 h80 h88 h103 h104 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u120 (R u104 (R u88 Z2876 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2882 88) 104) 120)
  have u116 := (R u120 (R u104 (R u88 Z2885 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2886 88) 104) 120)
  have good : Claims4 f s23498 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4579 u60 60) u100 100) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,Z5314,Z920,Z920⟩,⟨(R (R Z1759 u100 100) u102 102),Z6200,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u65 Z130 65),(R Z4812 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1135 88),(R (R Z5496 u60 60) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2198,(R Z6632 u116 116),Z2198,Z2198⟩,Z3488⟩,⟨⟨Z455,(R Z5000 u126 126),Z455,Z455⟩,⟨Z1380,(R (R Z5645 u112 112) u126 126),Z1380,Z1380⟩,⟨(R u45 Z2339 45),(R (R Z7079 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3767⟩,⟨⟨Z580,(R Z5156 u100 100),Z580,Z580⟩,⟨(R u93 Z1495 93),(R (R Z5805 u102 102) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2615 113),Z7564,(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R (R Z4177 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4700 u60 60) u112 112) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z967,(R (R Z5370 u60 60) u124 124),Z967,Z967⟩,⟨Z1827,(R (R Z6300 u16 16) u80 80),Z1827,Z1827⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4850 u72 72) u102 102),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z5530 u126 126),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z2240,(R (R Z6716 u16 16) u80 80),Z2240,Z2240⟩,Z3536⟩,⟨⟨Z496,Z5041,Z496,Z496⟩,⟨Z1407,(R (R (R Z5699 u60 60) u112 112) u124 124),Z1407,Z1407⟩,⟨(R Z2456 u40 40),Z7323,(R Z2456 u40 40),(R Z2456 u40 40)⟩,Z3821⟩,⟨⟨(R Z612 u80 80),(R (R (R Z5190 u60 60) u124 124) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1531 93),(R (R (R Z5860 u60 60) u124 124) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2743,(R (R Z4244 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4744 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1009,Z5424,Z1009,Z1009⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,Z3333⟩,⟨⟨Z263,(R (R (R (R Z4901 u60 60) u72 72) u124 124) u126 126),Z263,Z263⟩,⟨Z1309,(R (R Z5569 u60 60) u124 124),Z1309,Z1309⟩,⟨(R (R Z2290 u100 100) u112 112),(R (R (R Z6792 u16 16) u80 80) u128 128),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3616⟩,⟨⟨Z522,(R (R Z5070 u60 60) u124 124),Z522,Z522⟩,⟨(R Z1437 u60 60),(R Z5724 u102 102),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u113 Z2513 113),(R (R (R Z7440 u16 16) u80 80) u119 119),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3875⟩,⟨⟨Z696,(R Z5230 u112 112),Z696,Z696⟩,⟨(R u93 Z1581 93),Z5996,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2934 113),Z4322⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4775 u72 72) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2166,(R Z6520 u119 119),Z2166,Z2166⟩,Z3427⟩,⟨⟨(R u103 Z341 103),Z4955,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1352,(R Z5603 u112 112),Z1352,Z1352⟩,⟨(R u109 Z2318 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3675⟩,⟨⟨Z550,(R (R Z5112 u60 60) u124 124),Z550,Z550⟩,⟨(R u29 Z1468 29),(R (R Z5769 u100 100) u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2531 49),(R (R (R Z7468 u16 16) u80 80) u116 116),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R (R (R Z4039 u60 60) u72 72) u124 124)⟩,⟨⟨(R Z773 u80 80),(R Z5279 u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u88 Z1637 88),Z6092,(R u88 Z1637 88),(R u88 Z1637 88)⟩,Z3011,(R (R Z4412 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4610 u60 60) u102 102) u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z926,(R (R Z5324 u60 60) u124 124),Z926,Z926⟩,⟨(R Z1763 u102 102),Z6228,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z148,(R (R Z4821 u72 72) u112 112),Z148,Z148⟩,⟨Z1164,(R Z5502 u112 112),Z1164,Z1164⟩,⟨Z2217,Z6648,Z2217,Z2217⟩,Z3495⟩,⟨⟨Z471,(R Z5010 u126 126),Z471,Z471⟩,⟨Z1384,(R Z5654 u102 102),Z1384,Z1384⟩,⟨(R u45 Z2383 45),(R Z7157 u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3774⟩,⟨⟨(R Z590 u16 16),(R (R Z5163 u102 102) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5810 u102 102) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2638,(R Z7617 u128 128),Z2638,Z2638⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4725 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,(R (R (R Z5379 u60 60) u100 100) u124 124),Z986,Z986⟩,⟨Z1834,(R (R Z6316 u16 16) u80 80),Z1834,Z1834⟩,Z3268⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z4861 u72 72) u100 100),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R Z5537 u112 112),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2244,Z6766,Z2244,Z2244⟩,Z3574⟩,⟨⟨Z500,(R (R Z5049 u112 112) u126 126),Z500,Z500⟩,⟨Z1413,(R (R Z5706 u60 60) u124 124),Z1413,Z1413⟩,⟨(R (R Z2460 u16 16) u40 40),(R (R Z7408 u16 16) u80 80),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,Z3843⟩,⟨⟨(R Z616 u80 80),(R Z5198 u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1553,(R (R (R Z5867 u60 60) u112 112) u124 124),Z1553,Z1553⟩,(R Z2757 u56 56),Z4254⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4751 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1020 88),Z5432,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z2107,Z6416,Z2107,Z2107⟩,Z3352⟩,⟨⟨Z290,(R Z4916 u112 112),Z290,Z290⟩,⟨Z1322,(R (R Z5574 u60 60) u124 124),Z1322,Z1322⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z6807,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3620⟩,⟨⟨Z533,(R (R Z5085 u60 60) u124 124),Z533,Z533⟩,⟨Z1445,(R (R Z5740 u60 60) u124 124),Z1445,Z1445⟩,⟨(R u113 Z2518 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3879⟩,⟨⟨(R Z719 u80 80),(R (R Z5244 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1591 93),(R Z6016 u119 119),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2953,(R (R Z4359 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4783 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,(R Z5474 u102 102),Z1095,Z1095⟩,⟨Z2176,Z6536,Z2176,Z2176⟩,Z3437⟩,⟨⟨(R u103 Z346 103),Z4972,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1356,(R (R (R Z5614 u60 60) u100 100) u124 124),Z1356,Z1356⟩,⟨(R u109 Z2323 109),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3725⟩,⟨⟨Z557,(R (R Z5124 u60 60) u124 124),Z557,Z557⟩,⟨(R u29 Z1474 29),(R (R (R Z5776 u60 60) u100 100) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2558 113),(R (R (R Z7477 u16 16) u80 80) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4052⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5295 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6110 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z3023 u60 60),(R Z4452 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4619 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,(R (R Z5349 u60 60) u124 124),Z933,Z933⟩,⟨(R Z1791 u39 39),Z6256,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z3183⟩,⟨⟨Z162,(R (R (R Z4835 u60 60) u72 72) u124 124),Z162,Z162⟩,⟨(R Z1173 u24 24),Z5510,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2225,(R Z6664 u116 116),Z2225,Z2225⟩,Z3501⟩,⟨⟨Z478,(R Z5023 u102 102),Z478,Z478⟩,⟨Z1389,(R Z5661 u126 126),Z1389,Z1389⟩,⟨(R u45 Z2395 45),(R (R Z7199 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3799⟩,⟨⟨Z595,(R Z5176 u126 126),Z595,Z595⟩,⟨(R u29 Z1505 29),(R (R Z5840 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2652 u60 60),(R Z7732 u128 128),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4732 u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z992,(R (R (R Z5387 u60 60) u102 102) u124 124),Z992,Z992⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6338 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3318⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z4873 u60 60) u72 72) u102 102) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,(R (R (R Z5548 u60 60) u100 100) u124 124),Z1254,Z1254⟩,⟨Z2251,(R (R Z6782 u16 16) u80 80),Z2251,Z2251⟩,Z3585⟩,⟨⟨Z504,(R Z5056 u126 126),Z504,Z504⟩,⟨Z1418,(R (R (R Z5714 u60 60) u100 100) u124 124),Z1418,Z1418⟩,⟨(R u49 Z2495 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3855⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5211,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1557 29),Z5960,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R Z2809 u56 56),(R Z4275 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4757 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1027 88),Z5443,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u109 Z2122 109),(R Z6436 u119 119),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3393⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4932 u112 112),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1330,(R (R Z5579 u112 112) u126 126),Z1330,Z1330⟩,⟨(R u45 Z2303 45),(R Z6833 u116 116),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3641⟩,⟨⟨Z537,(R Z5097 u112 112),Z537,Z537⟩,⟨Z1453,(R Z5746 u112 112),Z1453,Z1453⟩,⟨(R u49 Z2523 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3885⟩,⟨⟨Z724,(R Z5259 u102 102),Z724,Z724⟩,⟨(R u93 Z1595 93),Z6032,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2992,Z4370⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4796 u60 60) u72 72) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1118 u24 24),(R (R Z5479 u102 102) u126 126),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2183,(R Z6556 u119 119),Z2183,Z2183⟩,Z3455⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4977 u126 126),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1360,(R (R (R Z5622 u60 60) u102 102) u124 124),Z1360,Z1360⟩,⟨(R u45 Z2330 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3758⟩,⟨⟨Z565,Z5137,Z565,Z565⟩,⟨(R u93 Z1485 93),(R (R (R (R Z5786 u60 60) u100 100) u124 124) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2578 49),(R (R (R Z7484 u16 16) u80 80) u119 119),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R Z4112 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5301 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6136,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3043,(R (R Z4504 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4684 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,(R (R Z5360 u60 60) u124 124),Z954,Z954⟩,⟨Z1820,(R Z6280 u119 119),Z1820,Z1820⟩,Z3235⟩,⟨⟨Z166,(R (R Z4844 u72 72) u112 112),Z166,Z166⟩,⟨(R u88 Z1180 88),(R Z5522 u100 100),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2236,(R Z6696 u119 119),Z2236,Z2236⟩,Z3525⟩,⟨⟨Z488,(R Z5028 u102 102),Z488,Z488⟩,⟨Z1396,(R (R (R Z5677 u60 60) u102 102) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2421 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3813⟩,⟨⟨Z605,Z5182,Z605,Z605⟩,⟨(R u29 Z1509 29),(R (R Z5851 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2688 49),(R (R Z7786 u116 116) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4230⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4737 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,(R Z5411 u112 112),Z999,Z999⟩,⟨Z1949,(R (R Z6343 u16 16) u80 80),Z1949,Z1949⟩,Z3325⟩,⟨⟨Z249,(R Z4888 u72 72),Z249,Z249⟩,⟨(R u93 Z1287 93),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2260,(R (R (R Z6787 u16 16) u80 80) u116 116),Z2260,Z2260⟩,Z3595⟩,⟨⟨Z511,Z5062,Z511,Z511⟩,⟨Z1425,(R Z5719 u102 102),Z1425,Z1425⟩,⟨(R u113 Z2509 113),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3866⟩,⟨⟨Z671,(R Z5220 u126 126),Z671,Z671⟩,⟨(R u29 Z1567 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2893,(R (R Z4303 u60 60) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z4770 u72 72),Z88,Z88⟩,⟨(R u29 Z1044 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2152,Z6500,Z2152,Z2152⟩,Z3413⟩,⟨⟨Z305,(R Z4942 u100 100),Z305,Z305⟩,⟨Z1346,(R Z5586 u126 126),Z1346,Z1346⟩,⟨(R u109 Z2313 109),Z6910,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3649⟩,⟨⟨Z544,Z5103,Z544,Z544⟩,⟨(R Z1462 u124 124),(R (R Z5754 u100 100) u102 102),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2527 49),(R (R (R Z7456 u16 16) u80 80) u118 118),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z4001 u72 72)⟩,⟨⟨(R Z748 u16 16),Z5267,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1629 u16 16),Z6060,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R Z2996 u124 124),Z4393⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4802 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1122 88),(R (R Z5491 u60 60) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2187,Z6576,Z2187,Z2187⟩,Z3463⟩,⟨⟨(R u1 Z408 1),(R (R Z4988 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,(R Z5638 u112 112),Z1370,Z1370⟩,⟨(R u45 Z2335 45),(R (R Z7069 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3762⟩,⟨⟨Z573,(R Z5146 u126 126),Z573,Z573⟩,⟨(R u93 Z1490 93),(R (R Z5800 u102 102) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2588 49),(R (R (R Z7488 u16 16) u80 80) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4134⟩,⟨⟨Z894,(R Z5306 u112 112),Z894,Z894⟩,⟨Z1733,Z6172,Z1733,Z1733⟩,(R Z3048 u124 124),(R (R Z4544 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4580 u60 60) u100 100) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,Z5315,Z922,Z922⟩,⟨(R (R Z1760 u100 100) u102 102),Z6208,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z141,(R Z4814 u72 72),Z141,Z141⟩,⟨(R Z1146 u118 118),Z5498,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2199,(R Z6636 u118 118),Z2199,Z2199⟩,Z3489⟩,⟨⟨Z459,(R Z5003 u102 102),Z459,Z459⟩,⟨Z1381,(R (R (R Z5650 u60 60) u124 124) u126 126),Z1381,Z1381⟩,⟨(R u109 Z2362 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3769⟩,⟨⟨Z581,(R Z5159 u102 102),Z581,Z581⟩,⟨(R u93 Z1498 93),(R Z5806 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2616 113),(R Z7582 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R (R Z4178 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4722 u60 60) u124 124) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z983,(R Z5375 u100 100),Z983,Z983⟩,⟨Z1828,(R (R Z6308 u16 16) u80 80),Z1828,Z1828⟩,(R (R Z3261 u119 119) u128 128)⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R (R (R Z4856 u60 60) u72 72) u124 124),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5531,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z2241,Z6724,Z2241,Z2241⟩,Z3540⟩,⟨⟨Z497,(R (R Z5044 u60 60) u124 124),Z497,Z497⟩,⟨Z1408,(R (R Z5700 u112 112) u126 126),Z1408,Z1408⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7398 u16 16) u80 80),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3823⟩,⟨⟨(R Z613 u80 80),(R (R Z5191 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5861 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2751,(R Z4246 u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4748 u60 60) u72 72) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1016 88),(R Z5426 u112 112),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R u103 Z2029 103) u119 119),(R (R (R Z6348 u16 16) u80 80) u128 128),(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,Z3337⟩,⟨⟨Z265,(R (R (R Z4902 u60 60) u72 72) u124 124),Z265,Z265⟩,⟨Z1310,(R Z5570 u126 126),Z1310,Z1310⟩,⟨(R (R Z2291 u112 112) u124 124),Z6793,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3617⟩,⟨⟨Z525,(R Z5071 u126 126),Z525,Z525⟩,⟨Z1440,(R (R Z5735 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u113 Z2514 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3876⟩,⟨⟨Z714,(R (R Z5232 u60 60) u124 124),Z714,Z714⟩,⟨(R u93 Z1582 93),Z6004,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2942,Z4346⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4777 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),(R Z5462 u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2173,Z6524,Z2173,Z2173⟩,Z3430⟩,⟨⟨(R u103 Z342 103),(R Z4961 u112 112),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1353,(R (R Z5605 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u109 Z2320 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3697⟩,⟨⟨Z551,Z5114,Z551,Z551⟩,⟨(R u29 Z1469 29),(R (R (R Z5771 u60 60) u100 100) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2532 49),(R (R Z7471 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R (R (R Z4040 u60 60) u72 72) u124 124)⟩,⟨⟨(R Z774 u80 80),(R (R Z5280 u102 102) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u88 Z1643 88),Z6096,(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z3016,(R Z4414 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4611 u60 60) u102 102) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z927,(R Z5335 u112 112),Z927,Z927⟩,⟨Z1765,(R (R Z6236 u16 16) u80 80),Z1765,Z1765⟩,Z3169⟩,⟨⟨Z158,(R (R (R Z4823 u60 60) u72 72) u124 124),Z158,Z158⟩,⟨Z1167,(R (R (R Z5506 u60 60) u124 124) u126 126),Z1167,Z1167⟩,⟨Z2220,(R Z6652 u128 128),Z2220,Z2220⟩,Z3496⟩,⟨⟨Z472,(R Z5014 u100 100),Z472,Z472⟩,⟨Z1385,Z5656,Z1385,Z1385⟩,⟨(R u45 Z2385 45),(R (R Z7191 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3793⟩,⟨⟨(R Z591 u16 16),(R Z5164 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1502 29),(R (R (R (R Z5814 u60 60) u102 102) u124 124) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7704 u128 128),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4726 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z988,(R (R Z5380 u100 100) u126 126),Z988,Z988⟩,⟨Z1838,(R (R (R Z6328 u16 16) u80 80) u116 116),Z1838,Z1838⟩,Z3274⟩,⟨⟨(R u1 Z195 1),(R (R (R (R Z4865 u60 60) u72 72) u100 100) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z5539 u60 60) u124 124),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z2246,Z6770,Z2246,Z2246⟩,Z3575⟩,⟨⟨Z501,(R Z5050 u112 112),Z501,Z501⟩,⟨Z1414,(R Z5707 u126 126),Z1414,Z1414⟩,⟨(R (R Z2461 u16 16) u40 40),(R (R Z7409 u16 16) u80 80),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,Z3852⟩,⟨⟨(R Z617 u80 80),(R Z5203 u112 112),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5868 u112 112) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2802,Z4258⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4753 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1021 88),(R (R Z5440 u60 60) u124 124),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u109 Z2110 109),Z6424,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3357⟩,⟨⟨(R Z294 u72 72),(R (R Z4918 u60 60) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1323,(R Z5575 u126 126),Z1323,Z1323⟩,⟨(R u45 Z2297 45),Z6809,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3632⟩,⟨⟨Z534,Z5089,Z534,Z534⟩,⟨Z1447,(R Z5741 u126 126),Z1447,Z1447⟩,⟨(R u113 Z2519 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3880⟩,⟨⟨(R Z720 u80 80),(R Z5245 u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1592 93),Z6020,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2964,(R (R Z4360 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4786 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1102,(R Z5475 u102 102),Z1102,Z1102⟩,⟨Z2177,Z6544,Z2177,Z2177⟩,Z3451⟩,⟨⟨(R Z347 u72 72),Z4973,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1357,(R (R Z5615 u100 100) u126 126),Z1357,Z1357⟩,⟨(R u109 Z2325 109),(R (R (R Z6941 u16 16) u80 80) u118 118),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3733⟩,⟨⟨Z560,(R Z5125 u126 126),Z560,Z560⟩,⟨(R u29 Z1477 29),(R (R (R (R Z5780 u60 60) u100 100) u112 112) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2575,(R (R (R (R Z7478 u16 16) u80 80) u116 116) u128 128),Z2575,Z2575⟩,(R Z4104 u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5297,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6112 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3037,(R (R Z4458 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4661 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,(R Z5350 u126 126),Z934,Z934⟩,⟨(R u103 Z1808 103),Z6260,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z3211⟩,⟨⟨Z163,(R Z4837 u72 72),Z163,Z163⟩,⟨(R u88 Z1175 88),(R Z5516 u112 112),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2229,(R Z6668 u116 116),Z2229,Z2229⟩,Z3503⟩,⟨⟨Z480,(R (R Z5024 u102 102) u112 112),Z480,Z480⟩,⟨Z1391,Z5662,Z1391,Z1391⟩,⟨(R u45 Z2398 45),(R (R Z7200 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3800⟩,⟨⟨Z599,Z5177,Z599,Z599⟩,⟨(R u29 Z1506 29),Z5842,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7740 u128 128),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4733 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z993,(R Z5403 u112 112),Z993,Z993⟩,⟨Z1943,(R (R Z6340 u16 16) u80 80),Z1943,Z1943⟩,Z3319⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4874 u72 72) u102 102) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),(R Z5550 u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2253,(R (R Z6783 u16 16) u80 80),Z2253,Z2253⟩,Z3589⟩,⟨⟨Z506,Z5058,Z506,Z506⟩,⟨Z1419,(R (R Z5715 u100 100) u126 126),Z1419,Z1419⟩,⟨(R u49 Z2505 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3856⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5216,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),Z5964,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R Z2810 u39 39) u56 56),(R Z4276 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4765 u60 60) u72 72) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1029,(R Z5444 u100 100),Z1029,Z1029⟩,⟨Z2136,Z6440,Z2136,Z2136⟩,Z3395⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z4934 u60 60) u124 124),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1335,(R Z5580 u112 112),Z1335,Z1335⟩,⟨(R u45 Z2304 45),(R Z6838 u128 128),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3642⟩,⟨⟨Z539,(R (R Z5099 u60 60) u124 124),Z539,Z539⟩,⟨Z1456,(R (R (R Z5750 u60 60) u124 124) u126 126),Z1456,Z1456⟩,⟨(R u49 Z2524 49),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3886⟩,⟨⟨(R Z745 u16 16),(R Z5263 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1606,(R (R Z6042 u16 16) u80 80),Z1606,Z1606⟩,(R (R Z2993 u124 124) u126 126),Z4374⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4798 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1119 u24 24),(R Z5480 u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2184,Z6560,Z2184,Z2184⟩,Z3456⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z4978,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1362,(R (R Z5623 u102 102) u126 126),Z1362,Z1362⟩,⟨(R u45 Z2331 45),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3759⟩,⟨⟨Z567,(R Z5138 u100 100),Z567,Z567⟩,⟨(R u93 Z1486 93),(R (R (R Z5787 u60 60) u100 100) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2579 49),(R (R (R (R Z7485 u16 16) u80 80) u119 119) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4116 u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5302,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6148 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3044,(R Z4536 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4692,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z959,Z5362,Z959,Z959⟩,⟨Z1821,Z6284,Z1821,Z1821⟩,Z3237⟩,⟨⟨Z167,(R (R (R Z4846 u60 60) u72 72) u124 124),Z167,Z167⟩,⟨(R Z1200 u119 119),Z5526,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2237,(R (R Z6700 u119 119) u128 128),Z2237,Z2237⟩,Z3527⟩,⟨⟨Z489,(R Z5037 u112 112),Z489,Z489⟩,⟨Z1401,(R (R Z5678 u102 102) u126 126),Z1401,Z1401⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7298 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3817⟩,⟨⟨Z606,(R (R (R Z5184 u60 60) u112 112) u124 124),Z606,Z606⟩,⟨(R u29 Z1510 29),(R Z5852 u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2693 49),(R (R Z7829 u119 119) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,(R Z4234 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4738 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1003,(R (R (R Z5415 u60 60) u124 124) u126 126),Z1003,Z1003⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z6344 u16 16) u80 80),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z3327⟩,⟨⟨Z256,(R (R (R Z4891 u60 60) u72 72) u124 124),Z256,Z256⟩,⟨(R u93 Z1292 93),(R (R Z5557 u102 102) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2266 u60 60),(R (R (R Z6788 u16 16) u80 80) u118 118),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3613⟩,⟨⟨Z512,Z5066,Z512,Z512⟩,⟨Z1427,(R (R Z5720 u102 102) u112 112),Z1427,Z1427⟩,⟨(R u113 Z2510 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3868⟩,⟨⟨(R Z692 u16 16),Z5221,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1568 29),Z5980,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2895 49),(R Z4306 u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4771 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1065,(R Z5452 u126 126),Z1065,Z1065⟩,⟨Z2156,Z6508,Z2156,Z2156⟩,Z3417⟩,⟨⟨Z308,(R Z4947 u112 112),Z308,Z308⟩,⟨Z1347,(R Z5593 u112 112),Z1347,Z1347⟩,⟨(R u109 Z2314 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3651⟩,⟨⟨Z545,Z5104,Z545,Z545⟩,⟨(R Z1463 u124 124),(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u49 Z2528 49),(R (R (R Z7457 u16 16) u80 80) u119 119),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z750,(R (R (R Z5274 u60 60) u100 100) u124 124),Z750,Z750⟩,⟨(R (R Z1630 u16 16) u24 24),Z6074,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R Z2997 u126 126),Z4398⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4806 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1124 88),(R Z5492 u126 126),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2188,(R Z6580 u116 116),Z2188,Z2188⟩,Z3464⟩,⟨⟨(R u65 Z434 65),(R Z4989 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1374,(R (R Z5640 u60 60) u124 124),Z1374,Z1374⟩,⟨(R u45 Z2336 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3763⟩,⟨⟨Z574,Z5147,Z574,Z574⟩,⟨(R u93 Z1491 93),(R Z5801 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2589 49),Z7490,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4142⟩,⟨⟨Z906,(R (R (R Z5310 u60 60) u124 124) u126 126),Z906,Z906⟩,⟨Z1735,Z6184,Z1735,Z1735⟩,(R Z3049 u124 124),(R Z4545 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4584 u100 100) u126 126),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z923,(R Z5317 u100 100),Z923,Z923⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6212 u116 116),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z146,(R (R Z4817 u72 72) u102 102),Z146,Z146⟩,⟨Z1148,(R (R (R Z5500 u60 60) u112 112) u124 124),Z1148,Z1148⟩,⟨Z2209,(R Z6640 u119 119),Z2209,Z2209⟩,Z3491⟩,⟨⟨Z460,(R Z5007 u112 112),Z460,Z460⟩,⟨Z1382,(R (R Z5651 u60 60) u124 124),Z1382,Z1382⟩,⟨(R (R (R Z2381 u102 102) u112 112) u126 126),(R (R (R Z7081 u16 16) u80 80) u128 128),(R (R (R Z2381 u102 102) u112 112) u126 126),(R (R (R Z2381 u102 102) u112 112) u126 126)⟩,Z3771⟩,⟨⟨Z585,(R (R Z5160 u102 102) u112 112),Z585,Z585⟩,⟨(R u93 Z1499 93),(R (R (R (R Z5808 u60 60) u102 102) u112 112) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2617 113),Z7585,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4179 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4723 u60 60) u124 124) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z984,(R Z5376 u100 100),Z984,Z984⟩,⟨Z1832,(R (R Z6310 u16 16) u80 80),Z1832,Z1832⟩,(R Z3263 u119 119)⟩,⟨⟨(R Z191 u100 100),(R (R Z4857 u72 72) u126 126),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R Z5532 u100 100),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z2242,(R (R Z6733 u16 16) u80 80),Z2242,Z2242⟩,Z3566⟩,⟨⟨Z498,Z5046,Z498,Z498⟩,⟨Z1409,(R Z5701 u112 112),Z1409,Z1409⟩,⟨(R Z2458 u16 16),(R (R Z7402 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3824⟩,⟨⟨(R Z614 u80 80),(R Z5192 u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5862 u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2752,Z4250⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4749 u72 72) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1017,(R (R Z5428 u60 60) u124 124),Z1017,Z1017⟩,⟨Z2083,Z6408,Z2083,Z2083⟩,Z3339⟩,⟨⟨Z267,(R (R Z4903 u72 72) u126 126),Z267,Z267⟩,⟨Z1316,Z5571,Z1316,Z1316⟩,⟨(R (R Z2292 u100 100) u124 124),Z6795,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3618⟩,⟨⟨Z530,Z5072,Z530,Z530⟩,⟨Z1441,(R Z5736 u126 126),Z1441,Z1441⟩,⟨(R u113 Z2515 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3877⟩,⟨⟨Z715,(R Z5233 u126 126),Z715,Z715⟩,⟨(R u93 Z1583 93),(R Z6008 u116 116),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2946,(R (R Z4357 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4781 u60 60) u72 72) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z5463,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2174,Z6528,Z2174,Z2174⟩,Z3433⟩,⟨⟨(R u103 Z344 103),(R (R Z4963 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1354,(R Z5606 u126 126),Z1354,Z1354⟩,⟨(R u109 Z2321 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3710⟩,⟨⟨Z555,(R Z5118 u102 102),Z555,Z555⟩,⟨(R u29 Z1470 29),(R (R Z5772 u100 100) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2556 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R (R Z4044 u72 72) u126 126)⟩,⟨⟨Z776,(R (R (R Z5282 u60 60) u102 102) u124 124),Z776,Z776⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6100 u128 128),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z3018,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4612 u60 60) u102 102) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z930,(R Z5342 u100 100),Z930,Z930⟩,⟨(R Z1788 u39 39),Z6244,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z3181⟩,⟨⟨Z159,(R Z4825 u72 72),Z159,Z159⟩,⟨(R Z1169 u24 24),(R (R Z5507 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2223,(R (R Z6656 u116 116) u118 118),Z2223,Z2223⟩,Z3498⟩,⟨⟨Z475,(R (R Z5016 u100 100) u112 112),Z475,Z475⟩,⟨Z1386,(R Z5658 u112 112),Z1386,Z1386⟩,⟨(R u45 Z2386 45),(R (R Z7192 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3794⟩,⟨⟨Z593,(R Z5173 u112 112),Z593,Z593⟩,⟨(R u29 Z1503 29),(R (R (R Z5815 u60 60) u102 102) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2650 u56 56) u60 60),Z7715,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z4194⟩⟩,⟨⟨⟨Z35,(R (R Z4727 u60 60) u124 124),Z35,Z35⟩,⟨Z989,(R Z5381 u100 100),Z989,Z989⟩,⟨(R Z1894 u39 39),(R (R (R Z6332 u16 16) u80 80) u118 118),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z3280⟩,⟨⟨(R u1 Z200 1),(R (R Z4867 u72 72) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R Z5540 u126 126),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z2247,(R (R Z6779 u16 16) u80 80),Z2247,Z2247⟩,Z3581⟩,⟨⟨Z502,(R (R (R Z5054 u60 60) u124 124) u126 126),Z502,Z502⟩,⟨Z1415,(R (R Z5708 u100 100) u102 102),Z1415,Z1415⟩,⟨(R u49 Z2490 49),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3853⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5205 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),(R (R (R Z5872 u60 60) u124 124) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2805,Z4266⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4755 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z5441 u126 126),Z1023,Z1023⟩,⟨(R u109 Z2116 109),(R Z6428 u116 116),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3359⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4924,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1325,Z5576,Z1325,Z1325⟩,⟨(R u45 Z2298 45),(R Z6812 u116 116),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3633⟩,⟨⟨Z535,(R Z5093 u102 102),Z535,Z535⟩,⟨Z1450,(R (R (R Z5744 u60 60) u112 112) u124 124),Z1450,Z1450⟩,⟨(R u113 Z2521 113),(R (R (R Z7447 u16 16) u80 80) u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3881⟩,⟨⟨(R Z721 u80 80),(R Z5248 u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),Z6024,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2965,(R Z4361 u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4787 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1114,(R (R Z5476 u102 102) u112 112),Z1114,Z1114⟩,⟨Z2178,(R Z6548 u116 116),Z2178,Z2178⟩,Z3452⟩,⟨⟨Z354,(R Z4974 u112 112),Z354,Z354⟩,⟨Z1358,(R Z5616 u100 100),Z1358,Z1358⟩,⟨(R u109 Z2328 109),(R (R (R Z6942 u16 16) u80 80) u119 119),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3735⟩,⟨⟨Z562,(R Z5133 u112 112),Z562,Z562⟩,⟨(R u29 Z1483 29),(R (R (R Z5781 u100 100) u112 112) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2576 49),(R (R (R Z7481 u16 16) u80 80) u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R (R Z4110 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5298 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6120,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3038,(R (R Z4460 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4663 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R Z5353 u100 100),Z936,Z936⟩,⟨(R u103 Z1809 103),Z6268,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z3216⟩,⟨⟨Z164,(R Z4838 u72 72),Z164,Z164⟩,⟨(R u88 Z1177 88),(R (R Z5518 u60 60) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2232,(R Z6680 u118 118),Z2232,Z2232⟩,Z3505⟩,⟨⟨Z483,(R (R (R Z5026 u60 60) u102 102) u124 124),Z483,Z483⟩,⟨Z1394,(R (R (R Z5669 u60 60) u100 100) u124 124),Z1394,Z1394⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3810⟩,⟨⟨Z600,(R Z5178 u112 112),Z600,Z600⟩,⟨(R u29 Z1507 29),(R (R (R Z5844 u60 60) u112 112) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7758 u116 116) u128 128),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z4210⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4734 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z997,(R (R (R Z5409 u60 60) u112 112) u124 124),Z997,Z997⟩,⟨(R Z1946 u40 40),(R (R Z6341 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z3320⟩,⟨⟨Z244,(R (R Z4875 u72 72) u102 102),Z244,Z244⟩,⟨(R u93 Z1281 93),(R Z5552 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2255,(R (R Z6784 u16 16) u80 80),Z2255,Z2255⟩,Z3591⟩,⟨⟨Z508,Z5060,Z508,Z508⟩,⟨Z1421,(R Z5716 u100 100),Z1421,Z1421⟩,⟨(R u113 Z2506 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3857⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5217 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),Z5968,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R Z2811 u39 39) u56 56),(R Z4278 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4767 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1032 88),Z5447,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2150,Z6444,Z2150,Z2150⟩,Z3399⟩,⟨⟨Z300,(R Z4935 u126 126),Z300,Z300⟩,⟨Z1344,(R (R (R Z5584 u60 60) u124 124) u126 126),Z1344,Z1344⟩,⟨(R u45 Z2305 45),(R Z6868 u128 128),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3644⟩,⟨⟨Z542,(R Z5100 u126 126),Z542,Z542⟩,⟨Z1460,(R (R Z5751 u60 60) u124 124),Z1460,Z1460⟩,⟨(R u49 Z2525 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3980 u72 72)⟩,⟨⟨(R Z746 u16 16),(R (R Z5265 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6044 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R (R Z2994 u124 124) u126 126),Z4378⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4799 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1120,Z5488,Z1120,Z1120⟩,⟨Z2185,Z6564,Z2185,Z2185⟩,Z3460⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z4982 u102 102),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1368,(R Z5633 u112 112),Z1368,Z1368⟩,⟨(R u45 Z2332 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3760⟩,⟨⟨Z568,(R Z5143 u112 112),Z568,Z568⟩,⟨(R u93 Z1488 93),(R (R Z5788 u100 100) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2586 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z4122⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5304 u60 60) u112 112) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6160,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z3046 u124 124),(R (R Z4542 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4698 u60 60) u112 112) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,(R Z5363 u100 100),Z960,Z960⟩,⟨Z1822,Z6288,Z1822,Z1822⟩,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨Z181,(R (R Z4847 u72 72) u126 126),Z181,Z181⟩,⟨(R u88 Z1228 88),(R Z5527 u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2238,Z6704,Z2238,Z2238⟩,Z3528⟩,⟨⟨Z491,(R (R Z5039 u60 60) u124 124),Z491,Z491⟩,⟨Z1403,(R (R Z5690 u60 60) u124 124),Z1403,Z1403⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7305 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3818⟩,⟨⟨Z607,(R (R Z5185 u112 112) u126 126),Z607,Z607⟩,⟨(R u93 Z1527 93),(R (R (R Z5854 u60 60) u112 112) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2731 u118 118) u119 119),(R Z7831 u128 128),(R (R Z2731 u118 118) u119 119),(R (R Z2731 u118 118) u119 119)⟩,(R (R Z4242 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4739 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1004,(R (R Z5416 u60 60) u124 124),Z1004,Z1004⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R (R Z6345 u16 16) u80 80) u128 128),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,Z3328⟩,⟨⟨Z261,(R (R (R (R Z4895 u60 60) u72 72) u112 112) u124 124),Z261,Z261⟩,⟨Z1304,(R Z5558 u102 102),Z1304,Z1304⟩,⟨Z2272,(R (R (R Z6789 u16 16) u80 80) u119 119),Z2272,Z2272⟩,Z3614⟩,⟨⟨Z518,Z5067,Z518,Z518⟩,⟨Z1430,(R (R (R Z5722 u60 60) u102 102) u124 124),Z1430,Z1430⟩,⟨(R u113 Z2511 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3873⟩,⟨⟨(R Z694 u16 16),Z5223,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1569 29),Z5988,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2921 113),Z4310⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4772 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z5457,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2159,(R Z6512 u116 116),Z2159,Z2159⟩,Z3422⟩,⟨⟨Z314,(R (R Z4949 u60 60) u124 124),Z314,Z314⟩,⟨Z1348,(R (R Z5595 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u109 Z2315 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3661⟩,⟨⟨Z547,Z5109,Z547,Z547⟩,⟨(R Z1464 u124 124),(R (R (R Z5759 u100 100) u102 102) u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u49 Z2529 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R (R (R Z4037 u60 60) u72 72) u124 124)⟩,⟨⟨(R Z771 u80 80),(R (R Z5275 u100 100) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1631 u16 16) u24 24),Z6076,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R (R Z2998 u124 124) u126 126),(R Z4402 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4810 u60 60) u72 72) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1132 88),Z5493,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2189,Z6592,Z2189,Z2189⟩,Z3465⟩,⟨⟨(R u65 Z441 65),(R Z4997 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,Z5642,Z1375,Z1375⟩,⟨(R u45 Z2337 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3764⟩,⟨⟨Z575,(R (R (R Z5154 u60 60) u100 100) u124 124),Z575,Z575⟩,⟨(R u93 Z1492 93),(R (R Z5802 u102 102) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2590 49),(R Z7495 u116 116),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z4152 u100 100)⟩,⟨⟨Z907,(R (R Z5311 u60 60) u124 124),Z907,Z907⟩,⟨Z1736,Z6192,Z1736,Z1736⟩,(R Z3050 u124 124),(R Z4548 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4609 u60 60) u102 102) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,(R Z5322 u112 112),Z924,Z924⟩,⟨(R Z1762 u100 100),Z6224,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z147,(R Z4819 u72 72),Z147,Z147⟩,⟨Z1161,(R (R Z5501 u112 112) u126 126),Z1161,Z1161⟩,⟨Z2212,Z6644,Z2212,Z2212⟩,Z3493⟩,⟨⟨Z465,(R (R Z5009 u60 60) u124 124),Z465,Z465⟩,⟨Z1383,(R Z5653 u100 100),Z1383,Z1383⟩,⟨Z2382,(R Z7127 u128 128),Z2382,Z2382⟩,Z3773⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5162 u60 60) u102 102) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1500,(R (R (R Z5809 u102 102) u112 112) u126 126),Z1500,Z1500⟩,⟨(R (R Z2626 u116 116) u119 119),(R Z7587 u128 128),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩,(R (R Z4180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4724 u60 60) u124 124) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z985,(R (R Z5377 u100 100) u112 112),Z985,Z985⟩,⟨Z1833,(R (R Z6314 u16 16) u80 80),Z1833,Z1833⟩,Z3267⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R Z4858 u72 72),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R u88 Z1238 88),Z5535,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2243,(R (R Z6749 u16 16) u80 80),Z2243,Z2243⟩,Z3572⟩,⟨⟨Z499,(R (R (R Z5048 u60 60) u112 112) u124 124),Z499,Z499⟩,⟨Z1412,(R (R (R Z5705 u60 60) u124 124) u126 126),Z1412,Z1412⟩,⟨(R (R Z2459 u16 16) u40 40),(R (R Z7404 u16 16) u80 80),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,Z3830⟩,⟨⟨Z615,Z5196,Z615,Z615⟩,⟨(R Z1552 u126 126),(R (R (R (R Z5866 u60 60) u112 112) u124 124) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,Z2754,Z4252⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4750 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,Z5430,Z1018,Z1018⟩,⟨(R u45 Z2084 45),Z6412,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3351⟩,⟨⟨Z281,Z4907,Z281,Z281⟩,⟨Z1321,(R Z5572 u112 112),Z1321,Z1321⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z6800 u116 116),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3619⟩,⟨⟨Z531,(R Z5083 u112 112),Z531,Z531⟩,⟨Z1442,Z5737,Z1442,Z1442⟩,⟨(R u113 Z2517 113),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3878⟩,⟨⟨(R Z718 u80 80),Z5234,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1590 93),(R Z6012 u118 118),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2952,(R (R Z4358 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4782 u72 72) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1091,(R (R (R Z5470 u60 60) u100 100) u124 124),Z1091,Z1091⟩,⟨Z2175,(R Z6532 u128 128),Z2175,Z2175⟩,Z3436⟩,⟨⟨(R u103 Z345 103),(R Z4970 u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1355,(R (R Z5612 u100 100) u112 112),Z1355,Z1355⟩,⟨(R u109 Z2322 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3719⟩,⟨⟨Z556,(R Z5122 u112 112),Z556,Z556⟩,⟨(R u29 Z1473 29),(R Z5773 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2557 113),(R (R (R Z7473 u16 16) u80 80) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z4047 u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5284 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6108,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z3021 u60 60),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4616 u102 102) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,(R Z5343 u102 102),Z932,Z932⟩,⟨Z1789,Z6252,Z1789,Z1789⟩,Z3182⟩,⟨⟨Z160,(R Z4826 u72 72),Z160,Z160⟩,⟨(R Z1170 u24 24),(R Z5508 u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2224,(R (R Z6660 u116 116) u119 119),Z2224,Z2224⟩,Z3500⟩,⟨⟨Z476,(R (R (R Z5018 u60 60) u100 100) u124 124),Z476,Z476⟩,⟨Z1388,(R (R Z5660 u60 60) u124 124),Z1388,Z1388⟩,⟨(R u45 Z2394 45),(R (R Z7195 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3797⟩,⟨⟨Z594,(R (R Z5175 u60 60) u124 124),Z594,Z594⟩,⟨(R u29 Z1504 29),(R (R Z5816 u102 102) u126 126),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2651 u56 56),(R (R Z7729 u119 119) u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z4198⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4728 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z991,(R (R Z5385 u102 102) u112 112),Z991,Z991⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z6336 u16 16) u80 80) u119 119),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3317⟩,⟨⟨(R u65 Z221 65),(R (R Z4869 u72 72) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5541,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z2249,(R (R Z6780 u16 16) u80 80),Z2249,Z2249⟩,Z3582⟩,⟨⟨Z503,(R (R Z5055 u60 60) u124 124),Z503,Z503⟩,⟨Z1416,(R (R Z5712 u100 100) u112 112),Z1416,Z1416⟩,⟨(R u49 Z2492 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3854⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5208,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),Z5956,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2808 u39 39) u56 56),(R Z4273 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4756 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1026 88),Z5442,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u109 Z2121 109),(R Z6432 u118 118),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3392⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4928 u102 102),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1327,(R (R (R Z5578 u60 60) u112 112) u124 124),Z1327,Z1327⟩,⟨(R u45 Z2302 45),Z6832,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3639⟩,⟨⟨Z536,Z5096,Z536,Z536⟩,⟨Z1451,(R (R Z5745 u112 112) u126 126),Z1451,Z1451⟩,⟨Z2522,(R (R Z7450 u16 16) u80 80),Z2522,Z2522⟩,Z3882⟩,⟨⟨Z722,(R (R Z5255 u60 60) u124 124),Z722,Z722⟩,⟨(R u93 Z1594 93),(R Z6028 u128 128),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2967 u60 60),(R Z4364 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4794 u72 72) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1116 u24 24),(R (R (R Z5478 u60 60) u102 102) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2182,(R Z6552 u118 118),Z2182,Z2182⟩,Z3454⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4976 u60 60) u124 124),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1359,(R (R Z5620 u102 102) u112 112),Z1359,Z1359⟩,⟨Z2329,(R (R Z6943 u16 16) u80 80),Z2329,Z2329⟩,Z3756⟩,⟨⟨Z564,(R (R Z5135 u60 60) u124 124),Z564,Z564⟩,⟨(R u93 Z1484 93),(R (R Z5782 u100 100) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2577 49),(R (R (R (R Z7482 u16 16) u80 80) u118 118) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R (R Z4111 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5300 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6132,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3042,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4664 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,(R Z5358 u112 112),Z941,Z941⟩,⟨(R Z1815 u100 100),(R Z6272 u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3234⟩,⟨⟨Z165,(R Z4842 u72 72),Z165,Z165⟩,⟨(R u88 Z1179 88),(R Z5519 u126 126),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2235,(R Z6692 u119 119),Z2235,Z2235⟩,Z3506⟩,⟨⟨Z486,(R (R Z5027 u102 102) u126 126),Z486,Z486⟩,⟨Z1395,(R (R Z5675 u102 102) u112 112),Z1395,Z1395⟩,⟨(R u109 Z2420 109),Z7275,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3811⟩,⟨⟨Z601,(R (R Z5180 u60 60) u124 124),Z601,Z601⟩,⟨(R u29 Z1508 29),(R (R (R Z5850 u60 60) u124 124) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2682 49),(R Z7767 u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4214 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4736 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z998,(R (R Z5410 u112 112) u126 126),Z998,Z998⟩,⟨(R Z1948 u40 40),(R (R Z6342 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3323⟩,⟨⟨Z247,(R (R (R Z4886 u60 60) u72 72) u124 124),Z247,Z247⟩,⟨(R u93 Z1286 93),(R (R Z5554 u102 102) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2257,(R (R Z6786 u16 16) u80 80),Z2257,Z2257⟩,Z3594⟩,⟨⟨Z509,Z5061,Z509,Z509⟩,⟨Z1424,(R Z5718 u102 102),Z1424,Z1424⟩,⟨(R u113 Z2508 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3861⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5219 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R (R Z2812 u39 39) u56 56),(R (R Z4302 u60 60) u124 124)⟩⟩,⟨⟨⟨Z87,(R Z4769 u72 72),Z87,Z87⟩,⟨(R Z1039 u116 116),(R Z5449 u112 112),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2151,Z6496,Z2151,Z2151⟩,Z3412⟩,⟨⟨Z302,Z4936,Z302,Z302⟩,⟨Z1345,(R (R Z5585 u60 60) u124 124),Z1345,Z1345⟩,⟨(R u45 Z2312 45),(R (R Z6902 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3647⟩,⟨⟨Z543,Z5101,Z543,Z543⟩,⟨(R Z1461 u124 124),(R Z5752 u126 126),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u49 Z2526 49),(R (R (R Z7455 u16 16) u80 80) u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3989 u72 72)⟩,⟨⟨(R Z747 u16 16),(R Z5266 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1628 u24 24),Z6052,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R (R Z2995 u124 124) u126 126),(R Z4382 u100 100)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4801 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1121 u24 24),(R Z5489 u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2186,(R Z6568 u128 128),Z2186,Z2186⟩,Z3462⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z4986 u112 112),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1369,(R (R Z5635 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u45 Z2333 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3761⟩,⟨⟨Z569,(R (R Z5145 u60 60) u124 124),Z569,Z569⟩,⟨(R u93 Z1489 93),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2587 49),(R (R (R Z7487 u16 16) u80 80) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4126⟩,⟨⟨Z883,(R (R Z5305 u112 112) u126 126),Z883,Z883⟩,⟨Z1723,Z6164,Z1723,Z1723⟩,(R Z3047 u124 124),(R (R Z4543 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4699 u60 60) u112 112) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z962,(R Z5368 u112 112),Z962,Z962⟩,⟨Z1826,(R (R Z6296 u16 16) u80 80),Z1826,Z1826⟩,(R (R Z3259 u119 119) u128 128)⟩,⟨⟨(R Z188 u72 72),(R Z4848 u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1229 88),(R (R Z5529 u60 60) u124 124),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2239,(R Z6708 u128 128),Z2239,Z2239⟩,Z3531⟩,⟨⟨Z492,(R Z5040 u126 126),Z492,Z492⟩,⟨Z1406,(R Z5693 u112 112),Z1406,Z1406⟩,⟨(R u109 Z2424 109),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3820⟩,⟨⟨Z611,(R Z5186 u112 112),Z611,Z611⟩,⟨(R u93 Z1529 93),(R Z5856 u112 112),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2742,(R (R Z7841 u116 116) u128 128),Z2742,Z2742⟩,(R (R Z4243 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4742 u72 72) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1005,(R Z5417 u126 126),Z1005,Z1005⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,Z3331⟩,⟨⟨Z262,(R (R Z4897 u72 72) u112 112),Z262,Z262⟩,⟨Z1307,(R Z5567 u112 112),Z1307,Z1307⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R Z6791 u16 16) u80 80),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3615⟩,⟨⟨Z519,(R Z5068 u112 112),Z519,Z519⟩,⟨Z1434,(R (R Z5723 u102 102) u126 126),Z1434,Z1434⟩,⟨(R u113 Z2512 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3874⟩,⟨⟨(R Z695 u16 16),(R Z5226 u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1580 93),Z5992,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2933 113),Z4314⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4773 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),(R Z5459 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2165,(R Z6516 u118 118),Z2165,Z2165⟩,Z3424⟩,⟨⟨Z317,Z4953,Z317,Z317⟩,⟨Z1350,(R Z5599 u102 102),Z1350,Z1350⟩,⟨(R u109 Z2316 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3668⟩,⟨⟨Z548,(R Z5110 u112 112),Z548,Z548⟩,⟨(R Z1465 u124 124),(R (R Z5760 u100 100) u102 102),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u49 Z2530 49),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R (R (R Z4038 u60 60) u72 72) u124 124)⟩,⟨⟨(R Z772 u80 80),(R Z5278 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z6080 u116 116),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,Z2999,(R (R Z4410 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4811 u72 72) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1133 88),(R Z5494 u112 112),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2197,Z6596,Z2197,Z2197⟩,Z3467⟩,⟨⟨(R u65 Z446 65),(R (R Z4999 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,(R (R (R Z5644 u60 60) u112 112) u124 124),Z1376,Z1376⟩,⟨(R u45 Z2338 45),(R (R (R Z7077 u16 16) u80 80) u118 118),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3765⟩,⟨⟨Z579,(R (R Z5155 u100 100) u126 126),Z579,Z579⟩,⟨(R u93 Z1493 93),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2591 49),(R Z7516 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4164⟩,⟨⟨Z908,(R Z5312 u126 126),Z908,Z908⟩,⟨Z1737,Z6196,Z1737,Z1737⟩,Z3051,Z4552⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23498 ok23498)
