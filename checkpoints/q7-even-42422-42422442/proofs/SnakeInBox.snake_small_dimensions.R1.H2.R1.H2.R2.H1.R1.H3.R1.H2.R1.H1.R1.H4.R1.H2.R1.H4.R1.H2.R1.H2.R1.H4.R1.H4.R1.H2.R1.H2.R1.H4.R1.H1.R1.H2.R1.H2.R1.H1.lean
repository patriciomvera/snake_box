import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s39173 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884496544902529118) (lf 140749836845064) (lf 57349)) (node (lf 12684992677) (lf 13423370312) (lf 12684992677) (lf 12684992677)) (node (lf 119310502125765) (lf 123156980039726) (lf 119310502125765) (lf 119310502125765)) (node (lf 108807456308923179341512744) (lf 9371846809433940754486) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 111062084173963) (lf 3293455) (lf 738671708118220820) (lf 111062084173963)) (node (lf 101716973740197) (lf 1134996726899245086) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309182611) (lf 139653010145376) (lf 16309182611) (lf 16309182611)) (node (lf 8855504637150434525356) (lf 138005219033096) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 963870386419851410) (lf 3522881) (lf 972878685722312742) (lf 963870386419851410)) (node (lf 136902151184565) (lf 963875879145463872) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056395) (lf 8264916051025648255006) (lf 2056395) (lf 2056395)) (node (lf 2007157) (lf 828753601303609382) (lf 2007157) (lf 2007157))) (node (node (lf 88859811084653856798556166) (lf 3309935) (lf 140753059381352) (lf 88859811084653856798556166)) (node (lf 175926223011896) (lf 92369446043676) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876131) (lf 9150593959243499175976) (lf 1876131) (lf 1876131)) (node (lf 2039929) (lf 138005219033168) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335431) (lf 141304359002305) (lf 17181638664) (lf 1335431)) (node (lf 16040452263) (lf 16107462768) (lf 16040452263) (lf 16040452263)) (node (lf 1925323) (lf 105565330604086) (lf 1925323) (lf 1925323)) (node (lf 9150666052579048063144) (lf 1144019866924777536) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1215997190170861574) (lf 3408159) (lf 8781532965983954173972) (lf 1215997190170861574)) (node (lf 9002857885867424645268) (lf 1134999476013858856) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415315) (lf 6346436651858344083484) (lf 135804250415315) (lf 135804250415315)) (node (lf 16175194347) (lf 14496784398) (lf 16175194347) (lf 16175194347))) (node (node (lf 1288081172555055126) (lf 3195211) (lf 1153030368606601272) (lf 1288081172555055126)) (node (lf 1548459) (lf 112163272949836) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 1134993975838146590) (lf 15101304989) (lf 15101304989)) (node (lf 139104664576181) (lf 1130512370469748792) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1384489) (lf 3342711) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 94568603549726) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 9298023798844391161900) (lf 7852630117) (lf 7852630117)) (node (lf 141303956299961) (lf 1130534363923857512) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 4630683653) (lf 9482770506746634698944) (lf 140749836845068) (lf 4630683653)) (node (lf 1581225) (lf 878296495806578716) (lf 1581225) (lf 1581225)) (node (lf 100344237589254090412032012) (lf 136352327729216) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 1135024762163740756) (lf 1941613) (lf 1941613))) (node (node (lf 46731190509573) (lf 3424553) (lf 140747555340310) (lf 46731190509573)) (node (lf 101717107859607) (lf 1116999921515298860) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930391) (lf 8264961085922410414108) (lf 136904298930391) (lf 136904298930391)) (node (lf 62129856946257) (lf 140754333892628) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 319523) (lf 3490135) (lf 8560181070686570725444) (lf 319523)) (node (lf 4362575917) (lf 117660831105108) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 8264925063722461151272) (lf 17114587351) (lf 17114587351)) (node (lf 69827109511255) (lf 138001863278660) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12416524455) (lf 3408255) (lf 12416524455) (lf 12416524455)) (node (lf 918844288368394372) (lf 98967321215016) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041038983332) (lf 9298167914032467279916) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9445854497302812229816) (lf 140754334629998) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 140748494503950) (lf 4765048839)) (node (lf 8929043885775664726162) (lf 774708756708950046) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15973564614) (lf 138552156323916) (lf 15973564614) (lf 15973564614)) (node (lf 132507057873069) (lf 137999715434504) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 30238650327047) (lf 3506487) (lf 1153030367264423972) (lf 30238650327047)) (node (lf 35737953558569) (lf 1144013269854871604) (lf 35737953558569) (lf 35737953558569)) (node (lf 778267) (lf 9298122869240100470812) (lf 778267) (lf 778267)) (node (lf 17248952557) (lf 1130494776941264932) (lf 17248952557) (lf 17248952557))) (node (node (lf 99517413499013) (lf 3195235) (lf 118760544010310) (lf 99517413499013)) (node (lf 16980091037) (lf 1135024762163740739) (lf 16980091037) (lf 16980091037)) (node (lf 17248821469) (lf 7527172394363048755240) (lf 17248821469) (lf 17248821469)) (node (lf 136905775440087) (lf 1130531063107223622) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 15772000427) (lf 11544059948) (lf 15772000427) (lf 15772000427)) (node (lf 14430036103) (lf 109962706092076) (lf 14430036103) (lf 14430036103)) (node (lf 16577847527) (lf 7527136372163099492404) (lf 16577847527) (lf 16577847527)) (node (lf 14020088513050675216444) (lf 90165322481672) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 90119) (lf 141304358953199) (lf 1044942872669356040) (lf 90119)) (node (lf 1433647) (lf 13691805772) (lf 1433647) (lf 1433647)) (node (lf 1044953874296258756) (lf 139649654702126) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136905372803303) (lf 9298276005921082507318) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 42333143932933) (lf 3162391) (lf 747678907372978196) (lf 42333143932933)) (node (lf 103916265447589) (lf 774711497837576227) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 138555109113976) (lf 64327135043605) (lf 64327135043605)) (node (lf 1957999) (lf 138001863180300) (lf 1957999) (lf 1957999))) (node (node (lf 253979) (lf 3227973) (lf 118758396526630) (lf 253979)) (node (lf 9150449853405433594024) (lf 1080969474624847936) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 6510321749) (lf 819741999237611550) (lf 6510321749) (lf 6510321749)) (node (lf 68727329415221) (lf 137999850012710) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 96218610196615) (lf 3457393) (lf 1108019663248212084) (lf 96218610196615)) (node (lf 17248559295) (lf 100066027552796) (lf 17248559295) (lf 17248559295)) (node (lf 1892515) (lf 8264925065921484406828) (lf 1892515) (lf 1892515)) (node (lf 66528306077753) (lf 127557845606504) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1335443) (lf 141304358904033) (lf 140753461166088) (lf 1335443)) (node (lf 11745468585) (lf 16644595832) (lf 11745468585) (lf 11745468585)) (node (lf 59928820162635) (lf 117659958689846) (lf 59928820162635) (lf 59928820162635)) (node (lf 9150666052578913616040) (lf 9371954901322555981888) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3422740499) (lf 3178789) (lf 1062968269248233492) (lf 3422740499)) (node (lf 65424767508519) (lf 864785697394393132) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441649815) (lf 7084324429206577840156) (lf 119311441649815) (lf 119311441649815)) (node (lf 140203907735727) (lf 698140415546802196) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 999903581552459926) (lf 3391821) (lf 1071975470918910008) (lf 999903581552459926)) (node (lf 1564843) (lf 1008918477656555596) (lf 1564843) (lf 1564843)) (node (lf 1135030266232406172) (lf 8855446048566051340318) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 139104664461493) (lf 1130531062167699512) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31338833174537) (lf 3539321) (lf 31338833174537) (lf 31338833174537)) (node (lf 1613893) (lf 105563719991326) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 9371846803936382615596) (lf 7852564517) (lf 7852564517)) (node (lf 141303956283625) (lf 140754334580840) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 17180524556) (lf 13221798021)) (node (lf 1466419) (lf 918823944650850332) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 13422461000) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792478765) (lf 9371954913417183887446) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10182981059645083369476) (lf 3391789) (lf 747687703466000420) (lf 10182981059645083369476)) (node (lf 135802505322663) (lf 864786796906020910) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159866687688) (lf 8265006121918684200988) (lf 123159866687688) (lf 123159866687688)) (node (lf 1657386792662171752) (lf 1130504671606538262) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1368227) (lf 3440987) (lf 1098986069003206724) (lf 1368227)) (node (lf 4094074909) (lf 131954482479188) (lf 4094074909) (lf 4094074909)) (node (lf 17114587295) (lf 7379517376979811090472) (lf 17114587295) (lf 17114587295)) (node (lf 69826975260727) (lf 1062957274601717828) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 15637749925) (lf 3539327) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 112161460944936) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 9372080991117006307372) (lf 7047274567) (lf 7047274567)) (node (lf 2056315) (lf 17179967496) (lf 2056315) (lf 2056315)))) (node (node (node (lf 108862792450183) (lf 3211529) (lf 140750642249742) (lf 108862792450183)) (node (lf 29140480991253) (lf 864777994370547742) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395977) (lf 16107044948) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091621) (lf 138001057775624) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10256777031044682629126) (lf 3309881) (lf 1071946878650286116) (lf 10256777031044682629126)) (node (lf 66524816023605) (lf 963870386754863158) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827037) (lf 9298167905236374257692) (lf 1827037) (lf 1827037)) (node (lf 7986913395) (lf 90170356006948) (lf 7986913395) (lf 7986913395))) (node (node (lf 6641602578041397330052) (lf 3178857) (lf 140751985492038) (lf 6641602578041397330052)) (node (lf 12953575583) (lf 1117015865977405536) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 9371846801737359360040) (lf 942181) (lf 942181)) (node (lf 140204310421687) (lf 1130537660177088582) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8633859947400709554314) (lf 11677491246) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 123156845821996) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 9298059832039456702516) (lf 16577781927) (lf 16577781927)) (node (lf 141304224719069) (lf 140748494503944) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445881521099734106334) (lf 1044943972181000200) (lf 77978150488493595035746308)) (node (lf 61026049777679) (lf 1597524) (lf 61026049777679) (lf 61026049777679)) (node (lf 127557845983428) (lf 112162266251316) (lf 127557845983428) (lf 127557845983428)) (node (lf 136905372803301) (lf 918839882737614912) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887797112474035109892) (lf 3326231) (lf 7231952420594004721684) (lf 9887797112474035109892)) (node (lf 134702591025317) (lf 819747502097350696) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 6346391615862070296604) (lf 1761367) (lf 1761367)) (node (lf 62129856897071) (lf 129752774836236) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1269899) (lf 3211591) (lf 140751985229862) (lf 1269899)) (node (lf 1116998273120764072) (lf 1144019869408149568) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 6241820749) (lf 7896071241543333707806) (lf 6241820749) (lf 6241820749)) (node (lf 66528306044981) (lf 1062940781927301158) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 100617059360903) (lf 3195253) (lf 1153052362060709992) (lf 100617059360903)) (node (lf 1581241) (lf 10469670940) (lf 1581241) (lf 1581241)) (node (lf 1990851) (lf 7084369473998944649260) (lf 1990851) (lf 1990851)) (node (lf 1693419988264484920) (lf 130856380489838) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 872488965) (lf 141304224751809) (lf 1071938082556772364) (lf 872488965)) (node (lf 16174669993) (lf 17046683683) (lf 16174669993) (lf 16174669993)) (node (lf 59928551710733) (lf 138550679928886) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960523) (lf 9372062992111659581512) (lf 7449960523) (lf 7449960523))) (node (node (lf 14161191059) (lf 3309861) (lf 1153055654958497812) (lf 14161191059)) (node (lf 65424633258007) (lf 94563637682220) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 7895981168451274506268) (lf 135804116066455) (lf 135804116066455)) (node (lf 16040943791) (lf 1130494775867523092) (lf 16040943791) (lf 16040943791))) (node (node (lf 1581215) (lf 3375445) (lf 1153049060304551992) (lf 1581215)) (node (lf 1466523) (lf 1117004865827602499) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 6715389554328785485864) (lf 6510338079) (lf 6510338079)) (node (lf 1117027414004498612) (lf 1098979474550980664) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 57728185999397) (lf 3391869) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 117658348077086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 1008900880974118956) (lf 15638241477) (lf 15638241477)) (node (lf 136905641238713) (lf 1108015258624950299) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1543577607) (lf 3260675) (lf 1071986461069115404) (lf 1543577607)) (node (lf 3691405331) (lf 1008895937198424092) (lf 3691405331) (lf 3691405331)) (node (lf 129756131049668) (lf 136352864600136) (lf 129756131049668) (lf 129756131049668)) (node (lf 68727060930605) (lf 9298276029010826690656) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 85771907383428) (lf 3457327) (lf 1153012775078117412) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 918833285130903604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354476007624) (lf 9371846795140289593372) (lf 136354476007624) (lf 136354476007624)) (node (lf 132507192107241) (lf 1130531059885998102) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 29140078370853) (lf 3375457) (lf 1062968272469459012) (lf 29140078370853)) (node (lf 8389107741) (lf 139646433132611) (lf 8389107741) (lf 8389107741)) (node (lf 193520556818524) (lf 9150404808059149271080) (lf 193520556818524) (lf 193520556818524)) (node (lf 113039213253971786519593014) (lf 1130538759554515012) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 3154485291) (lf 10469531676) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504384708614) (lf 131952670539816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927719) (lf 9298077843139431333934) (lf 7449927719) (lf 7449927719)) (node (lf 2072827) (lf 891794094777597960) (lf 2072827) (lf 2072827)))) (node (node (node (lf 9740205152082650513412) (lf 3326217) (lf 17181638670) (lf 9740205152082650513412)) (node (lf 64325255864357) (lf 918841536971112478) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716473473078755400) (lf 123159664394326) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091565) (lf 14496784392) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118208171532435) (lf 3506491) (lf 1044953871812460580) (lf 118208171532435)) (node (lf 11511308765289750364200) (lf 1116992774085738550) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1810587) (lf 7084306415907579953182) (lf 1810587) (lf 1810587)) (node (lf 111830139851395719213236274) (lf 1130531060825522212) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 8412526040113556504708) (lf 3309929) (lf 129756868477008) (lf 8412526040113556504708)) (node (lf 17114325175) (lf 1117024662070427760) (lf 17114325175) (lf 17114325175)) (node (lf 843843) (lf 9150503887250951602216) (lf 843843) (lf 843843)) (node (lf 140204310192311) (lf 140754334302278) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11068316684945203691532) (lf 12215148598) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120453641) (lf 139649520484396) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642343) (lf 9150593965840568942644) (lf 66528037642343) (lf 66528037642343)) (node (lf 139104664527037) (lf 118758396182536) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1335429) (lf 9408965512754617893054) (lf 129749620490248) (lf 1335429)) (node (lf 1360147563759845390) (lf 15033720928) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 12175328511995280900106) (lf 131953475846196) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 136905372803273) (lf 9298077853035035983936) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9961448981879698046982) (lf 3473693) (lf 8707691946493453205524) (lf 9961448981879698046982)) (node (lf 9002857885867424759972) (lf 918826693899681832) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672326) (lf 8264852999531353325596) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13503584177088541573222) (lf 137999849668622) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 85837127663780156267462668) (lf 3342663) (lf 1153052357631524902) (lf 85837127663780156267462668)) (node (lf 417835) (lf 963880277192015939) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 9371810767442782191646) (lf 6241755165) (lf 6241755165)) (node (lf 112434676557187077582389300) (lf 1130538757541249062) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 8486322024707362447522) (lf 3211639) (lf 9076897092324469669996) (lf 8486322024707362447522)) (node (lf 565315) (lf 136349911810076) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 7379562415175108132908) (lf 7315726437) (lf 7315726437)) (node (lf 136905775554777) (lf 17181638779) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 1409392645) (lf 141303956250849) (lf 140748494503948) (lf 1409392645)) (node (lf 1417385) (lf 734173611149213724) (lf 1417385) (lf 1417385)) (node (lf 59928820162573) (lf 12885590080) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 9371909871923351961676) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 3227943) (lf 7305658333195195957270) (lf 1220629)) (node (lf 11437512781245968695318) (lf 1008900885470511148) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9076770979996205891734) (lf 8264925057125391384604) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114718383) (lf 1130531059751780372) (lf 17114718383) (lf 17114718383))) (node (node (lf 1843393) (lf 3539285) (lf 1153055657374416952) (lf 1843393)) (node (lf 2056347) (lf 1144026466477916236) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 7895981175048344272936) (lf 15101321431) (lf 15101321431)) (node (lf 69827109511283) (lf 140749837656120) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10920940896786378440712) (lf 3506557) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 112713432342661) (lf 138549069316126) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 9298122878036193493036) (lf 15906676901) (lf 15906676901)) (node (lf 141303956054201) (lf 140753327317100) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 118757188075534) (lf 2617368583)) (node (lf 16308936883) (lf 1144003926019784732) (lf 16308936883) (lf 16308936883)) (node (lf 16040681671) (lf 117661435084876) (lf 16040681671) (lf 16040681671)) (node (lf 110016824881924623630630956) (lf 16844423176) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 98966516703364) (lf 3424565) (lf 1153022670682914852) (lf 98966516703364)) (node (lf 1515577) (lf 963869287243235380) (lf 1515577) (lf 1515577)) (node (lf 1007709) (lf 9298077833243826683932) (lf 1007709) (lf 1007709)) (node (lf 16175194345) (lf 1130538756467507222) (lf 16175194345) (lf 16175194345))) (node (node (lf 88255274414894044026257412) (lf 3490145) (lf 9003074065242245660740) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 1117010366271782998) (lf 12685058205) (lf 12685058205)) (node (lf 15101321433) (lf 7896071247040891846696) (lf 15101321433) (lf 15101321433)) (node (lf 136905775538359) (lf 140754334285892) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7181033515) (lf 11274616867) (lf 7181033515) (lf 7181033515)) (node (lf 127008023060679) (lf 95669054717996) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 9298167915131978907694) (lf 16040927463) (lf 16040927463)) (node (lf 2072701) (lf 828744798566531080) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006739467) (lf 3162383) (lf 140753863868430) (lf 1006739467)) (node (lf 93089501971846011145191444) (lf 963857187447791646) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 139652339056726) (lf 1728595) (lf 1728595)) (node (lf 130307497500845) (lf 129752774836232) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782210711) (lf 3408193) (lf 1153051257985663012) (lf 118209782210711)) (node (lf 101717107974313) (lf 900825483422752832) (lf 101717107974313) (lf 101717107974313)) (node (lf 1826971) (lf 9297915704756752678942) (lf 1826971) (lf 1826971)) (node (lf 16577880275) (lf 1130537657895387172) (lf 16577880275) (lf 16577880275))) (node (node (lf 30239724199943) (lf 3244397) (lf 140753058463824) (lf 30239724199943)) (node (lf 9371810785588483047582) (lf 1144046259834699888) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892581) (lf 8265105207707556298792) (lf 1892581) (lf 1892581)) (node (lf 9372063017957968232630) (lf 129752774836304) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11068532865973856010252) (lf 12885450816) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259970569) (lf 109962840309806) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 7896107283534492270646) (lf 62129453998121) (lf 62129453998121)) (node (lf 9445872513899808129212) (lf 101160438923272) (lf 9445872513899808129212) (lf 9445872513899808129212)))))) (node (node (node (node (node (lf 155653) (lf 1720444884832141422) (lf 891820483057057800) (lf 155653)) (node (lf 15906218149) (lf 13690830883) (lf 15906218149) (lf 15906218149)) (node (lf 128106595147973) (lf 131953073193006) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751456828358694338600) (lf 8855401025763917086774) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 24740957888523) (lf 3178773) (lf 8781388850795878055956) (lf 24740957888523)) (node (lf 101716973740181) (lf 1144003926154002462) (lf 101716973740181) (lf 101716973740181)) (node (lf 1089988771729391762) (lf 136355548954736) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9298240007368015970476) (lf 17181925384) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 963870385950048390) (lf 3547567) (lf 8560118003799113007142) (lf 963870385950048390)) (node (lf 136901614280873) (lf 1008911876090232867) (lf 136901614280873) (lf 136901614280873)) (node (lf 1663131) (lf 8855211861385427648542) (lf 1663131) (lf 1663131)) (node (lf 66528306159701) (lf 1130504672680280102) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 88859811120682653817520134) (lf 3342703) (lf 1108015265201700972) (lf 88859811120682653817520134)) (node (lf 21475369020) (lf 94568469331996) (lf 21475369020) (lf 21475369020)) (node (lf 1925351) (lf 9298167911833444024360) (lf 1925351) (lf 1925351)) (node (lf 66528440393833) (lf 17181139024) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1597575) (lf 141304358969585) (lf 140753058463752) (lf 1597575)) (node (lf 16040583343) (lf 16107044931) (lf 16040583343) (lf 16040583343)) (node (lf 1663115) (lf 109963377180726) (lf 1663115) (lf 1663115)) (node (lf 8855486620552901755048) (lf 9150548936441364922432) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1204243) (lf 3440927) (lf 891794095449096212) (lf 1204243)) (node (lf 1499191) (lf 1144006675268616232) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 8264898035527627112476) (lf 119311441748119) (lf 119311441748119)) (node (lf 140203907735783) (lf 138004279394318) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1288081172555055118) (lf 3244363) (lf 118759604486200) (lf 1288081172555055118)) (node (lf 1548443) (lf 963882481382768716) (lf 1548443) (lf 1548443)) (node (lf 16980353229) (lf 9150548917749667250206) (lf 16980353229) (lf 16980353229)) (node (lf 139104933028069) (lf 138001057972280) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31338833174565) (lf 3375481) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 95668115193886) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 9371810775139363586092) (lf 7315693637) (lf 7315693637)) (node (lf 136905775456473) (lf 1130537662458789992) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 4630814725) (lf 9482770504547611443392) (lf 118760409694220) (lf 4630814725)) (node (lf 1974441) (lf 783715955829489692) (lf 1974441) (lf 1974441)) (node (lf 100344827885064449117683724) (lf 138551351017536) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930667) (lf 1080987063388209236) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 46732801187861) (lf 3457321) (lf 140751985098774) (lf 46732801187861)) (node (lf 135802102669479) (lf 1135001675037114412) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043081) (lf 7379562406379015110684) (lf 136903762043081) (lf 136903762043081)) (node (lf 62129856913489) (lf 738675561106538518) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 352291) (lf 3539287) (lf 1153030369411907652) (lf 352291)) (node (lf 4362575901) (lf 123151745450051) (lf 4362575901) (lf 4362575901)) (node (lf 14967038111) (lf 7379508369780556333096) (lf 14967038111) (lf 14967038111)) (node (lf 69827109511223) (lf 118760410406980) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15637749927) (lf 3441023) (lf 15637749927) (lf 15637749927)) (node (lf 8412634141899923931268) (lf 100066832859176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 9371954890327439704108) (lf 1892455) (lf 1892455)) (node (lf 9187586568371679461560) (lf 1130538762775740532) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 118758396182542) (lf 11208417415)) (node (lf 1482805) (lf 810734798842003486) (lf 1482805) (lf 1482805)) (node (lf 15973728458) (lf 139651667968076) (lf 15973728458) (lf 15973728458)) (node (lf 139104127639757) (lf 91269867290632) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 47830836371463) (lf 3178809) (lf 118758262308900) (lf 47830836371463)) (node (lf 66524816023607) (lf 864791194952532022) (lf 66524816023607) (lf 66524816023607)) (node (lf 680011) (lf 9371909845535072895004) (lf 680011) (lf 680011)) (node (lf 17248952553) (lf 828752501791981604) (lf 17248952553) (lf 17248952553))) (node (node (lf 125906229502117) (lf 3228003) (lf 1044943972181082182) (lf 125906229502117)) (node (lf 9298023808193998979228) (lf 1144031964036055126) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821465) (lf 7896107275837910876200) (lf 17248821465) (lf 17248821465)) (node (lf 136905775440055) (lf 1062958374113345606) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11745452171) (lf 11543273516) (lf 11745452171) (lf 11745452171)) (node (lf 15503777927) (lf 112161729380396) (lf 15503777927) (lf 15503777927)) (node (lf 16040911047) (lf 7527172400960118521908) (lf 16040911047) (lf 16040911047)) (node (lf 14020088513050138345532) (lf 118758261948424) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 548871) (lf 141304358953151) (lf 140750642249736) (lf 548871)) (node (lf 25841409253391) (lf 688163) (lf 25841409253391) (lf 25841409253391)) (node (lf 118760746303684) (lf 100067638165556) (lf 118760746303684) (lf 118760746303684)) (node (lf 132506789404873) (lf 7527172407557188288576) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42334217674757) (lf 3227927) (lf 972868788909555732) (lf 42334217674757)) (node (lf 103916265447573) (lf 774711505823563816) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509879364) (lf 139654620758136) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 69826572574827) (lf 138001997414412) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1286299) (lf 3293509) (lf 1071947978161913894) (lf 1286299)) (node (lf 1116998273120780468) (lf 1080969471201927232) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510321741) (lf 9150404802561591132190) (lf 6510321741) (lf 6510321741)) (node (lf 68727597867109) (lf 138003206160422) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 100616656707719) (lf 3482023) (lf 140753864687732) (lf 100616656707719)) (node (lf 12953559225) (lf 105563585773596) (lf 12953559225) (lf 12953559225)) (node (lf 1990891) (lf 7379508371979579588652) (lf 1990891) (lf 1990891)) (node (lf 1693419988264583272) (lf 138004280311912) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 1597587) (lf 141304358904001) (lf 81365202747404) (lf 1597587)) (node (lf 1433773) (lf 16912449571) (lf 1433773) (lf 1433773)) (node (lf 44535388921869) (lf 123157516910646) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 9372081002112122585152) (lf 1925227) (lf 1925227))) (node (node (lf 5570224147) (lf 3195173) (lf 1071975468502990868) (lf 5570224147)) (node (lf 65424767508503) (lf 918828892922937388) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415255) (lf 7379472334386467536924) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175194287) (lf 1130485979774369812) (lf 16175194287) (lf 16175194287))) (node (node (lf 1302685) (lf 3457357) (lf 1098997068683182136) (lf 1302685)) (node (lf 1564827) (lf 1008918473160097859) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 9372026940224896368670) (lf 1826911) (lf 1826911)) (node (lf 1135043461982863588) (lf 1062950677531951160) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 57728185999399) (lf 3187075) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734412161093) (lf 109961766567966) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 9150503889449974857772) (lf 6778560549) (lf 6778560549)) (node (lf 141303956283609) (lf 1071986464089030764) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 107763146588293) (lf 3195139) (lf 129756868476940) (lf 107763146588293)) (node (lf 3691421747) (lf 918820090991370268) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 117661166649416) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930661) (lf 9298276023513268551766) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 99516339626131) (lf 3457325) (lf 972868789983297572) (lf 99516339626131)) (node (lf 135801968320663) (lf 918829992434565166) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354476007638) (lf 9298023790048298139676) (lf 136354476007638) (lf 136354476007638)) (node (lf 1657386792662171728) (lf 1130511268676403222) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1400995) (lf 3490139) (lf 1107993268392165444) (lf 1400995)) (node (lf 8389107765) (lf 136350381572180) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 7527091329569755938856) (lf 1843297) (lf 1843297)) (node (lf 69826975162455) (lf 1130533261996294212) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 128105521160357) (lf 1335363) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027664485213765386246) (lf 11274977320) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274535) (lf 7379517380278345973806) (lf 7047274535) (lf 7047274535)) (node (lf 1024123) (lf 14495629320) (lf 1024123) (lf 1024123)))) (node (node (node (lf 40134925950983) (lf 3227913) (lf 14496169998) (lf 40134925950983)) (node (lf 64324987412517) (lf 900806791725080606) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843418185) (lf 16643981396) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823949) (lf 138001863180296) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10256777044238822162438) (lf 3359035) (lf 1098968476817162276) (lf 10256777044238822162438)) (node (lf 66524279119913) (lf 963870381587324982) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810643) (lf 9150666010240467468316) (lf 1810643) (lf 1810643)) (node (lf 7852679219) (lf 137999715794980) (lf 7852679219) (lf 7852679219))) (node (node (lf 8412526040113757855906) (lf 3211625) (lf 1153049061244076102) (lf 8412526040113757855906)) (node (lf 17114341567) (lf 1135030262339436640) (lf 17114341567) (lf 17114341567)) (node (lf 827459) (lf 918826688598081576) (lf 827459) (lf 827459)) (node (lf 135805995245751) (lf 1130538759688732742) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1417261) (lf 12080021539) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 131952938975276) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 9371846808334429126708) (lf 15503777959) (lf 15503777959)) (node (lf 141304224653501) (lf 828753594659684360) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1106053) (lf 9445881521099734106302) (lf 140750776483848) (lf 1106053)) (node (lf 1360112928808026126) (lf 14362632278) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1663051) (lf 12080283700) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 7896125303430559924288) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887797121270128132100) (lf 3375389) (lf 7305739396888977145876) (lf 9887797121270128132100)) (node (lf 134702591025301) (lf 864783498371137576) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003847) (lf 6420178592157042720796) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826572574767) (lf 138004547862540) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1286173) (lf 3227975) (lf 1153049059096592422) (lf 1286173)) (node (lf 499755) (lf 1144019866924638272) (lf 499755) (lf 499755)) (node (lf 8389369941) (lf 8265006123018195828766) (lf 8389369941) (lf 8389369941)) (node (lf 66528305913909) (lf 1130533259983028262) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 127005875364007) (lf 3277173) (lf 1153055660595642472) (lf 127005875364007)) (node (lf 17248559289) (lf 117658213859356) (lf 17248559289) (lf 17248559289)) (node (lf 1990819) (lf 7896026213243641315372) (lf 1990819) (lf 1990819)) (node (lf 1693419988130267192) (lf 134154915373172) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 1409359877) (lf 141304224686305) (lf 140747420631052) (lf 1409359877)) (node (lf 1581231) (lf 17046986878) (lf 1581231) (lf 1581231)) (node (lf 59928820162629) (lf 139650191573046) (lf 59928820162629) (lf 59928820162629)) (node (lf 109412288176133265261412394) (lf 9372081006510169096264) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 12013723795) (lf 3326245) (lf 6789140491931134230550) (lf 12013723795)) (node (lf 65424633159703) (lf 963864889196724268) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 8264916049926136627228) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114718439) (lf 828747553519894548) (lf 17114718439) (lf 17114718439))) (node (node (lf 1843359) (lf 3391829) (lf 9076861034940148318264) (lf 1843359)) (node (lf 2056371) (lf 1117004870861127756) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 7084324435803647606824) (lf 8523604055) (lf 8523604055)) (node (lf 1135041812513980596) (lf 1130537659237564472) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 57727112224777) (lf 3416479) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 123155906297886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 1135001672419541036) (lf 15638241445) (lf 15638241445)) (node (lf 136905641107641) (lf 1108015261108060268) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 2617319431) (lf 3293443) (lf 1108015258624950284) (lf 2617319431)) (node (lf 92487031301390908245950482) (lf 1080953531236483100) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 129757137707210) (lf 138551887888456) (lf 129757137707210) (lf 129757137707210)) (node (lf 62129722466349) (lf 16844980251) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 98966516703378) (lf 3506479) (lf 828752496758816804) (lf 98966516703378)) (node (lf 9076626847213796245654) (lf 98966985932852) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778333) (lf 918820091528314908) (lf 778333) (lf 778333)) (node (lf 141303419363565) (lf 1062934734277804054) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 29140078338053) (lf 3408225) (lf 1108004268743245892) (lf 29140078338053)) (node (lf 12953559221) (lf 139651063988308) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 7379562412976084877352) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 113038991888536552793096246) (lf 140750642249755) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3020251147) (lf 10940039198) (lf 3020251147) (lf 3020251147)) (node (lf 14430052551) (lf 136350717116456) (lf 14430052551) (lf 14430052551)) (node (lf 7986798663) (lf 1008901980485746734) (lf 7986798663) (lf 7986798663)) (node (lf 2089211) (lf 81369229328392) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9740205152082650513412) (lf 3178765) (lf 140753058463758) (lf 9740205152082650513412)) (node (lf 64325255864341) (lf 86867056287774) (lf 64325255864341) (lf 64325255864341)) (node (lf 1513262256791060552) (lf 131955757547606) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 132507057627309) (lf 16846094344) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782145171) (lf 3522875) (lf 140751985213476) (lf 118209782145171)) (node (lf 11511308769138242404392) (lf 1116992771199623222) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1827027) (lf 8264898036627138740254) (lf 1827027) (lf 1827027)) (node (lf 16577896691) (lf 1062939682415673380) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368103) (lf 3342697) (lf 130856380121168) (lf 1368103)) (node (lf 12819226783) (lf 1135039058432458864) (lf 12819226783) (lf 12819226783)) (node (lf 843811) (lf 9298077839840896450600) (lf 843811) (lf 843811)) (node (lf 135805189939383) (lf 14496784464) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11068532865973856059428) (lf 12214362166) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259986953) (lf 98967723868206) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755017) (lf 9298167918430513791028) (lf 66527500755017) (lf 66527500755017)) (node (lf 9445872513900345131228) (lf 1044926379994693640) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1597573) (lf 141304359002361) (lf 17180524552) (lf 1597573)) (node (lf 11745452199) (lf 15033172035) (lf 11745452199) (lf 11745452199)) (node (lf 1679563) (lf 136351522422836) (lf 1679563) (lf 1679563)) (node (lf 136905372803241) (lf 9371864829330008408128) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1215988393071165446) (lf 3490077) (lf 1153022669609173012) (lf 1215988393071165446)) (node (lf 9002857885867424759956) (lf 963862690173468712) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12617996332616565440534) (lf 8855148809891132719132) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13503521126143666995246) (lf 138001057775630) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14832345237) (lf 3375433) (lf 882806687403638840) (lf 14832345237)) (node (lf 11585104750432842235930) (lf 1144024264971190339) (lf 11585104750432842235930) (lf 11585104750432842235930)) (node (lf 8389369885) (lf 8855337962174994251806) (lf 8389369885) (lf 8389369885)) (node (lf 112434528969722038816768052) (lf 140748629696550) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 8486285992611741450374) (lf 3252619) (lf 1153055660864077932) (lf 8486285992611741450374)) (node (lf 581699) (lf 138548935098396) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 7896071249239915102252) (lf 7852597349) (lf 7852597349)) (node (lf 136905775554745) (lf 17181925592) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 2483134469) (lf 9482770506747171700960) (lf 1062940778772611084) (lf 2483134469)) (node (lf 16174653609) (lf 711654507528044572) (lf 16174653609) (lf 16174653609)) (node (lf 59929625468997) (lf 117660629778496) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943819) (lf 9150666036628746534988) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004465171) (lf 3260711) (lf 1153012774138593302) (lf 29139004465171)) (node (lf 101717107957927) (lf 1008913530458210348) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 9371729701549977747484) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372026984762366017710) (lf 1062934734143586324) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 123158188507292) (lf 3359063) (lf 1153056756886061112) (lf 123158188507292)) (node (lf 9224227824150015983770) (lf 1144026463994478659) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843423) (lf 8264916056523206393896) (lf 1843423) (lf 1843423)) (node (lf 66528440377431) (lf 140754334187576) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 10920940896786378424328) (lf 3539325) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 125907571875973) (lf 139648580960286) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547845) (lf 9371909854331165917228) (lf 16443547845) (lf 16443547845)) (node (lf 136904835801273) (lf 140754334613612) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 4764852231) (lf 3416479) (lf 1062930883167813646) (lf 4764852231)) (node (lf 12282388627) (lf 1144000075715338268) (lf 12282388627) (lf 12282388627)) (node (lf 16040845511) (lf 123158993305676) (lf 16040845511) (lf 16040845511)) (node (lf 110016382146554406048989228) (lf 16844439560) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1237015) (lf 3359031) (lf 882795692287361060) (lf 1237015)) (node (lf 35737953558581) (lf 963869282075697204) (lf 35737953558581) (lf 35737953558581)) (node (lf 761883) (lf 9371864809538799108124) (lf 761883) (lf 761883)) (node (lf 17248952559) (lf 140747555692566) (lf 17248952559) (lf 17248952559))) (node (node (lf 99517413531813) (lf 3514795) (lf 9076861041537218084932) (lf 99517413531813)) (node (lf 16980091061) (lf 1117010363385823299) (lf 16980091061) (lf 16980091061)) (node (lf 17248821471) (lf 8265006128515753967656) (lf 17248821471) (lf 17248821471)) (node (lf 140204444672231) (lf 138001997496390) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 90068884478223274941366282) (lf 11275624488) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118210990497927) (lf 98967589650476) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 7379517383576880857140) (lf 16577798375) (lf 16577798375)) (node (lf 68727329366077) (lf 891795194289242120) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2885787659) (lf 3211535) (lf 140753998102542) (lf 2885787659)) (node (lf 93091568025198314593337380) (lf 1008895937332641822) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 131956428636256) (lf 5839167571) (lf 5839167571)) (node (lf 139104127393965) (lf 138004547862536) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782145159) (lf 3440961) (lf 1153052357497307172) (lf 118209782145159)) (node (lf 136901614297269) (lf 918839888039215168) (lf 136901614297269) (lf 136901614297269)) (node (lf 1728715) (lf 9371702681051725103134) (lf 1728715) (lf 1728715)) (node (lf 16577880243) (lf 1130538757407031332) (lf 16577880243) (lf 16577880243))) (node (node (lf 56628540203047) (lf 3211631) (lf 1108015258624950352) (lf 56628540203047)) (node (lf 1581121) (lf 1144050655733727352) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 9298122875837170237480) (lf 1925349) (lf 1925349)) (node (lf 9150697582724241866934) (lf 138004547862608) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11611234469) (lf 13422362659) (lf 11611234469) (lf 11611234469)) (node (lf 57729796874249) (lf 112161863598126) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 8855337975369133785142) (lf 66527500509225) (lf 66527500509225)) (node (lf 9335178535360133824700) (lf 118759604289544) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 286725) (lf 1720444884832141406) (lf 107757508788232) (lf 286725)) (node (lf 15906349229) (lf 13691543628) (lf 15906349229) (lf 15906349229)) (node (lf 128107668906183) (lf 136351119769646) (lf 128107668906183) (lf 128107668906183)) (node (lf 108807751488355205487591464) (lf 9150666024534118629430) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 42333143932939) (lf 3195157) (lf 1153011674492731412) (lf 42333143932939)) (node (lf 99517816152213) (lf 1144001175226966046) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 138554572243056) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298226494919463764140) (lf 137999849668620) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 963870386419851398) (lf 3178821) (lf 8707691956389057855526) (lf 963870386419851398)) (node (lf 136902151184553) (lf 1008911880586788928) (lf 136902151184553) (lf 136902151184553)) (node (lf 9224371956932425629850) (lf 9150359766565317345310) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528306159669) (lf 1130511269750145062) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 88859811120685952352403462) (lf 3375473) (lf 140753327816812) (lf 88859811120685952352403462)) (node (lf 21475369016) (lf 95667980976156) (lf 21475369016) (lf 21475369016)) (node (lf 1990887) (lf 9371954888128416448552) (lf 1990887) (lf 1990887)) (node (lf 66528440393785) (lf 17180876880) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1204363) (lf 141304358969569) (lf 1108015258624950280) (lf 1204363)) (node (lf 131403384971431) (lf 16644333688) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 112162400469046) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 9298122889031309770816) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1543675923) (lf 3490079) (lf 1071938082557263892) (lf 1543675923)) (node (lf 31339772796967) (lf 783720904101576748) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110881991) (lf 9371702679952213475356) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175194343) (lf 129752774836238) (lf 16175194343) (lf 16175194343))) (node (node (lf 12819095703) (lf 3293515) (lf 140749837041720) (lf 12819095703)) (node (lf 2056381) (lf 963882476215304259) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 9298122870339612098590) (lf 14832738461) (lf 14832738461)) (node (lf 139104933028021) (lf 138003206307896) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 22542605918217) (lf 3424633) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 98966650126366) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 7527172396562072010796) (lf 7315693605) (lf 7315693605)) (node (lf 136905775456441) (lf 1130538761970434152) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 11074183301) (lf 9482761497348356702400) (lf 140750642249740) (lf 11074183301)) (node (lf 1974465) (lf 864780749122306076) (lf 1974465) (lf 1974465)) (node (lf 100344827939107644646129676) (lf 139650862661696) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722712141) (lf 1117015860944044116) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10182836931262867980292) (lf 3162411) (lf 9076861016248450646038) (lf 10182836931262867980292)) (node (lf 135802102669463) (lf 1144008874291871788) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904298930377) (lf 7527136358968959959068) (lf 136904298930377) (lf 136904298930377)) (node (lf 62129722695761) (lf 1130494776001740822) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 417827) (lf 3359067) (lf 118760409792580) (lf 417827)) (node (lf 8389140541) (lf 123158389325908) (lf 8389140541) (lf 8389140541)) (node (lf 2089183) (lf 9150395800859894513704) (lf 2089183) (lf 2089183)) (node (lf 66528440148023) (lf 138003206406212) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 128105521160359) (lf 3473791) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026930679425286276) (lf 105564391079976) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449944167) (lf 9298239971626505338924) (lf 7449944167) (lf 7449944167)) (node (lf 9445854497302006923448) (lf 140754334679156) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 140748628738062) (lf 13355901063)) (node (lf 31339638579237) (lf 819744752982736926) (lf 31339638579237) (lf 31339638579237)) (node (lf 15973728454) (lf 14362001492) (lf 15973728454) (lf 15973728454)) (node (lf 139104127639725) (lf 137999849668616) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47832447049751) (lf 3211577) (lf 1044925280483409956) (lf 47832447049751)) (node (lf 66524279136297) (lf 864791188510081078) (lf 66524279136297) (lf 66524279136297)) (node (lf 1007699) (lf 8855446047466539712540) (lf 1007699) (lf 1007699)) (node (lf 1153054011731837160) (lf 1130504672546062372) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 125905692565637) (lf 3309923) (lf 140750776565830) (lf 125905692565637)) (node (lf 12953575607) (lf 1144031961552699459) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942040) (lf 9150485872852442087464) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 136905775308983) (lf 1130533262130511942) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15772016811) (lf 11677319203) (lf 15772016811) (lf 15772016811)) (node (lf 8486466154191170060422) (lf 11543412780) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 7896107282434980642868) (lf 16040911015) (lf 16040911015)) (node (lf 114852565098911132447113276) (lf 1044925280483049480) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 286739) (lf 141304358887615) (lf 108857020432392) (lf 286739)) (node (lf 61026049810471) (lf 1335380) (lf 61026049810471) (lf 61026049810471)) (node (lf 127556839325892) (lf 105565196386356) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835915977) (lf 9298059838636526469184) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42334217805837) (lf 3277079) (lf 8707610881700160389140) (lf 42334217805837)) (node (lf 134702859493557) (lf 783718705078321192) (lf 134702859493557) (lf 134702859493557)) (node (lf 12544200348022960848916) (lf 139654889193596) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129856929839) (lf 16844980236) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1302683) (lf 3342661) (lf 140748629082150) (lf 1302683)) (node (lf 1116994424628740264) (lf 1135012670153392192) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8389402717) (lf 7379562407478526738462) (lf 8389402717) (lf 8389402717)) (node (lf 68727597867093) (lf 1044926383417786406) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 127005875314855) (lf 3539313) (lf 140753998905462) (lf 127005875314855)) (node (lf 1581245) (lf 109961632350236) (lf 1581245) (lf 1581245)) (node (lf 1925315) (lf 7527082324569524437036) (lf 1925315) (lf 1925315)) (node (lf 13872496543863466164280) (lf 129756868862060) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 7158066364012550996100) (lf 141304224751857) (lf 129749619949580) (lf 7158066364012550996100)) (node (lf 16174669997) (lf 16912769148) (lf 16174669997) (lf 16174669997)) (node (lf 59928551710789) (lf 131953610063926) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 9371864833728054919240) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 3227941) (lf 8781713109969049321492) (lf 10134659219)) (node (lf 30239992635415) (lf 918828887084392492) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 7527046286976412385308) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114718443) (lf 1130493676355878932) (lf 17114718443) (lf 17114718443))) (node (node (lf 12953313437) (lf 3490125) (lf 1108004267937939512) (lf 12953313437)) (node (lf 2056383) (lf 1008918479804039244) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 9298275992726942973982) (lf 6510338135) (lf 6510338135)) (node (lf 9298276040563618513076) (lf 1130533261190987832) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 57727112241161) (lf 3219847) (lf 57727112241161) (lf 57727112241161)) (node (lf 55531042086981) (lf 112160789856286) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 9298077842039919706156) (lf 15906709733) (lf 15906709733)) (node (lf 141303956283577) (lf 1130534364192292972) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1105927) (lf 3219847) (lf 17181638668) (lf 1105927)) (node (lf 3557187603) (lf 918841536836894748) (lf 3557187603) (lf 3557187603)) (node (lf 1062970472097464516) (lf 123158724870216) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722662957) (lf 9372081014206750490710) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 99516339626117) (lf 3359023) (lf 8560036937906308562980) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 1008901984982138926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354006221000) (lf 9371810766343270563868) (lf 136354006221000) (lf 136354006221000)) (node (lf 1657386792662138960) (lf 1130512368188047382) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1466531) (lf 3539291) (lf 140750642348100) (lf 1466531)) (node (lf 4094009373) (lf 136347495596099) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348688) (lf 7896026211044618059816) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 69826975031351) (lf 1130534361507938372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15637881001) (lf 10469269532) (lf 15637881001) (lf 15637881001)) (node (lf 12027736542807803314182) (lf 117659019165736) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986864231) (lf 8265006131814288850990) (lf 7986864231) (lf 7986864231)) (node (lf 1040507) (lf 17179983880) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1188972292462395396) (lf 3260681) (lf 17180524558) (lf 1188972292462395396)) (node (lf 64324987412501) (lf 918823944785068062) (lf 64324987412501) (lf 64324987412501)) (node (lf 62128917192781) (lf 16912449620) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823917) (lf 138001997414408) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10256777044239291965446) (lf 3391803) (lf 1107975676206120996) (lf 10256777044239291965446)) (node (lf 66524816023593) (lf 1008906383028650038) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810635) (lf 6346436652957855711262) (lf 1810635) (lf 1810635)) (node (lf 7986896979) (lf 138003206144036) (lf 7986896979) (lf 7986896979))) (node (node (lf 8412490009117514285188) (lf 3228009) (lf 9076861042636729712710) (lf 8412490009117514285188)) (node (lf 12819292335) (lf 1144037459110920259) (lf 12819292335) (lf 12819292335)) (node (lf 827427) (lf 7896125290236420390952) (lf 827427) (lf 827427)) (node (lf 140204310323415) (lf 140750777180230) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 59926403964941) (lf 12080930868) (lf 59926403964941) (lf 59926403964941)) (node (lf 40136939708425) (lf 136350985551916) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 1008905279020630068) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224522429) (lf 891803990382395400) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 1138821) (lf 9445881521099733975230) (lf 14496169992) (lf 1138821)) (node (lf 1360147563759878182) (lf 14362001475) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 7181279307) (lf 117659824472116) (lf 7181279307) (lf 7181279307)) (node (lf 136904835899561) (lf 8855355995265201438784) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 25840603750411) (lf 3391773) (lf 828743700665794580) (lf 25840603750411)) (node (lf 134702322458773) (lf 900812295390167080) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003799) (lf 6641539521041959993372) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826438324271) (lf 138005084798988) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10478164998020038606868) (lf 3260743) (lf 9076861025044543668262) (lf 10478164998020038606868)) (node (lf 499739) (lf 1144021520621748288) (lf 499739) (lf 499739)) (node (lf 6241820701) (lf 9150449838557864919070) (lf 6241820701) (lf 6241820701)) (node (lf 68727329300533) (lf 1130534359494672422) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 127005875298439) (lf 3309941) (lf 1153056760107286632) (lf 127005875298439)) (node (lf 17248559289) (lf 123155772080156) (lf 17248559289) (lf 17248559289)) (node (lf 8929278100447367282850) (lf 9150404810258172526636) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141303956300021) (lf 138005085618292) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 2483101701) (lf 141304224686273) (lf 90165322481676) (lf 2483101701)) (node (lf 1974447) (lf 17046683715) (lf 1974447) (lf 1974447)) (node (lf 44535388872717) (lf 109964048269376) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1117004865827668044) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 3162407) (lf 738672807629848598) (lf 14161207443)) (node (lf 11437233557518980268054) (lf 963864884029186092) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 8191327264458147414166) (lf 9150359765465805717532) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140203773452463) (lf 1130504671472320532) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1581213) (lf 3424597) (lf 1153051259327840312) (lf 1581213)) (node (lf 1400987) (lf 1135019267223158860) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 7379472340983537303592) (lf 6376054815) (lf 6376054815)) (node (lf 1135043461982748852) (lf 1107986673805738040) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 57728185999369) (lf 3441021) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115943859833552900) (lf 131951999451166) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 8265105209906579554348) (lf 16443613413) (lf 16443613413)) (node (lf 141303956185305) (lf 1108015258960576620) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 140753326931980) (lf 4764803079)) (node (lf 12282405043) (lf 1116978477548462108) (lf 12282405043) (lf 12282405043)) (node (lf 1062970472097464516) (lf 139651399532616) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 59930162339885) (lf 138004682096667) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 98966046916740) (lf 3227955) (lf 8560118002699601379364) (lf 98966046916740)) (node (lf 9076653869361651826838) (lf 98961684193332) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761939) (lf 8265060165114212745244) (lf 761939) (lf 761939)) (node (lf 16175194349) (lf 1130533258909286422) (lf 16175194349) (lf 16175194349))) (node (node (lf 88255274378863047984037892) (lf 3440993) (lf 140751985475652) (lf 88255274378863047984037892)) (node (lf 16980123837) (lf 1008923970718318659) (lf 16980123837) (lf 16980123837)) (node (lf 193520556818512) (lf 7527136365566029725736) (lf 193520556818512) (lf 193520556818512)) (node (lf 140204444672243) (lf 140750642962500) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7181017131) (lf 10603749406) (lf 7181017131) (lf 7181017131)) (node (lf 15503794375) (lf 138549740404776) (lf 15503794375) (lf 15503794375)) (node (lf 7986798631) (lf 8855446057362144362542) (lf 7986798631) (lf 7986798631)) (node (lf 2056435) (lf 1071938082556772360) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1188989886728839174) (lf 3195149) (lf 1108015258624950286) (lf 1188989886728839174)) (node (lf 33538661720085) (lf 107212987596830) (lf 33538661720085) (lf 33538661720085)) (node (lf 1513271052884082760) (lf 136353804124246) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 139104127590605) (lf 127553751547912) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 100615985488007) (lf 3350935) (lf 1153049058962374692) (lf 100615985488007)) (node (lf 11511308769138242388008) (lf 1135007172595253302) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1827019) (lf 8855193846986918133790) (lf 1827019) (lf 1827019)) (node (lf 16443662547) (lf 1130533259848810532) (lf 16443662547) (lf 16443662547))) (node (node (lf 30239724216359) (lf 3359083) (lf 135254426697808) (lf 30239724216359)) (node (lf 17114325167) (lf 1135039055815114819) (lf 17114325167) (lf 17114325167)) (node (lf 942147) (lf 9371864816135868874792) (lf 942147) (lf 942147)) (node (lf 9372063017957968363734) (lf 16846094416) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 11068532857727317475340) (lf 12885426211) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729796874309) (lf 100067235512366) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 7527136373262611120182) (lf 66528037642313) (lf 66528037642313)) (node (lf 9445872513900345131196) (lf 1062940778772611080) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1138823) (lf 141304359002353) (lf 127557845188616) (lf 1138823)) (node (lf 16040452267) (lf 15033983072) (lf 16040452267) (lf 16040452267)) (node (lf 15772262603) (lf 138550545711156) (lf 15772262603) (lf 15772262603)) (node (lf 136904835670185) (lf 963875879145603136) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1215997189164187654) (lf 3522845) (lf 7305793440084505690132) (lf 1215997189164187654)) (node (lf 9002839869819446395028) (lf 1008898686447255592) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672278) (lf 9297870667660967264284) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13503584176538450182190) (lf 138001997414414) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 990895282651873428) (lf 3424585) (lf 972885284000137272) (lf 990895282651873428)) (node (lf 1564861) (lf 112161125466188) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 963857187447930910) (lf 15101305037) (lf 15101305037)) (node (lf 139104933028083) (lf 140754334040102) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8486322021408760414342) (lf 3277175) (lf 1153056760375722092) (lf 8486322021408760414342)) (node (lf 614467) (lf 139648446742556) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 8265006130714777223212) (lf 7047258181) (lf 7047258181)) (node (lf 141303956300009) (lf 1062977065811017832) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 4630618117) (lf 9482770506747171700928) (lf 140748628738060) (lf 4630618117)) (node (lf 1581229) (lf 756694358065217564) (lf 1581229) (lf 1581229)) (node (lf 59928551661581) (lf 123158187999296) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 9298276018015710412876) (lf 16040943787) (lf 16040943787))) (node (node (lf 46731190509587) (lf 3309863) (lf 972878684648570902) (lf 46731190509587)) (node (lf 105015777091751) (lf 1080958479508570156) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 7084369465202851627036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1974385) (lf 1130537656821645332) (lf 1974385) (lf 1974385))) (node (node (lf 1335331) (lf 3408215) (lf 891820483728162884) (lf 1335331)) (node (lf 1548349) (lf 1144026468625399884) (lf 1548349) (lf 1548349)) (node (lf 17114603743) (lf 9297933724652820332584) (lf 17114603743) (lf 17114603743)) (node (lf 66528440377399) (lf 1130512371275055172) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 11342766245) (lf 3359103) (lf 11342766245) (lf 11342766245)) (node (lf 125907840311429) (lf 94569274638376) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547813) (lf 8855446056262632734764) (lf 16443547813) (lf 16443547813)) (node (lf 9445854497302812360920) (lf 1130537662861443182) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 2617434119) (lf 3449251) (lf 140747420631054) (lf 2617434119)) (node (lf 16308953267) (lf 1144021518205829148) (lf 16308953267) (lf 16308953267)) (node (lf 130856783528134) (lf 131955086458956) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104396091627) (lf 137998775795720) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 30238650327059) (lf 3408183) (lf 1153029267752779812) (lf 30238650327059)) (node (lf 31339772813353) (lf 1116991674574110772) (lf 31339772813353) (lf 31339772813353)) (node (lf 778323) (lf 1008892084881096732) (lf 778323) (lf 778323)) (node (lf 141303419347177) (lf 140754333909014) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 125905692598437) (lf 3539297) (lf 1153051260133146692) (lf 125905692598437)) (node (lf 12684992669) (lf 1135024762163740707) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474265) (lf 9298023796645367906344) (lf 141302345474265) (lf 141302345474265)) (node (lf 140204444672215) (lf 118760544624710) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 11745468587) (lf 11274838056) (lf 11745468587) (lf 11745468587)) (node (lf 127007083520135) (lf 100067101294636) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638257863) (lf 9150404814656219037748) (lf 15638257863) (lf 15638257863)) (node (lf 14020088513050675347548) (lf 747687700647411720) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 5033271307) (lf 3244303) (lf 6125057704176870785044) (lf 5033271307)) (node (lf 93091568025198314593337364) (lf 1080950779504255006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 136354475212896) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007368016167116) (lf 138004682096648) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 819742003734659206) (lf 3473729) (lf 7305739406784581795878) (lf 819742003734659206)) (node (lf 136902151184567) (lf 918839882200670272) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056403) (lf 6420241643651337650206) (lf 2056403) (lf 2056403)) (node (lf 16309182643) (lf 140748495478820) (lf 16309182643) (lf 16309182643))) (node (node (lf 56628003266567) (lf 3244399) (lf 140753326932048) (lf 56628003266567)) (node (lf 175926223011896) (lf 1144052856904466556) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990885) (lf 9371909852132142661672) (lf 1990885) (lf 1990885)) (node (lf 9372063017957162926262) (lf 138004682096720) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15906218155) (lf 13423108168) (lf 15906218155) (lf 15906218155)) (node (lf 12101532530700077023300) (lf 11677630510) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 108807751488355205487820872) (lf 9150485880549023481910) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 2089087) (lf 1044936275599491080) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 548869) (lf 1720444884832075870) (lf 118760409694216) (lf 548869)) (node (lf 1062952877763674276) (lf 13690830915) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906181) (lf 138550143057966) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205353373736) (lf 9372026953419035902006) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 24740957888517) (lf 3277077) (lf 6789149498030877360148) (lf 24740957888517)) (node (lf 134702322573461) (lf 1144021518340046878) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158293) (lf 139654083887216) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298240007367613317292) (lf 138001057775628) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 237595) (lf 3195205) (lf 1153022670817132582) (lf 237595)) (node (lf 864792845495992488) (lf 1008911876090257472) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810525) (lf 9297933719155262193694) (lf 1810525) (lf 1810525)) (node (lf 68727329415253) (lf 1130512369261789222) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 100617059377319) (lf 3408241) (lf 140753462034542) (lf 100617059377319)) (node (lf 1581247) (lf 98966515908636) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 9372080988917983051816) (lf 1892547) (lf 1892547)) (node (lf 66528440295481) (lf 17181925456) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1335435) (lf 141304358969537) (lf 140753326931976) (lf 1335435)) (node (lf 1071961176664260774) (lf 16643981379) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535388921925) (lf 12214501430) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052579047833768) (lf 9371909865326282195008) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3422724115) (lf 3522847) (lf 1044953870738718740) (lf 3422724115)) (node (lf 31339772698647) (lf 810742501865848876) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 6715389547731715719196) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114734831) (lf 17180876814) (lf 17114734831) (lf 17114734831))) (node (node (lf 14966579351) (lf 3375437) (lf 1044953873154637880) (lf 14966579351)) (node (lf 1564851) (lf 963882483530252364) (lf 1564851) (lf 1564851)) (node (lf 16980353181) (lf 9371909846634584522782) (lf 16980353181) (lf 16980353181)) (node (lf 136905641205941) (lf 1044936279022436408) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 57727112241189) (lf 3449251) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728707) (lf 100066161770526) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 9298059827641410191404) (lf 7852564549) (lf 7852564549)) (node (lf 136905775325369) (lf 140753058881640) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 13221666949) (lf 3162371) (lf 14496169996) (lf 13221666949)) (node (lf 1080969475363537064) (lf 900805692213452828) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 100344827939109294114897932) (lf 112163608428616) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792478797) (lf 1144037459110920276) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10182981046450943836164) (lf 3375405) (lf 6789149506826970382372) (lf 10182981046450943836164)) (node (lf 135801968418967) (lf 1144008871808360492) (lf 135801968418967) (lf 135801968418967)) (node (lf 1117015867454570696) (lf 7896071240443822080028) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13577312605488510992464) (lf 828747553654112278) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1351843) (lf 3391835) (lf 1044942872669454404) (lf 1351843)) (node (lf 4094074925) (lf 131948912214083) (lf 4094074925) (lf 4094074925)) (node (lf 1826975) (lf 7084369471799921393704) (lf 1826975) (lf 1826975)) (node (lf 69826975260759) (lf 1130531062973005892) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12416524453) (lf 3506559) (lf 12416524453) (lf 12416524453)) (node (lf 1026932878448541828) (lf 109962437656616) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986815079) (lf 9372026947921477763116) (lf 7986815079) (lf 7986815079)) (node (lf 9445854496202495295672) (lf 140754334695542) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 13356032135) (lf 3178761) (lf 140749836845070) (lf 13356032135)) (node (lf 31339638579221) (lf 864780749256523806) (lf 31339638579221) (lf 31339638579221)) (node (lf 130856783528134) (lf 15033172052) (lf 130856783528134) (lf 130856783528134)) (node (lf 130307900154029) (lf 101165472088072) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10256632915856606773254) (lf 3277113) (lf 1062939679261327396) (lf 10256632915856606773254)) (node (lf 35737953542185) (lf 100061195821110) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608356753915930) (lf 9150593952646429409308) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1990771) (lf 1130512369127571492) (lf 1990771) (lf 1990771))) (node (node (lf 125906229436549) (lf 3342691) (lf 1044953874094161990) (lf 125906229436549)) (node (lf 12953575599) (lf 1144031966183538774) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 9298059825442386935848) (lf 843877) (lf 843877)) (node (lf 140204310421719) (lf 1130534361642156102) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15771984011) (lf 11678277678) (lf 15771984011) (lf 15771984011)) (node (lf 1646665) (lf 117659287601196) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 9150485879449511854132) (lf 16577781959) (lf 16577781959)) (node (lf 141304224719085) (lf 1062939679260966920) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 548883) (lf 141304358756543) (lf 118760543928328) (lf 548883)) (node (lf 61026049810447) (lf 688195) (lf 61026049810447) (lf 61026049810447)) (node (lf 127557845983430) (lf 109963242962996) (lf 127557845983430) (lf 127557845983430)) (node (lf 136904835915945) (lf 9371846814931498893376) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9887652997285959254020) (lf 3293463) (lf 8781397857995132813332) (lf 9887652997285959254020)) (node (lf 101716973625493) (lf 810740302842593320) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509879316) (lf 6198817663272125448220) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 69826572574823) (lf 138004279394316) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1269907) (lf 3162439) (lf 1044953871946678310) (lf 1269907)) (node (lf 1116998273120780456) (lf 1135012667535679552) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6510321693) (lf 7527136360068471586846) (lf 6510321693) (lf 6510321693)) (node (lf 68727597867061) (lf 1130531060959739942) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 127004935774343) (lf 3359091) (lf 9076861061328427384936) (lf 127004935774343)) (node (lf 17248559293) (lf 112160655638556) (lf 17248559293) (lf 17248559293)) (node (lf 1925283) (lf 9297969755648862617644) (lf 1925283) (lf 1925283)) (node (lf 1693419988264583224) (lf 138004548747372) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1089541) (lf 141304224751841) (lf 747678904554258444) (lf 1089541)) (node (lf 1433769) (lf 16912449603) (lf 1433769) (lf 1433769)) (node (lf 42336231399437) (lf 136351656640566) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742795) (lf 9372026963314640552008) (lf 7315742795) (lf 7315742795))) (node (node (lf 12013707411) (lf 3260709) (lf 9076861015148939018260) (lf 12013707411)) (node (lf 65424633258023) (lf 94568939421740) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164759) (lf 774704903452196892) (lf 135804116164759) (lf 135804116164759)) (node (lf 140203773485231) (lf 747682760227078164) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15100797085) (lf 3244369) (lf 140751985377336) (lf 15100797085)) (node (lf 1466539) (lf 1080976071694614604) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 9372080983420424912926) (lf 8523620447) (lf 8523620447)) (node (lf 1135043461982863540) (lf 1130534360702631992) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 31338833158153) (lf 3375485) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412128261) (lf 10603888670) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 963864884029325356) (lf 16443580645) (lf 16443580645)) (node (lf 136905641238745) (lf 1130537662727225452) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1006706695) (lf 3227907) (lf 140753058463756) (lf 1006706695)) (node (lf 7717953587) (lf 85767544659996) (lf 7717953587) (lf 7717953587)) (node (lf 120960038027460) (lf 131954818023496) (lf 120960038027460) (lf 120960038027460)) (node (lf 68727060930637) (lf 9372026976508780085344) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 810733704834072708) (lf 3408175) (lf 8707610890496253411364) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 864790088998453300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454570696) (lf 9298059818845317169180) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1657386792527921232) (lf 138003206029334) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1351717) (lf 3318163) (lf 1044953873959944260) (lf 1351717)) (node (lf 8389107757) (lf 138546787287107) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348688) (lf 8264961092519480180776) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 113039213253971786519593046) (lf 1130537660042870852) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1044936279962468516) (lf 10940022812) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 98531217821732469624815622) (lf 123156577386536) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 9371846805035894243374) (lf 7449927751) (lf 7449927751)) (node (lf 1007723) (lf 882786895388639240) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1188989884648439812) (lf 3293449) (lf 135254426697742) (lf 1188989884648439812)) (node (lf 31339638464533) (lf 918821190502998046) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192777) (lf 17046683732) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091597) (lf 16844980232) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 100615985488019) (lf 3473723) (lf 140748494864420) (lf 100615985488019)) (node (lf 11511056563710617616424) (lf 1080963973643788342) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2056413) (lf 6715371534432717832222) (lf 2056413) (lf 2056413)) (node (lf 7986896947) (lf 1044925283906158628) (lf 7986896947) (lf 7986896947))) (node (node (lf 8412526037914533249156) (lf 3260777) (lf 127557845188688) (lf 8412526037914533249156)) (node (lf 12819292319) (lf 1117024657037197379) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 8855355982071061905448) (lf 942183) (lf 942183)) (node (lf 140204310323383) (lf 140750776918086) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 59926403915789) (lf 12080144436) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874311) (lf 138550008840236) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 9298122882434240004148) (lf 1908841) (lf 1908841)) (node (lf 139104664527069) (lf 91264834125832) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1204357) (lf 9445881521099197104318) (lf 127550328799240) (lf 1204357)) (node (lf 1360147563759878158) (lf 15033172003) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 5167996939) (lf 123157382692916) (lf 5167996939) (lf 5167996939)) (node (lf 128108474212521) (lf 9150503900445091135552) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 25840603750407) (lf 3440925) (lf 8560117993903508357140) (lf 25840603750407)) (node (lf 6936804533563976614036) (lf 918826688060915747) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 711654508668895260) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826438291503) (lf 17181925388) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10478164998020038606860) (lf 3293511) (lf 1153051258119880742) (lf 10478164998020038606860)) (node (lf 1007677) (lf 963880277192015907) (lf 1007677) (lf 1007677)) (node (lf 8389369933) (lf 9298023791147809767454) (lf 8389369933) (lf 8389369933)) (node (lf 68727329169461) (lf 1130537658029604902) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6715398561535624495238) (lf 3162487) (lf 9076870070726705397868) (lf 6715398561535624495238)) (node (lf 2105537) (lf 131951865233436) (lf 2105537) (lf 2105537)) (node (lf 1876069) (lf 9297978762848117375020) (lf 1876069) (lf 1876069)) (node (lf 136905775554793) (lf 138005219836022) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630585349) (lf 141304224555201) (lf 1062939679260966924) (lf 4630585349)) (node (lf 12953428137) (lf 17047249022) (lf 12953428137) (lf 12953428137)) (node (lf 51132727140365) (lf 112163071557696) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906726091) (lf 1135019264605585484) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 3211559) (lf 6789149499130388987926) (lf 7748434236364146507923)) (node (lf 11437512781245968695334) (lf 1008900880973791267) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9076798002144061571222) (lf 9297933718055750565916) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16040911023) (lf 118757658886164) (lf 16040911023) (lf 16040911023))) (node (node (lf 1843357) (lf 3473749) (lf 1153052358839484472) (lf 1843357)) (node (lf 2056363) (lf 1135019269370642508) (lf 2056363) (lf 2056363)) (node (lf 8523603999) (lf 7527046293573482151976) (lf 8523603999) (lf 8523603999)) (node (lf 2023543) (lf 1130538758749208632) (lf 2023543) (lf 2023543))) (node (node (lf 10920940896786378440740) (lf 3473789) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 125907840344261) (lf 136350046027806) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 9150548925446248644652) (lf 15906676933) (lf 15906676933)) (node (lf 141303956185273) (lf 1130538762238869612) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1543626759) (lf 3326211) (lf 738671705165299726) (lf 1543626759)) (node (lf 12148170899) (lf 1135014318951071772) (lf 12148170899) (lf 12148170899)) (node (lf 129757137707204) (lf 13690896460) (lf 129757137707204) (lf 129757137707204)) (node (lf 68726792233005) (lf 138005084799003) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 810733704834072708) (lf 3391797) (lf 8707691955289546227748) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 107214463991860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 9150503880653881835548) (lf 761931) (lf 761931)) (node (lf 141303419363561) (lf 1130537656955863062) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 88255274414891845003001860) (lf 3473761) (lf 1153049061109858372) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 1080981565829988419) (lf 12685058221) (lf 12685058221)) (node (lf 193520556802128) (lf 864783493069537320) (lf 193520556802128) (lf 193520556802128)) (node (lf 136905775538391) (lf 140750642700356) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3154468875) (lf 13087522846) (lf 3154468875) (lf 3154468875)) (node (lf 13490512007) (lf 139649252048936) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 9150593962542034059310) (lf 6912794663) (lf 6912794663)) (node (lf 2056427) (lf 747680004065902600) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1188989886728839172) (lf 3244301) (lf 140753326931982) (lf 1188989886728839172)) (node (lf 64324987297813) (lf 963859941058854942) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513271053890756684) (lf 138552827412566) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 139104127590573) (lf 138004279394312) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118208171532423) (lf 3375425) (lf 9076861023945032040484) (lf 118208171532423)) (node (lf 106115288719541) (lf 1144014371850010678) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 9150341752166807830558) (lf 2056415) (lf 2056415)) (node (lf 16443662515) (lf 1130534359360454692) (lf 16443662515) (lf 16443662515))) (node (node (lf 56628003282983) (lf 3195245) (lf 17181638736) (lf 56628003282983)) (node (lf 17114325151) (lf 1144046255204073539) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 1008898681950863400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9372063017957968363702) (lf 138004279394384) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 11068532865973856059404) (lf 12886237248) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535120437257) (lf 105564793733166) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 9298023804341949300790) (lf 66528037642281) (lf 66528037642281)) (node (lf 9445872513900345000124) (lf 140748628738056) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1204359) (lf 141304359002337) (lf 135254426697736) (lf 1204359)) (node (lf 12819226791) (lf 16107044899) (lf 12819226791) (lf 12819226791)) (node (lf 13758980235) (lf 139650057355316) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063176) (lf 1135012667535818816) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1215997190170861578) (lf 3359007) (lf 882786896194338836) (lf 1215997190170861578)) (node (lf 9002857884217955877012) (lf 1080956280485314600) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748167) (lf 9371657643955939688476) (lf 119311441748167) (lf 119311441748167)) (node (lf 140203907735787) (lf 16844980238) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302559) (lf 3457353) (lf 1153029269094957112) (lf 1302559)) (node (lf 1548467) (lf 112155823800387) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 1008893184392724510) (lf 16980386013) (lf 16980386013)) (node (lf 136905641320629) (lf 1130511270958104632) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 8486322024707295297670) (lf 3309943) (lf 1153056760912593012) (lf 8486322024707295297670)) (node (lf 680003) (lf 92369580261406) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 8855301941074556616748) (lf 7047258149) (lf 7047258149)) (node (lf 141303956299993) (lf 1130533264412213352) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 2483200005) (lf 9482770506747171569856) (lf 118759604289548) (lf 2483200005)) (node (lf 1974445) (lf 774708756574732316) (lf 1974445) (lf 1974445)) (node (lf 100344827939109294114947140) (lf 131954281152576) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 1080981565829988436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004465157) (lf 3326247) (lf 1153022669743390742) (lf 29139004465157)) (node (lf 135802505339063) (lf 1116987273641484332) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509769) (lf 7527091322972686172188) (lf 123709622509769) (lf 123709622509769)) (node (lf 62129856946281) (lf 1130538756333289492) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 303139) (lf 3424599) (lf 972886384317087812) (lf 303139)) (node (lf 4362575925) (lf 117653516222531) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 9371720700947792756776) (lf 1827031) (lf 1827031)) (node (lf 69827109511271) (lf 107762542051396) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 128104447402149) (lf 3383707) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026932878649893058) (lf 95668786282536) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15369543845) (lf 9150593961442522431532) (lf 15369543845) (lf 15369543845)) (node (lf 9445854497302812360888) (lf 1130538762373087342) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 90165322481678) (lf 4764917767)) (node (lf 16308920467) (lf 756694358199435294) (lf 16308920467) (lf 16308920467)) (node (lf 14899822790) (lf 136353133035596) (lf 14899822790) (lf 14899822790)) (node (lf 132507057873101) (lf 90170355646472) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 47830836371475) (lf 3424567) (lf 891802891542118436) (lf 47830836371475)) (node (lf 66524279136309) (lf 1116991671687995444) (lf 66524279136309) (lf 66524279136309)) (node (lf 778315) (lf 1134992876326518812) (lf 778315) (lf 778315)) (node (lf 16175177961) (lf 747687708499165220) (lf 16175177961) (lf 16175177961))) (node (node (lf 125906229469349) (lf 3162467) (lf 1153055658179723332) (lf 125906229469349)) (node (lf 16980091053) (lf 1135024764781297750) (lf 16980091053) (lf 16980091053)) (node (lf 15101305049) (lf 9371810772940340330536) (lf 15101305049) (lf 15101305049)) (node (lf 140204444672183) (lf 138003206422598) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 11611234443) (lf 11543085091) (lf 11611234443) (lf 11611234443)) (node (lf 15503909063) (lf 105564659515436) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 7379562419573154644020) (lf 15638257831) (lf 15638257831)) (node (lf 14020088513050675347516) (lf 828752495148040200) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 5033287691) (lf 3260687) (lf 6789140490831622602772) (lf 5033287691)) (node (lf 93091568025198314593222676) (lf 1116979577060089886) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 138553498501216) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368016167084) (lf 138005084798984) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 963857191810515078) (lf 3506497) (lf 828753596270444582) (lf 963857191810515078)) (node (lf 136901614297257) (lf 105558753960000) (lf 136901614297257) (lf 136901614297257)) (node (lf 1728667) (lf 7379472335485979164702) (lf 1728667) (lf 1728667)) (node (lf 9224480056519836713138) (lf 140754334023716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88858040197222780681601030) (lf 3285391) (lf 140753998102608) (lf 88858040197222780681601030)) (node (lf 175926223011896) (lf 86871887822876) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876163) (lf 8855446054063609479208) (lf 1876163) (lf 1876163)) (node (lf 9372058511608756486326) (lf 138005084799056) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 130303739125925) (lf 13422362691) (lf 130303739125925) (lf 130303739125925)) (node (lf 12101424440460528091144) (lf 117659421818926) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 108807751488355205487820840) (lf 9298059833138968330294) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 69826975227999) (lf 1062950674377408520) (lf 69826975227999) (lf 69826975227999)))))))
set_option maxRecDepth 524288 in
private def p39173 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1caa985c80921dd4c261cd83ca8977171c0da875305e21b9c1318730897312e427984baa60f1bcc2dd8594a60b13441e984caa6070e848dc530180a203ac0018072a5ff00dc03952fd85664b6a97dc8f512e617fa97cc3e70802180c2ce90daa5ef00d40189034a5eb174c24b83cea5e74b0c02a92f192e201cc16ac94f10dd0b4e169832705a94bbe2d787af0c494bb62d787b10c494bae02b80790021497609f925ca5b7050496d52e982820aa40d5818325161812973c099117322e4972c99b10f94b8e25483e4a5c3005c00980fca5bf004c07f52dd828206a40c0928f00e54b6e2e5805d03054b66379879b0ef50a864bf888c853b0a8418f829ca5af04243e6852f100a46a409052d58a7e0f4c25951f580ce47d23a7c5770e9e25844d68998a5a715143538810a4070dd49014d8f868a0cfc1a08d8e820b13bc274837110290406082801f02014b463af9230a59f0b9c39a52cd8b8e166c37485fd12d226ac4cb8750a59714c426b473598360bb4606472f8836117a343c7350afa1cba341c6870af61a0a964c325063a207c40b52c783ee4b164db88cb9316232a961c5c90c054b062df8170a57f16ec39652bd86da0b3295dc0ad01fd4ae62bc857b0d754ade47a8972a56b16dc8f14155827e00ec0f78154a56702b406a52b18fa61f4441f477da3b20cec37d82608ef31de42c2877c93630c6c4d889ae833f17a40cf52af939223ce18d890311e54ab64e188df934e237a955c5e110121dda954c7d323b14a9e3bb8775059612d24c8c9ad13214a960a581df00594a8e40486baa50f4a649438074a5430154944529f8552060a94ec0210b294a6e2eb929987360f32111c223101a1aea8c4d1890f1244b24c9c39b00c20f3a457c8af12fe264a94bc25506754a5602380d0a52705242f28594a523060c947d1b710cd128e05a84a3090522ae455928d935a21a2945d1b712d14a261cd83cd00e24a1e48792859356219a4dec9bd137e24c2941c3fb07de39b275ecf3304de3af2940c48b136a24d64d38934930f1f2c4c3527f8b2a1f5437c8504a4fb101c30f527b8bb2188293cc31b11ee26c64df88ea82b304fc8f5815890b726c442d927792a615422fdc5fb189d49d61a18380934b26d43c7885d90ba2692939c3450fbd1f7628687dca4e30e641d8526f915249b64d5890ea4d713c4281844ea4d30aa46a45267827e05523efc7cb0fbd1f763e587dca4cb1f2c1a587de8deb1f5437a5263873216741fa83b0a4c321dc456525f83fa0cea37ac6f50a094976137859f007e055a92dc2f1116a26ac4715259815a034292bc54906ee205a26bc4d70aa149563e985410ee22052929c34f0cae1f8a928c52d249f154c26bc383088f25644ad88fe8887110c26b8446a49b145c3278986a4970dac40b5249893a24fc45147f98a461fe2923c4210fae15143568817065218fa06cc7d10fee1fe437985b50b29034e069801701b1491602383c0a48721a4426c011109a212a920c7d30eaa205427986fea47f154c403923da34e254291dc375103148e62d883be837f16cc0df8622a46f052416081c5033948d62cf8154a46705240e082c1033948c61b88812a45f129c1f2522d8292177c0e1819a8ad31d4c2b48602a457141405a8482a453097419d522784aa0b3a912c3450705488e02380d4a2eb448c8b7878722e9239690a88e4a44302b408148198fa62062473c97f11cd487e1d08147009200b290ec5b708960efa4cac9ad1109215642a8994a43748544b552198b7e01241e15217929e242a90ac9ad115522ce131830a90b321644595213838606728f6c02d01030444040421f843e086c19d489fa3da227a908c51d241f106c2275209a412227a432c89f10ca25442a9520d8fa6067c2f285e91031482e2f4819ca41326fc4a852078b161cb2902d1ef0aa5480e3e985450d72205a900c1490bd6067a8ffc64103e547f64848877933621da443c97f110d25e64cd8978a3f7147422751f98fa21fe28fbc9ad120d47d62f5819ca3e7254449dc9bf127547c644a8952919326cc46451efa35e254a8f6c9bf135d25064ad8940927f217449f48e19282256c47051eb9216253c45851e991b2269c44b48138fa6204a8f3c907135a25aa8f2c70f06961f828f1c6350cfd26164c286ca8c5315e43bb46278c4e15e431451e190c226e28efc5e10eed26164de89bf130926268e38651136e1b2c42fc85f1311471e1a691c6a3bb469c4d751d38692474a8edc2d7065e089a8ecc14b029a0cea8ebc7d106be19ec3fd51d58bee1b328ddc7cb2375474e3e5851b0e1e1f82462c8f9112b26cc44a4849a3820dfa0edc849118a076a6d3c3450682369a46bc9b311ad47461d283a70a09473e23d848ea39b11ec24e51cb82c2081a8e4c65103ed471e28d86510fc5077612a81dc999f0d141a18cce83bb07741ab833aa38b041c28d8114a3871f2c174870f06fe1f7c8e0d1af11f146fe2418504a37b092c15c51bb8a361f828dcc5bb078946de4d588b4a36b226c1c251b3939246c61bf886390c624024afc84912be15da468c98b11a123364df88cc930f1b2c3f18987235f26cc4d851ad91ee46ae4df889ea353271c452c95b1149469e4df89bca34b0e0c44dc9bd137e23da430c8611135468e083850f068604522abc1090a6204822aac55709a615528d0c42108b9) (ReplayFast.packedGroup 6 0x6269a1804d00de177c1cd804d10d221c443389ad11ea26ac483884b1232222497a90ed0312101c86d938d09224e5a9c6c87111ea24649844189a102029482f85df009a27ec9c6801125de1bcc0c581890ef62fe4248809501d14e5e840939721d6169c24483b2a72f16bc37987310e561dec12a939586b60a5a9c9c1a900e64a3c9c8c2a726a5000e0018fe0a71f05248fa537d80ea1ba43a9937d117d4a46030929100e94e3684090d321d60a741398c0ea7170e841e25389813a4b9448944b389f613d42595365920e26b40309364a70726ac444529f8bba07149b790db0b464a7c87353758bba165c0e1937526de4e0a2b6c56d0ace4e1e1538182a6ef245c9bb8752a7074e0c8735385858a0c3a9c1c5a321b54e0620d846280eb050403a533585520a9c99a90eca6d318b432d53638b6218829afc26305160a3484090eb09120294064535b839a4daa9acc5dd07461014971534b8b0e1624016533787360acc97a935326434c8448b53338b624d7a948d337117d48be1d185db080a48ba943d0e90797173c94c4003a1ca000c9b883cb03424a1c9ac858521c6068494386df0c4e165c20390db0b4e43ac9ab90eea50f165c77590e70b42168c87590db26c6161487183a1080e189c39892390e561b8c1ad87f8879715b42b39287266643b41e590c926d2014c154929087974d6c87392872696437c1e585df0b2e070c311840321de436c3d485a721d54d2e9a590e2a6674ccc94353618eaa16529add2870b424d6a37bc6f706754a1e2cb9381250e4d84871537583864dd29b0c5dd080a4d82177c26306f60bba943d0df00aa159c943534b8ace4d2a9c0d0e70b46436c9c090e308060e8491c841b08a614742685381a1be439c2d190db0ad6159c87180552686101c038887111ea24641e780ed89221332001d0e5000603b29bfc4030c454df647a89a0a6f7084482f5379935a25842bb525f8cfa1a043f8925ea6ef253c4cf53598b5a06849ac53758dbe1882485c1490339215642a890aa6e726ac4cb400380064dc61e690e28007000c871536f8bba100c2d88624a6db1a64037400380060684202936ba69a189a9b4d28d21a50f363da90ee8007437c1e6800321a54d9e1498730a6734d0c99c40038342000c871536592224a6a9b1c621269b1b8c8774003a686000c864805526734ce4037400380aa0e6c0a485df246e067485a82a3058643b497a8497121e24544d5897f10ce2234037800301d50f3686f8055073606840d490c90292177c0cd9331041243a482f85cf079a244c4cd887d0237027403c903481db439408d934d01da438a9add0eb0f5243ba94fc5ad26b501de0a0805300eb175494f400180ea000403b535f8806187a9aec2c3033903b62ee83a3080a0f9425484a7216a43b4028807510e221bc43388f5129e26ac4d088e911124d743c087bb21a60aac076535d8b5a4d829a6d34d2192437c97b935ca69b43949af90e321be4d0c3d1934ca6c30f2c30f535fa1ca046c2ef85ad03864d629a0c3a126814d762eb92a0a6b707149acc3cb0c414d5e3f3872a87971b74877411ba1ca439c1e5811b21c54d560e68624a68f175499990eca66b12c485a528d8f6e43ba909c89511411b9e0f2833a8d334a34483411b8bba0e8c20283e50952129c85a90ed00a201d4434887110de219c4d688f5129e26ac4b08983134222f44748889023643240a085d50566060a08dc5dd074610141f284a721da12a485a814902360a8c15591f5038a434a08dc5dd074610141f284a721da12a485a84910d3203b486987bb038a3592076c5dd074610141f284a9216a014425390ed093e12942488eeb1dd20bcc17880ed01d60dec131811f014a420437387530b9a43a422c850521de158c08d813a8dcf1b9c37490eb0f5e16bc398469982921e0434c90d3038a066c31382090d7a1aac874862d0b9a1a6a34cc78100a21e1407590eb21de003c00685af0c3e1af436b90e90c5a173434c87390aed0f2e86f90e321ca01549a1807110de253c45e921305464d4c86485df268e1e0443888f512320e6c99a90b525ea43b49aa85cf21d243bc40486d726ae061c310857d07954d5e1cd86bb0b160f2e1e584910ee94d569a590e4a683011c9a0533580aa4d0c038886f129e22f490982a326a6432499a934ca6a705042eb8182a42701549a1807110e223d448c9213253643229a8c5df246d4d3e98590e8a68f4d0c9a3934da1da174c9505347a68e432402a934300e221bc4a788e90f46484c15182c321a60bcc1bd934b0b9e43a4877856310121b5c421534ba6864a829a4c9b312a6153a909c5df0292484a99ac5df02924cd29a3c05526864d1699c8070a68700bc01b90db074216c49a0c40707894cfe0a082a725234a4403a533d80664a8299dc9172642060299cc871266f23d448c929aa66b0b2c90953338f3a43ba998c22124594cbe110819aa65b029407344cf8ac6133a480d0e3263e240297dd2fb117d240687190d30722310487783850ac6240463e890312ba1552995c2a70f1209cc92d92daa653004c01191b8a64f073c5e353258026007c068531da63a132a991c013003e0a4c06a5321929e22f298fc7b921dd4c762b190eea557178440492ab2637162c35d53198b32180a98bd3110c054c563019313a5324c469368968a61f1f9c986c67f0b16)) (q (ReplayFast.packedGroup 6 0xb240cf800310de253c45e930f219205042e592fd03024b6c87682a30f4e1de4985937b21d14c3e43888f512e6067c48c83a300063bac774814900ce17ac0e083e523ea066c20082c30576088410f90db21da43a42ce85c70c024be435e86bf0f021e0c87390ef21d616d4102930e833f434c0cf82c980023f820cfcfe1033e013c82f419f92320e8c001887110de23d44a78973117a0b24032819f21da171c3c3807525f243242f583e4833f000c2f3897b26b24be42e285cb21d2067c864535980064d649b882a3059643a486485c526af05040c142c990de253c45e887111ea25cc48c83a3000642d49ab92372192019c2f582c907ca43b42e392f8a46f05042e59386859324642f390b51fc24d5c43888f512e621a44d683a300063ba403383e508024be486d85710ae6171401b90e90442116c900905f059204a491b884b180a2edc63a80df012a00429abc86f129e22f443888f512e60e8c00187810f121e1c87590ed21de179c379935926e20a8c87492db0b8a432403383e50802436c2ce86010d7e439c2da9356a71b4d1c8405389858617a40cc937d8442118298ec7812639067e110819ea67705041e582112675246648c90dea6eb0b0c2f4877b03321bec10f838b061d4dc600187810f1243ac87786f326d720243ba535d9356219c000419f80c60524165819e92333f8448c8000a50f0884943535980061e043c4877b0de643aa48ccfe100aa21c447a891900064d562e492988ad325cc4d08568a69323d4438889126014a360a4928ca68f00cc039533580ca0f92995c3a300063bac7748bc707f2436c0239245078a13242be8579237f14741f2801f083614ec8df52ef8006019c99490c9265643aa94fc053253e052486452b780061e0c87590ef05260e54188529f80a6014486490b5251b0b048fa5285a69224ca91bc79f21dd43962e4931292fb17a49ae4879a50a21e22aec7e70cf90f3643892b70c010afe0018eeb1dd21e0c87790eb0aba16ec282841b077d03b635c923a801b1a640394003a1ca0f349468fe121ca000c1f3800d03424daa006d0e501da003485a806526b2438a006c2bf001a0acc87690e3057e0a8c1e690e501da177400183e7094e1dec2be9354857f003402983cd21ca03b42ee800307ce25f4976936f0c4e189487590db0b2e15f42d6839921ce438c0068141079a439407685dd1dd61b6437190e9057e174431690ed03061ba445f857711ea259a4c1c06526b125f687281cd079925ee1d1806509620f92006d0c91fc20f34872928d01da019c87285dd079a48dc85a805100060f9c0e292ed21d605240ce82c321da1ba4151819b04120e8c1f2849126de189c312929f21b61af435585ad073243a487385cd0c5a1a6c4bd897d135a266c4b0888b00190f368729371079a43248698fe101da43949778065216a0a9c99a85af21d6260c87682d30f0a30ba4c1d0e521c616b4873857d21a642d41e690c9054e417c0d4805301da177425387750ffa4d3c34ec1410ba20844316818313061a7299ad0d31fc203b49778065216a0f3486482a720be06a4029814121ca177400183e70c3e1af436c86df21d2439c2e882110c5a4d1c0c152ef879a43248698fe121ca03b42ee83a300060f9c1f28491266a4bbc875934d21da48bc871534d8352014c2ea878526f94bbe076800307ce43942ee85af269a187a91fc52f247d0f3687183cd1fc2438c87280ed00ce434c2ee800307ce0e8c1f28491245e4d6487690b5055601449ba81c326624dbc31392ef21d2436c36f90eb0732439c3748785011f173404740ed9fc203b4009802321be000c1f390e507da436c2d883c492ef26b44bb40ed81da438a232c41b0a0903b61e680ec88c3118427a8464879b0f3487253778b4e122438d525b823e03fa1e8c1a90552496c03a40ed87a203b29adc09d267f26ac43c43d1a1ca000c1f3935a81db438c7f090df267e43242eb806121a60e6c00183e721ca0fb40d490db0b62417c9bb861f0bb643b403a88bf11ea246407683d0a6ef175c03081410d7a1b6436f90e921ce08443168181268f1a6c4c1c8bf11ea260a9a0c5b126814cfe872800307ce070c91682350c4d23ae4df88eb0635023e3168753133226844d688f512c22244006c577001a03aa001d0e50006023c99f928d267e438c202935a857f129c3bd87750a8a0afc40b533f80ce43247f08065216a01348699377268e4cfa9bbd0c921a642d499f85d50ba243b487486d926ee438a999c5dd26654dde2ee8405094e187c2be930b0ee94cfe0d4933e811f43940478002a68b160c310533986ae0a7a047c08f21923f84026933921c54bde97b806ea6734ce486f53438a761592444c6f30ee9023e7f0808f21c5174e9c483ca811f023c3dd934300c642d40e285df21be0134010839b1dd63ba4037887111ea246497a83cb21da43a4161830d061e06641a98367044a0cec141825921021dec248818980660622047cfe121be023c8714189a71a01ba047d0d3009a023c03190c9268606a49a2408fa686434c1cd804d216a4e4c864808f0f021e8c3d790ed21d6174c24b82ab25ea1ba49bb408fa0be42d40268013003e06249a1806f10d221c44d688f510ea24641e590e901a2044c81a8079011e02440f584251112101c86d843d21ce4e5e2d686350da21a02444c13709a1) (q (ReplayFast.packedGroup 6 0x1f443fd499786a246ea1e1c3a107850efe1d083be8517018c14540ed8a8a03b24bdc5e712f525fe031935092fb0dc492a49738fa6495a48cc067240124561d092189227148c8eb490f865e0ca416749078fd621020c1c5cb02820e2c0c1490189da118a471c6bf0bf922d6273831b116a252a45fc5c707164bf20eec36d03b922d64ad88f0912323d445f488d835648da442c0ad24b200b4292841f08a521f620d8452909717849b545f3a5161802267c6352341131e2a0923a8767178431a8594876306ac3c3807507174a2c301428b82920b2c905419fa62618020c4d3110c01046e27d84bc8007000c7f0819f034206d4869811b00aa4a7c86f411ba1c6000c7f0819f035a43240d0818900ce17ac0da90d31dd23bac0ce838b02360a2c98f83108237000c7f0819f035a43240d081490312019c2f5819b20be08240da90d323ea0a8c94690b50746420405283b107ce0f9424880eb111a25fc43f811a87633f84001819f036a434c0d081ad2192062494690b5014a00cc82f83b3135a212c1d890db080227fc4fd92eb20690ece019886900dd0ec6001859d07323f84019819f036a434c7748eeb034206b486480670bd606741c5928d216a241c44283b326be122418887b321d50afe104809c8313000c86f85c907363f841f9818909220f3c48789ab10ce4bda141c90f1356219c037418980063f8486f83f3033e06b48648149036a434c0d081890582018c0cb92871226266c43e80031fc2067c0d690c90342018c0a481b521a60b040cb905f0412040408f80a08313438c00190b5031242047f0819f036a434c15f932321d6007c86f81ad219206847758ee90762488c141828b043e131c87684970f064c7c63a44c782920b0c2f4819887633f8400190b521be0fcc2f7840d18960ec424b90ec857f0afc85a44bb8a8e0f1620d845c833b05240ce819b0576087a15fcfe10006067c0da90d30312420486f839b07e606840d690c9057e43b497a891512fe223424b81490bde312c2068047078a065c15180eb0146035417d92b718e90f160018fe1033e06b49be90c88313000c7f090df033e06b48648149036a434c0d08189271243b20c4c0031fc20fcc24b81888763000c7f0819f035a43240a481b521a606847758ee90f4e4dd215fc14912f9067e7f08003033e0f9c1fc83f321b6437c87183a1057e01340298051219242d42f592e2857f3f84001819f07f2436c1d090e307e6437c1f38eeb1dd212ec15f8047248a0f142cb857d0b0215e42db85bb21ce43ac2638491094e12a487690b50b8e0ec43c186e90ea626744bf88bb12de4b6c2ff90c90d7e0704033932f21d1131e8df84c8857f12ec7f08003033e438c1f990df07ce0afc25490ef0f72133a15fcfe1210200cc25d8003033e438c1f990df216a029415f8491094e43b41d880eb111a25fc436806c857f3f840cf84bb057e0b6448042bf80060fe486d83a121c60fcc86f83e70f0217cc44890ed0f0643ac2dd9329098e0f141f2853b002e161424182be91230e842f383e500ce417c86488b502821e040c18181054608449a7877889773f84001819f07f2436c1d090e307e6437c1f384bb008e0f142bc8891216a12a499a48919fc2000c0cf83f921b60e8487184bb07ce011c1e285bb21d649141f990df21a624647758ee912e6124425284a7093e43b42e382ab0dd21d4c4cb89a1135623d4471889108360bc4075850504c6028c29280d692e73f84001819f07f2436c1d090e309760f9c02383c50af20fcc86f85ef07ca019c0e7932a8977067c1f38fe100060fe486d83f321be438c86983a1210200cc25d84a900ca0f942f385eb21da4324474c075116b22d44d5886700d912ee8698fe12102067c1f3800307f2436c1f990df21c6246485a80a512e6124425390ed0b8e0aac0758891111e23d44a789a111d21d4c37490eb0b7643bc3d584ba92e7067c1f380031fc20fcc86f90d321020fe486d90b525de0e842f783e50bce17ac87682d3039e0aac5e1496192a624ce4d9893292330e8400187890f0e43ac8769329094e179c1f2486f92e2253c4378000833f067c8714569918a0df22aed35d11690b26210867c858b1bd4915428d816214120cfcfe1000624640cf8491094e12a487690b50592434c14682c507630a8c15990c903824e3a146c0031fc2067c2488919094e43b425490b50592434c7758ee90f021e0c87790eb051a432497e82b3116a22ec4d5897f10ce2234980428d8726052403385eb038247d40cd82bb043e0a3418842c98f0e0aac162d3490b8e15a20cfc9191fc2067c1628053253e070486442c5833e24647f08003059242d41d8931d058a43b42e3938d00ca000c91082a3058243240a08183117e23d44b99358858b4c7448c82c9216a01940cf8fe10006179c16292d92466488487590c92102166c2e580330c06479c9c343b192320b2485a8065033e0e8c7f0800310d221c4437930f135a23d44a790c912c2241c4b988bd0282172c0c182a32442040c840801700664e1c87683b10c064be42cb859d078a436a1d8c3a300061cf43c190ef21d60ec486d840123710ec600183990b3a0ec42bb8601084a18ac35e864521ce16d42ae538780ca488484080030bce25ec96c840121d6436c2cd937b89124dc61cc83b2a6b3180c97c859b21d64c2e3d984cc8593) (ReplayFast.packedGroup 6 0x463c994922d20a54ca60098017002a40949c481a1204a487c8f690f7035e44ca916c2bf231e00bc009887f222a4094029922d00dd18962ee87bb080a1892916c867267e41d4812805300f2084404e487fa04a48b483a8209009e01e4037935b10cd0afe0178013204a06cc87b8049008a456c857905307f20afc9a9916c857f167481283f9036643dc0da9133035a44540d08fb71f6617ac83a819d009e0804144806f02d621a42de91f726f64662035c1a1232e40947db8fb320a60afc03590f710fe463c0d681b507e64454899936b22d921fe03590f7034240947db8fb326de44cc0d491152652019c43f536f834247b681291830f764dbc43fd37522d901ae812806b07ce414c0d08fb71f6606cc0d281af231e445489981490bbe25fc83a90c500f24df48b683a300ce4e3c0ce819b21de0a8c1908209092214fc04e887f26de0a843dd80eb096e028c27d91eca6df40949b79389a2b64e1e1fb917aa6fb40949bac3f122f50afe812803103423edc7d9935322da41d4027806f10d2219c43a933f057e463c0d681b50366445489990f726d7019c2f5819d26cf08041448168857f409403c804f26ce43dc0d2911500ce0afc9165367a04a00c40d085b302da07ac04984250786456c9afc43522f50f0e20183c2a6bb1edc8ce53598bd6066a9a9c28320494d460b7816d05124d3e0fd833a8507173c02a803105064a629a6c84710e6024a9a4c2a717854cee02e82a726ad4cde12a836d05a14cd627484b6a65f16cc0b6532ba4be22a217ac8e505e94ca62ef85b31216066c0b781dd02d94c8e2df816ca643055c87b531f8a7e4e0298ec6db233947f68fe8092a62b0f9c200915b22f61b0c90648dd8b9606b40c0445791ba0ae2228c45109da115a987d20f083613a422e521da43a4792986c26301a54c1e38e8594a5f3047c09d52f79196235297ac55111e2254a979c255052d4bbe2f4819a814307942ca409f89e613ec23140098142002404f52eb89f2140c22f52e98b92167498a52e38a8e04a296ec54b02754b4e2ec85ad0da21882967c43324c5181e3038474a59b1b6493d52c988361132960c37106754ade28f87f2a54f22548d1529f8b321b142fe488d80ba223292dc39900f2479401e8905267e211c04d80a324b522fe2ce88bea537037c4264189a5321b0c0c452878de61e54425527d92d2497e9369034a4bb1be424152578b321b1430052558b361e2430151e5807a4792929c5a726e149362a3836f0251213e427809ca4971ed491b5245854e480291dc5db0f2e2222427d2e5109d181e49789088c0b181c2b38604a47316dc43e50df8f0e437a91bc6e30c4d48d62a48128a467107c04051db86da476a915c43524e148768f3920ca43346ac090520d8b3a1802905c5e307c9480681a91f5a64242d28f2c43524c5475e3c3805921bd472630a87a30f5e1bfc2ca51c789e613ec22f51bf884600b245cc09d117206028dec2210bca066a875c4e921d546ee29d872ea373221c00851a18bd60f92877c5dd07c943b604a884ca1d713b422f50e98b6a497a873c50f0aa10b168e882c4a1c717a4953419d8382067234ec0590d39437e2e592e8a1b7014c96e49bf87e64bca4d9c7cb249926263e589888763172c1d849ad8b9e4cea1e8c05307a126ae3c192cc934f0524906499b869e47224c7c2a9269915b602e856c93170e8498349758f664d9a4b3c061266d25961cd92f492c701849c8495b86f64b3a111c6db0445256609f9234929f1f2c929494d8b6249f208ac1070229048e08481228fcb1f2c3f24157827e055a08bc107022d04660838118876b0e641da494b85b646f2090c109024106160a0818482ff05040bf43cf87360f3a0c0c1410301200e3e68802900b1f3440248018f9a20024a4c7cb238d240e3e591e48fc31f2c3f047e38f961f8a403c7cd100d229e48188a6913b240c44e492192b62482496c95b12b123d64ad892c90af23d442b487191ea21c2476c94f11d9214e4a78852922f253c48b488f929e223a440c94f110124ae4c5892a923f262c48f48c39316230a48ec9a7123923664d388d89183269c46048f1936623c2428c9b310a124a64d989288de326fc3784633937e18ca491c9bf1245236e4df88da8833266c20c492f933624ba477c9ad11dd21d64d68874908f26ac42346f1931e1bc2319c9750c6515de4b38576928f25942bb494592c615da273c94d09cd24964a484e69247251427349219296139a478c94709cd1066491841891df248420c48ed924a106218dc8f106352356477831a90a323b418d425391aa094a008c8510021213e4278010908f211c008485390a6004242bc8570021434e3f385b5261943262c5867e8797016c1e550b580c24d4a840c147258105562d2815489470e9c251505f8fa64b4a81ac06125353f8629e92c88ff31f443fc4eeb83624972774c3a1248927ee3e9924a93430e8490e499d874248e20dfc5df037d02de08780b68dff1f5437f41e9829607a2408c7d3102120563e98814902f1f4c40b419b8292066a0ccc14903310476085811c82e3051c0b8416f828e05ba0b5c14702d505b60a3816c832f05240cb43c187420f021e3c3a1078d18fe3eb863e8fef1f443fb47f58fa21fd23f9c7d10fe50f961d183e484c305341304483874e120a0b4c14702d104a608681288ff7)))) (q (q (ReplayFast.packedGroup 6 0x445481281ad20ea01e4018804f27160f042df842521ee0c24434939f00e10c26812803110ea4854048815702264c3213ac1bf222a40940e5918f035a41d41f3939310ce49b413a41cb80664d048c14033837e44548129075009e42bc01981cb226606a40368427218a0c242eb84858b9645b4378918e861341d4812804f037e44548578033039644cc0d4806d084e4314433926d0612463c242915b22f60fdc81a916d0de3260c8c14485a15e06fc88a9025006641d40e591330352013c03688670612463c24290f710d2485403586d90b4e46642ec926d261112162d8806b0db217648128033009e01b4433926d039247f43114309837e44540e59133204a41d402790af006606a4036886724da21a490a8eeb21ee12148ad80490b7e45ec1fd9035061245b2242d17b039644cc81290af006606fc88a81a920ea013c036886923ee4794829442790ce4e0c8db886902824cec15380a50ae205fc876932c8613465c8c14275a06a45b42009182839742bc0e59182841722cc0ab41cb8396463c0df91150b9640940d682d90066050483a804f00d61a247da93a100e221a443382d523ee48548db897111ba4d5c10582a3267a45b48bd88e1055a109c8ad840104ea165c2cf859b21ee4eac8cc427585b2180c3c0919d072609d4242826304ee0c240e390f6890b40940198157274a43da13ad02500663ec47da91990f1e16ec4d1938b11d6012487b827502ad109e1cc859d26e249c43018489090a109c3c789a30c661bc44af48e1a0ea072c8c79025009e06fc88a81ad274205042e5933d22da45ec03590c500ca12a4905840122b6496c829449d91c212720e5c1bf222a40940e590f7034a00cc83a804f00da07348f6806b0db2219c93681bf222a4c5481a916ca62b460c3dd84050c4d072e03585b303961b6498a5331808a4dea98ad35d24f54c268fe936f233947f6812804f23f94a6e47382f0a3fb100c1f393a882df01142de829502dd465e200938a9f6f16fc02483c68ae723e41c042bd8b3e0f3215dc1e9067506fe03585e520ea40947db8fb3044206fc0d0819b0332007400985730db2463c0da81b3226643dc15e82bb26ce0cec0fd886d8c7a07a22b9c06b044217940d0819b00ce45b40cc90250ae615ec35d854506e22054436918f262a16cc2d890f722b606bc01a91330726091c0f5917b20a610d403c91fd10fd21b603582210bca06840cd8013033240947db8fb3036a06cc89990f705760e4c9b3934f048d15ce03582210bca06840cd806300ce004c0cc90251f6e3ecc2b9918f036a06cc89990f7057a0aec9a84573a2da0e6c86281a1204a013c98a9053006201e415fc06f10d2219c936933f25324c2404d8573253506fe03582210bca41d415f918f2662070c36c8067033245b41519315232e21a4433886d23ee485493688e7037e4c7493d878122da409483a804f2532159c8c184070f761ed43d7915b226643ac8cc803726e21fcc178871717a94c7603586d9204a165c2bd85b30b5e1aec87b91990a8a0dc401a926702ae09c440a81eb22660e4c12341bf80d6179411081c303321b6481281bf0c4643dc2cb857b0b5e00d493381570d7646640f5854506e209c4123939d10294c5681283e707da4d6c31142bfa0ea409415f939f232f40949c9905288b700d403942bf80d608842f2902520ea013c433926d057e43dc0de9196857f01ac98e806b0442409483a804f0bca167c01a8869242a055c13193152266169c8cc8eeb215e0afc8b689191f6e3ecc22d8459274e1aec1b8881523061eac34387e90a0a129437a93a2a74f162c2bd91830e621eac8ce53a38162120a15fc86724da0afc81253558b1615ec3985315a04a219c936806b044217940e091978336019c8b682bf87e64d52035d075057e463c98a90f70b3e4e8c829919700d6409402793a6a72700c40278070a62b465c15f918f275e460c9d682d512e24e8c8299197057e463c2e2806b204a4834300915b0b2e01249c9931522d94ebe361917aa75b4e8c035800120494c5698a938aa75701240e3829102dd4ea694c916ca74f45ec01885c50d860f361e68070a74b16fc024938aa7470afc8c793a1a04a4e7e1fd917a894b129424f8504a73b0e4c899539b842223720c4c5c503114e660239302a72316c41e1537b839616cc147816e8b4f09c42d3536f8b5e1ea430f42bf80d6465c9b79053057e070c88a85d126f54ca62d59270a51317440189328857f0afc8c145a78b52055a15fc2bf0b4e43dc8bd83e7204a414c018936f00d6465c038886923ee21fc9ce915a90ff16ac91545a7a04a414c018806b2722169c2e185dd22da4dbc94490248b4f45ec9cc915b272221fc2d9902520a600c49b7806b086a01c4434823f23ee188493885a7233a1ea48cc5399a72221fc2d9905300d6465c812939927364e76201916d0b9f173c9c9539b847e188a9ccd39120a601ac81285c30bba45b49c9c03125414e461f382bf23054e3620e863ea70f1774311487f8b664094829803102da004c024915b270e44549be887ea71309541685387a32e1744829936f00d64dee9bd8867236e06041089074a6fb4e1c812537ba04a4dd6018806c91cb2394178536fa04a013c83a536b854e35229adc5b122b54d4e2e8805326530844038922da51e060215fd24b233901ae8cb806b057e) (q (ReplayFast.packedGroup 6 0x13e40d081a9286206947958ef30b6650dc04e92e510d6118c2ec86d90c460f9c0375437834208447d586d924f61edc7dc417f82824cfc8db818102fe02642b880dd108d50d60d283fb0b960af2a19c537024550c678881ad1f3950be2cc81ad0c0150b628d83510fc550ae8d68380a8530fe47a1535980ce4d62a13c8cb11f9509636a94238a0613e423145cf87e2173aa10c02100461764a0951b9a3720322a0cc6350bca0cac19885ad28324b4c949875905a1507e2d686228dbb1b74310541d90361fdaa0dc71d0dfd50660a481c52825505e085810d027550561378c0ea82716b419884ff0c6a4b4c2ca87b10f4a1bfa903d2070cfd3ade0358eb6a4c3498404953d1808a4f42a08c50309f21172a07c055079d5036087810b008a0342a05c563072a04eaa04c1af00e5501e0d48072a697043c088934a82b305649385405887a0fe4938400d801a49c29f0c53127c1500e1d18466a8030a440b5466b811a045a32fc65f0cd616529ffc50d27fb21243f15351905a4d429fdc82d06c2149c9eb91f90e3a4fc29fcc2b511bf0e0446f88fa8c771f5c31d8504a7ef03c407b802ca7eb14bc3e681070a1e23c29f9c4d109714f4614a93d0a7e319a432e8594a7df1c843948594a7db14bc9af923d0aa14fae296852f1c4d4fa62c285790e6147c68f88550a7cf04749cc84508813182c1ec8408a7cb4e6408e53e389f613d425b53e1824607e6904855083eb07e418981f4a7bf469c9d9868908cd046e29f811b08cd346629785311a31458e1b483771085405e8a3901707da458a9eec3f707ea408a9edd14d20160fec8ab53d987c211828f6c7cb23d94f5e1b087f6a7ab149c9a853d386824d729e8c5bd02e14f3e1ba93cd8eba150440a53cb90461d7482f53c98eba03b24a7c50b240a253a9e3c66f08994f1635488d8a3db47b43f150f785d243da9e1c53d104a23661ba881684f71c3c1a786510fbe26d44db88d9119609ea9e0c89b10094efe2f48198a77b143448153bb87c21cba9dcc35523f14ede4bd91a1059d4c8699089b4a76b1a4c9d9c537100d4ec62fb879284ff0d1c0a882eb04fd4ebe2dc816ca75b14ec9c050c581724312378c5b50de21a0298dc58526354eae28b87e2a753129426653a791d6231c0f953a38a8a27ea9d0c063032d4e7e2dc816aa73b1d7c40a427b82a207cc18c827aa7071a4c401537f83a226bc4db88cd1196217c10a81f3034e1b229bec97b08c14dee284854ca6cf16f42dc87faa6bf14bc7d8535d83a207da9adc6570a2e1f929a8c36123f14d3e28b894ea68302e4246533d87c6118299dc82f265b1c943fb5321926a123a98ec42301014af60c892bc8cdb214c4a346618cda19842ca53158a66454a986c34b0e2e1f824dec47b0e82123c4de8804a2f7147c1af853d103e0dc48fc8815102e19948bd515986be4562984c2e706fd4c0e3498806a55b104c491525b84aa0a6a929c4f508a547f62db938aa3db24844dc519d90921f828ccc73701b60b4a8c7d1c10fc52396472843e9147237c45151598a3e45628c1c5e5033145ee2f080d8a2db469c403515b913a24e24d4c8631351456641990b8a2a71d0440251338bee1b3a88ac15b05310ade3a1824b02ea201495682b6a1ef1c4c3c750ed87be1652862c701053526163498984a17319c48fc4985930a201a857c65112924b140f948d5849605d446a907591a20852829d1a902454096289870d0fc13fb638689969fb724d42454fd78756454a4a0c08d12813ed63a688049f631d0c40249a3849623aa4a0c3ab1346250422149a3868e144404680c302312506495889891eb25044e348e591ea26e2470c5bd02d522d606d873705a122ce2d9816a90eb21d4459806100be3f5a459c8751fda01747ed487580a2014c02a90b890db16c49bf456d8b4e09c447244858b5e16c48ac442788f622d2184c86d067509d62cf803510d2219c90a91b712b2055c46e834703a2072e2e5805311ba4d5c125821711a223520dfc53d102901ae2449252806740940df9115006601ac0d28275008a43da035c4270612409483a804f0396456c01b807105aa25c443391b7037e44540359357054612148c7859d0c061e042b68391061515b62138309204a41d402781cb22b600dc0388869242a00cc131828f264112160df9115204a41d402783090396456c01b807110ce46dc03593570546109c434921500664cc49ae81cd21ee0c342d5826302ad01ae2138309204a41d402781cb22b600dc0388869242a00cc0df91150ace172c8c7933121ee055c131806b26ba0734186406b8ace40940e5915b006e0c2483a804f00e221a490a8427006606fc88a85cb231e4cc487b926703d6170c43391b700d60a8c0bf82090db20734123931d05fa1882213c309204a41d402781cb22b600dc0388867236e06fc88a842705460b4c9ab90b50909109e184902520ea013c0e5915b006e01c4433933f0ada109c08f905300f2026a2b6d1330612409483a804f0396456c01b807110ce46dc43491f7037e4454862856d24e24d7c82946f18b161cc2213c033015a0c248129075009e072c8ad803700e2219c93681bf222a03f40808065092245b42eb83ce8613072c9be915a8397072c8294275806606fc88a9025034a06a40d690f722664dec8c741cb8396463c019804704ea4c0c8cc859b037e) (ReplayFast.packedGroup 6 0x3d761ad8f5c9e570d44795475b8a8a1d6a9a8c51d10f94ca602193289d23070c748530d8a4e4d42932c5bd280121b6289930c80d717744364041808201aa8cbc34f26b52596023919680bf017c4b251c3868a470a8c4c84924c944ae8c487830f0e44aa924c54724913a962dd8ea4a647012499153778a4e4f5a8d0c067234142060249080a6db1f4408583610ff619d4331850508fa16521d9c36b13f60ecc40a5361a356469c29b880502421cdc06d84b6a697142c23685528cd7146433553458a320e04462866aa66326ec989c863244943161a8851b112a46bc08a90c5132d3ed62998fb4a5b714f41b88814a53b0d041be526b877e14949f2524d8a6e46ac8d3812105562012924c373025148e62978550a46b48e4227522b8a8a0ddc40c937d0549487e9e49205908a480a8dcc52d21cd40d641189729f7303e49264fb38a3a15927d5d249024113868d388071006138415788ea9f3b0b841c24f9388c613b42b24f9180f200e48dc4f8d8aa23e2691e88049ef315241bb88149ec7111c2a94f5d8e4a1fd27a4c6a712e53d0e1a290249e57146c08b475b8d661d6c4084f27822e22744dd87e29e37011c8fe4f0d8cf61fe277ec6ad0b29219643281229da70dd435488129d771d6c9b042a586ee48d2109c1d106fa0c6c15282128893112422585049d6f00d42cf89be91bb014c46e4ea5808e0f1a471c59911c53a862e387830c0539d613b81569ce301840c445f3838e0a6a0c0c5f303010e2e1c581809ccf0a9c0c14e639eba3d0c1f48f729cbf16ac0218e5e935b01844d6402380464a7272fd27123d6499a36ec1c50c490f0e9899254866b13e4195833109fe1bfc3f38814822348143f140d78b5a1edc36e409d813a044406b42bf8fce05ae1c9883c822313e40b585dd02221a24281845c82d7397c731816b10ee1b7c2d681a10c421edc1e1416b865604443448e630dbe16b40d083350ace080c022897502d6399c15f8e710c420c0411382469ce31b7c2d68e709ccf16b410189750dbe399c738c58324d61a02733c5ad040605ac4ba86df0c421c9493586828223398c36f85ad0342140c19184f909e2044431a85d925a6507c73388770f621edc3fb867d08be100c9074e678bb218d436f85ad06460cc40a385670406011400d816b0cfe504c9f7829a822304447c84e638342140c27c84630bbe46f4110802300c650640cc4e5f822239c24bac0490acd0afe0d08323066221dc14d82031165035e04e80d70b7206841018975280204442b38049008a00bc7388ea1009e3e247a18f9328524db475b40d78342140c27c8eef01ae0afa4bac9751cbe3a947864e5f9cce3aec73a49758342159c73181a100263caa088c1a10a060c8c2788331022225d42dc856704060114024816b089e0a6c7698e5f1cc53b4e36f8e790f5e4d12731ced31cea398c0d58e669cbf140c4ba81a10ace004c27c82be92eb04440d0850309f221dc72f8e671d7625d473a4e5f8342044443b850309f2397c4ba8f0c9cbf068408888770a0613e475289759d22101422f48779e4e397c73181a31ccd04460d0811110ee16b43129421282121de0d081110026159c06bc50309f2035c77743c39dfa069478d41118342043c19184f1022221dc4ba8203243e500493594250d060f0c3fb497590ee068419184f11e921b7c3dd86270c42101c2c28583269649ac33e804b078625d43fb4f499dde0684795d1bd28453bce281846290ef06842bc857b0b6e16b42dc926b1dde066c11a83c3045621da777ceef1de639d2788c77105ad215642a93769da73b4c7884f279e4e06bc0d48ede9e4f3c040d28ee29e1b3c9c0d98ee29d4b06d47524eef9e563c340d28eee9e5706b40d98ede9e233c9c0d68f009de7398c0d38e5e9da706d40d48f0c9d7706c40da8e5e9d4b39d40d78eee9d231b7c2ef941e9cf31b7c2d686809a971b7c2d6938690ef0c8c27886830d0216d43fb456784064eba04ec09d1ef11216048887710d50f0e085810d28150afe8de8462813b3a4404e8ea482ff0694038409d813a39e206bc06708bd027628184f908c605fc795809d006201e4087810b07860afc0d081bd03864e4c7798f9d10d2167c8fb921502ae21fc77582631e923aec02380d6857f088402791bd26b2018c7b18ed307360afa0bfc09d0a0613e423181c10a0613e4110935908bd0276018804f00f2140c27884531e22050404e8ed302fe06a4a1881a51e563bcc99885b31d7650dc052884f07323edc7a4417f87864e4c947817e8787140c278845307ce0fec1fb8f9d133a3d220bfc079009e3c4445c8fab013a3b4c0a080310a0613c4229832b06624e4c434886705aa47dc90a926d02fe25c481a8f630bc63e349ab92db0ae217547ce884d00661b6405285671d763cac16683c31de607244368d4b086a3d221e1c50309e2114c43f85a71e92121402383c29f1b0824018850309e2114c15182a702f60acc79580330ace3e748f28f491f6e3bcca1a859f0d7a180c7dc87812555159e2f186d9039a1e9443686211e92165c915409d9e2200c4027809d1f1a4e4c434886723ee49b481a8f630ace46dc9ab82a32871159e2b385cb0baa3e747d9897b080648ac7a44f8d87e20fec7b18f9d13063e32a1cc86724da043c08690351ec6019407e48b98422174445c409d9e2200c402780790a06))) (q (ReplayFast.packedGroup 6 0x2e408e5585a366201aac1c1e32639560642f86c8aaff4b143ef557d8a822062829d3b30a6e414aabdc2972aae05b2abcc5b90cfd55de3a68800aaeb0954393871f280d1b9e3eb86e6aae71ac435b8594aae316b431085830cfd55be07a80ef00590ac629b937d05620482a21c7d5288550761ad8725283955b61bb8549103255ae15284b108c155a6293810b27aa549431a8972aacf1c9440d9376aacb148c3fc86632a4951ce292835928e518a637986290e55558e47a849888ff11fc28255619136557e1a08382a82705cca09555d8e6e1e2aaadc147029a0a62876c46308c2108487654e386de538a596cb29165a00b2aacd1af204922d629b91ab234e22d29cec3712739555e14b85bd0535555639b84bcaaa70954aa8c36f059d553e2108462aa9b0194081554b8b7a1caa226c41b08c61a84226542184aa508218dc8a50635552614c85b928a9551e271843eaa8b148c33787faaa87469c9be466da8da07da270c8cd09c105e60bd81790cd955060e881f0aa7f150c094553d8ebe0b4230cc6190f8d54ee8e08996a9c30954a70553988664ca2a9bc5f50d9d54d69ac8460aa67151c9c055318bce1ddaa97c3df08b954b63b89388aa1b2084a8e93a2a487490c0394ff3a8da07c27f5c89d2a193f761b5952c8cbf3fac7ee81b11fe5113623186a50b2a197c2dd844caa5b20aca3c550b8bb2542aa95c7452a5311ec7d5c5351f555476356951caa4f1ba442a54ff829e53faa92c7d11ef225cc2a485e12945517ea2f8c3caa470a4c08e55218bca1aeaa8fc545102e20543569424aa3b1acc9f7551b84060a62a8cc3512389545e1ea8460aa2b11f43ab871f28ad544e3309453a8a61652145c28b285d544635c8226a35314dc8d493b2a01b0fac806550f84aa0b32a65c35129953c9e1a8851b1e4d54364dd87e48593151416446d78dae1182164c45f0e5e0b22a85c5db103154261e995078a7e1172a67d4cf1fed512629f9448aa0b034414b55038d121182a80c175220d204e310927b0bb6204aa7fc0b9052d53f62ed8776a9f717d436654f989061412a7bc68927453bf62a2875b1dfa205aa7ac5351f6a03948d454f3a20e3fdc0d790d0a9e309543af82cea9df1ea40e754ed8bc24c6c3bb54eb8e6e2002a74d183277e204aa73c75f1ef1508ea1189ba87530ea424654e58a664c0aa71c76529c303e416854df8d4e51daa6ec53f06e21dc4a6154db86e251e2a6cd18329a1535e28b84390fc55356031811aa9a7149443e44b5a38e12d2a68c91908c1533e7f481a7204553361bb882328f1532e8e28997289702e4a2554c986320ad2457cc2b05c22f3a38dc8af0e35269e2a48377134d531e1a287e0a98b1dc440c54c38d4e2062a2fd45f18f9530639294bf905a4ddaa5ec343068232caa5dc671105a3d72a5cc68927014e0e3a19382a96f4c8c14e54b58bc21dfaa00c35728020a5aa59c81b240552c630c840ea95f1c9c0af829ca95b0f54205533d8d6e4cf401654ab8d121b22a24d449096952a621086ad0c7d529e1e9840aa94b1fa48e893eea947474406c54798d4e51e2a50c5452701527e33787f8a93b1a24a4dc737285d52661e98460a35346a409048b5a6fa22d409054978a8e52563559380a92723e41c15491829a5142a47c6a912e52bb61708aeca91b13a4929548b8fae078419d548986ae058c3938298a90f1a2423144e189c20852a42c327063a0a6aa41c9af1376520692691b0a8ff1d7ca2e547d8ca207440f9547b82c61c9c14e54798a8a205aa3bc82325a151c628d835128e20452a3ac6130e4e1f0a860d10d21820a9c8925473819a0472a38d1e1132d51be9e9946d91962262a35c72b053151a6031819aa8cf1cac14d529381960334016402b86e2095430c882324824b443af944f12fa1a7c3518f79059e0b440119293005603faa32c72b0539518e63e82e3185551864628382a8bf0bb45e744b9898612e24d3c9a700c604a2a2ec5451029516e63880e51765516619783210531515e12c86fe90ab2154020545585320a6c022816c95772ae455d8594a483096438f9240898f1d742635453884218faa28c2570059513e39387bea89b149408e544b8e020a7aa12c76f2849512627d845ca88f107420f81e8a88b179c3bd40a1a3b2028419d544384b20ceaa20c517165150fe2be85790ef550f6a00829e915b25e4456543b867647640f08594a8070e94a01543980c6269aa1bc025020550d637c8594a8630a0419d542f8a920ddc40c54298a2619443f146b58d6a1652a12c7690b29508e4318382a8430dbc19d541f81ca14d409053ab8c9e4eaaa0cd3230821504e3448214a8230edc2e0540b87ae1182a03c5950ec6064c1675401865e081a142c285040d1d8e3ac87630b294ffe35086a50b294f9e29f846289730f4c25c53e58a4a4f9a857c351215d48fe3e6923e9ce30fbc73848b980b222e215fc6e1057d4f5e2e5942ea7370d149ff45d380a6501a02dc05b0ba506261f78188a43b0fd490e528980b24a22974c3eb25d149ae2dd926aa46b106c91a51cd8a5a4732471c5c511c53a862cd8ea09ceb16a473a427b85d609ea88ac35722290a0e1f8828290ff014c9cd47cf807621fa319c7cf0c65094e0a2825283b7050c0ed4419873a1062477c39d11dd23b61ce88eca70f0d34335537d8a6e20129adc53b1f65) (q (ReplayFast.packedGroup 6 0x310c9a78c36998313ac37f494bab66484ca0f48d588d654da3f2d3870efb2314aaf438da3664c52186c3772ac9099629b826485bb1d6c2a282dd0cc6491a132c7cd067e074498189c113922324b0d88630d6a09941bf42dd8e22578c18e881484f70234329946c82d3305c09a823d071a090416e92030a8a27ec3568131129631ec1b588152b560c345e781690ece09ec19e835517661df43f295bf1bb109ee1b58bcf061a56aca748bb311aa1df413d48d5ac5a58dc06995d1212d1df69d38c7e82d356ac1b594e90fa60404a2d88d506aa05a21c6c24105ba480c2a289fb0d5a04c41b5894b29d220543e993cd071a0404a2d87372b5633040b4c3911d8e42dc7ec877d034a05a48594cc199e6353c4518d78929704d411e8c7b04820b742a2939d179e252c1aa88d48fcb36fc6eb8ce71be23944a3e86510a36232c4db87e50e2e39124a5c24105ba151463d939d179e25f44a588d52c5a58dc06995d1099633042fb90a6998337c41c8907e84f736246ec827b1bad235663e8c7f04f62fa2184c10d061204a2467d5811389231e2da868085bb04d460b88c70262090411e8233119e31ea15bc2dd056d233e64088d51932330465988cf197123566748c010f9a58cc3498be90692074446a8c2a99d333cc69d8d41119e353a463c8c7182d3356991939f08a1231e463813118f60b641b29633047a08cc6408b9517662fa46008c670a6e0d2434981d12b9256ca463cc81046608f4098824118f642bc64c8cb91966328c29b81d102a20d1c9698ce906aa33540f992f7118d4b4e6518cb302a209ecb1782fd19cd42be63d8233047a090485783552c5a2f3c5f48c0102a21a4c86c82fd18fa17dc87d92d321e942be63d8233047a09045e78be9180231fc0a881d1215d58be328962ea74f2e546158be903a20d24084824b0f96146c32888eb274e224c4d787e504ee47128f4c71323d1591e98191dd2755591638087f6ac8730ac60088cf8d2614dc084824b0f9a586c0e889c11142233ab10d1dd0fc5233e46788012c420852ae4c7cd11262254ae488ea8efb005400b81e90ef937c66f881511b7d56aead58bcea947042ca51494b92962f3aa2dd45b1855528e29394a2a3c716b48f1472d8b7a1cb2b1ac595003605c2184c2c70675096e012825b061152be18194aeaad30ddc08587d306c24764ab4520187e64802163c2c72c69204e2d98812ac83150440b5435a3a250d42825097a10e425c0d3907eac7f0534014802101fe0b5ab1ec6772c771c8c3fa5639863a1fda470c8e1273e1fcaab2c10d0fa64764ab2563786d60d5440985af0b5a1fd2b1ac0b30df60982451c24b114558ce0838109193157161d5914c84cf46cc7da4119820e57141338118ac630d74a2652d3a5a649ec2d787f4aba357445ca562fa26a4e7c86c562d91c24e7c3fa562b8eca03fab14c24b23d1589e19f827cac4b02c491151c38ca2470ab11c8f72abd58861598120ac3f21b472155bb91f246bcadd561d868a1f8a93fc5e724fd57264e088cf10021cdcae4561b83a20d1c42847e586961f92b0cd1af0fbe09ae464885104d607cab0bc651069e46bcb09961589b61f8ab09c1d1069e1f2c464885104ca51f2786c35f1e1958461af871d0fed583e1af833aac1b56bc45048df85b6237a8f4c34923d256cab05c3710a8a581c35688188be31a442f886ccaa4b0ddc3e9810d23b254948fc56098ebe2062a92c6652a49581e2a28595284a1acc40c560584ba0b3a480c4e91201580e24086fea7f3092c9fc55f3abe6201a9fcc2db27f158063ea825f067557fe19f95eaabfb0d0c1c155778a6655daafdc3d3081d57e644a95b2abef56cc8f0886cabeb0e0c46295b2abe70d444e089c92be356bc8d855c986320924ae451e9818647a2af7c25b05a157b64d78893069247141368996ab83570447b55eb85d20e02af4c66f0fe5579e47b91a72629577e8d395df276557960f688eaabc73aecaedc5232bb5578620d822108c5392629a8e48abbf1a2411355dd8c821b22aedc675298b1c8c3f9530786e25312388c5230ff21fdc3318675260d1c1638287110aed57662ee8594abaf148c337887cabab11ec24655d3903a3d22a73c81b29cd4bde8d3930284cf09bc13392f703e157161a395c4aba3030c633546da6ba51b43354cd58c82194c3fc8cd4ab9f4e0c61555cd904e2052a3fc37128fd51761b8875f104e5172ae5c82329cd56be1a895aeab8b224c44c88eb11965712ae4c2cf2b8f05cc10a55c5863209940f855c3817602fc42b52078b6a481a10dc21b121d57068d59432ab7f1c3c2fb91392b5244c2aded5b318cd56ee4368c66ab731b043f155b78c821142adac0f5276d252e60b82eb18f9237e46f894aab670d2428a80c3022954ee1c087012a7556c644a8114ab5f22548d791c504e6265a451c0e50a6a0ae44518120ab5b054486c55ab98560b7460b55a98b5e1cb2ad3d53b06f947a68f4827c9fd7146c1a88feb1e55550eaa188f6ab4b151c98e91d100591ad61a081f28be717cc14f46af8d5e1ad2ad1c59f02ad56861a081f6ab3f0d6caa487faab3b4964abd559b86b6006c9f795998536011414c5597a49a224aacac5370241518ea318c3cab2706ac7fb55918a92563e20d86b908c556360f19232915f22bc61e558b8b6616bc14e558987a612d629f84b4ab0f) (ReplayFast.packedGroup 6 0x14bc44a91a31949343e6af8d5d1a66354c6aa852f1a1d331666c8da3198a32dc1c084d711f223fc2978895125a32c48d1855508d2336a662ccd91a16254c2a885550a5e33126d1ccd91b4632dc17084d70a5e30ca6d1ccd91a16254c2a88ccd8a5e3112654ccd927d615444a88953234e22546548ccd0cd63ed47124d3f99b2152c09d883f0f0211849ac87010f561c9c3ca871f273e3fc40b6865f1a7e0cf46d191011abd368e297855112a646bc3f084d71ab934fe23093590ba2152c09d854708c6108c21081e9021a3364a2982631fae0c9c09293e31b4634fc7c68fcb20c53fc69cf854708c24d641d18263002e006487692892a9a4b8c193831d0ba234fc831906f1f970f447e54d3f99b217446d1906b0a5e15444a9895d10c63fc469f8ca1195235727f8d007203a0fd47f851d7869e1f828e2c50b0a122c72715c34d022d33ee297853119f5386e65489c112a620142a98cc59c3611a47074ca9a35e4314662934f195133366668e2b1b4247126fad1d7082119ae3358df49b430d346d04fd7874642bca2183e30045140e29f835b08c224049f383df0a0610848ec94a49aaf1de46ab8d5f1a8e35546a992f71fad09661d183d52832104412c957aab0315a408b557b9d4a0a5a693c52f0a6214b4693556589ee117aa89d1e1269d46fe1d193e707c246faa29c4f70a02118a8ebcfb728a5431e03283e4a03f431c2a94ffb8bd616527f8cffb203a3fc48eb901e84b3053412c5453878e3a942be87c3053209543bf543ba7ce0f9212cc32f04b2514a6b5c50b0a1235aa887cd3f203a06ac7f84d3f836a06a488745c18e4e17021e0cd3f078117060b185c0a2cf16540f09512a213459c884528984aa0dbcada950ea2e70d0c9275109a00e50ec80e50f18db6118a835d16f202a06d48b9916f228a411c835901522120fe49444ca799a6135c1a18341194d3e261ad87fa80371044a8b801b078d38b67c485529afb45b44a84cd18aa247cc24d4cbf8a5e201265ac52f0a5a35f2658ce0f1b5233443f28e2c995f0c9c18e82989957460c0cd836f01ea4b8a653c779197e32c465a8caf195643c46534ca18706557c1a18ca0aaaf14bc1a0924ea94b0d6ca5287faaa6f14bc927552f8a1653e62848c56a8db111c1c2546b8a4e1feaa33c4f70a0211726d0c3511b4150860869420a8a34e9422854459a7e1142a1fc53f2a5d50de1a18116a2cf50dc8a783ed22cd50ee1f5900ea86f0fcc1fc913ea863142c2848e10a80716e43424dd786b24a4ca488dd6a74f14bc26b539f922a0efc77485bb05394d162d785b30531387e28685091c3d4bde3a1874d1c454b4e431955ea5830d0c1a08cb4a25b14342848c6c9b4744049f58e2b1b4615441a791ef0fc144067288c8ca17b0e1447f892d0aa214b471c8dbb0fca338a722d0bd225a0acc8804cd38a1e142c2848cd29a7f01247224b218a1614245904d39869a4d1265fccd719b64fb465f401b8032006c698c35b27de1fea676cd311a7e34e4a7a8cec9f1b14bc7c6521d81a255ea909c25706660964a7c520986b2524414d8299028e4a4a8e0c0db03f146ce0a38149039d45d632f89daa24f09541b882cc99b31434287850b19b1432e1ab829a9bef0d5ca1d4d919266122a405c6a70a8a4e044054cdf8a1a143c2848cde997b0c7440c466b9b2232f46fb834f0cd517468938ffb220206b42e8480b90161a9c91590caa25337dca0f8e2490171a9c2a5880b103a14a441588230dc608d411f91290a8a118c210842303d211841eb930507a6140ca01841102760a948ba943f0206005c1e35175854a1f4c0779175078e1604ad2517580320eeca125129a85e04ea891c895270d44762db83bea1e31d147eb50d5864e0c7414f50cd86e21da4b0250cb8a96202c415813a9b4b10f46d24cb786860d041a28cb6a18f482409041f98a6207e409050b7851250c2859c7d304aa4b027f2c52d0aa13f7e5e18bd305c62f1232fcfe51ffa3f7c0d381b30cbd3ff67f281b50356197a7efcfdf035a431a7f2cfe51ffa068c0d7865e9ffb440c0d28ffc9fcb435486681a91fc93f8e8598fe3034e06cc7f84fe39fc606b486550b3a1e240740d2910ea14f16ec3954e4586ae011ca1e4db3865e0c8414f4d8987ca16142414a8194ce39445404d1586820d145614d0f88d2253a67bc50d298d33be286850b1c31202e6c4812b06b2042c40e882b10461a9c2a286bd0a964e04a0186e308c6118420984ed0842108c11a823f048624640f49305061e3914853929327b20f5c8598ee910160c3c6ec8cef19ee14c4686c55112a6342e8d78ce699ef343c68a8d0d08d245d2677ccef021214c49658551062e0d041a28951124636e423d8db299df342c67b8cef05c61742859c81928865112857d1d928a20cea853c3590239425e8e083849c8b051c0a68e44a07f19cca694fd982ea43fa728c3452846531a685cd0b22023fec0d691269c8b164c2c0946a9c6f3d0c1a2884890cb14c44324d0b85da0b8468545d1a20244a481f9123224e44742e8921c9be34894aaf8d069bb3143428585091c6d3626353854506e2042c1ac87d304aa0cec6c48463084208fc11a81e89b13108c6c44dd7823a00b427580b69b131a9c2a284629af30a6c3798d3c9a9f24b42aa4d3daaae519a69dc52d0931007600e943699d30d1469e4ce797be))))) (q (q (q (ReplayFast.packedGroup 6 0x16b42d986130f3a056458b8e0d1aa64f547ae8ca72bb6330c6ef8d991c1605440468653206d2c5e0ac8e1b0c2a16b430987a30f3a2c5c6b38ca72bb634d46258d60962f1e743d187a50c2616b470d81591c262c5c6f48ca72bb6362c6f18c4b8ca6461258bcf5d18a5056670d82f50c2a16c42d685b30c26165c3d287970f3a312c61a8b171bca350c0ac82e11bb5379658b879d0f4a184c2d985ad0b62185417a8e1b186a37946a482db223e44d486c864f0ca2397a6f2cb171c361e743d286130b6616b42d8861505ea30d4173911f226a43643279329120a49b46f28b19220d37969c793bf20ce448411083cb226d2c660d29000962f386c3ce87a30f2e1e9430985b30b5a16c430a82f5189630d439b87650ebe379458b8e131ad12c5e39b879d0f2e1e942cb86130b6616b42d886151c360bd46258c350eca1d7c6f283451bd6358c58b8b1905ce4c2488f9139226a436447b87090c9e190c8d3932910062414347895e9bd7184c17a8c350e6e3ada6f2cdeb1d6e3792625cc3504c6165c39b81591fae308c3b2875f04aa312c62a9489053214cc5f08359100a19445c689c1235e50b27ebc2e1178d056688f913521b2193c328804302b13f2ea3091a29d6f14cc9e092249c370ed470d4e75a2d225ec9c790c3054e444271cc2e117a138b63d2879d0f4644ba710c8952a31386e30a861117a1384e173912e9beb068c7f74da7826a2e5a6d1cc5d17d602345cb4da19b423f9c7ff81a31fe936866d081af0352433a6d0d0d7034a44126cbc52f1c5935f68d08765271d0bd617a83b58b661e943d1879d225e43cc0d7902085eb1e743d187970f4a16cc30885ad0b6218546be8d970b2e1e04212915523160ed48aa8717225e43cc1bd804305ea055a1dad0f3231644bc02185a723d60ed26cbcbd11792193c1bd8781233644d487c915d04e2010c17a85a69afb18543cb85ad0f3a2f541aa87f49ad70cfc32891889abf20bc9bb4d5dab820e126acc34524723e344a9895d235e218c6abd4c70f0a0e026aac9a5298d351e1a28651231e557a69fc7251f1134ce365885f12ad343e969898c9a1b19bc40e87f285bb206c16e483586aa20d4a4f4d0b9a9e23fa67dc663271933c61718ceda8da1552674c82112f9339e3e681d1255e4c0a666c86d0e2e4c821ddc34902290966a1d84608037152c00d880b04b2090c1c986e10dc608d436d8ce3107e0bec3dc8ce3199a534416c8359021604ac480846128a60de408e91d9051e033406591bf1a4e3f8c2a8946d0775338e1ac85272a463e22666c50710fa376265ac2fb29e100ae17d802a996306cc75b42bf8f5a0afa654c3431b41329e1af963c91a700fc73a425f84be580a0e5c1ad0395084e469821284eb06b413a4ca58a4e4db2540c34523d926f629989bc8c1f183c8e441118a1a0442025c065276d006e11f8a8104b2202c36d86e10dc6090c11a8ca50a960bec41f846112024c149ac8f8905220a4c4808f890e52012c09d887d0a8e553c00d404b9fc611841d18901027621f42a3836f077e331423192e30096108cab74ca58db6090c11a825915020c3c3dc87a1105a1b8c370880b120221f42a5813b0a8e118c211842103d23364a2994d105b2329c7f18ca92bf6329465a8550995333646878cb7070a135c47f852f125a32c46ba84690aa9329e2a5813b021a336416c90b7024a4f8c65285510a5e42f49f54ca592a625748d78863070a339a650c3432b012a061ca82588cd7043cb004259847e1b6c12c45d18a5e35f42a845038952431a1ddcd591abe351ca7a8cf084b308d412186e30dc2091440586bd08c2240443e9359077620b41ad8f8904b204ac08e82950cbe35ac67d8bc509ae0d045de4259920221f4230854b260a0d6c7c4872904b24e7c390935928a6027c09d854708c6108421181e9284217441ef85030eee049425b45d18ba2443c6ab8bd70a5e329a1ddc46126b2240443e854b107e0eec1ac812b023a376406680cb0cd60f4ca8b83d701fe37d4693854b107e1e7c2a882d312a625748d7886319ce135caaf834519da3e746cb466b92020d6408e80cb019a3764085854b107e11849ac83a3013e4e7c3358ca1194a0ca498e8ca90a7e4f643b284b7237e482406d870103f22a02654cdd91a4e17442a8895d10c6443c68784d72abe33a2652d22712f6543a650d39f1bb211849ac945306f247648df8d270ba21544835895d10c6328426b955f068a369c2348dac9943349c686466b88c21eac264955b237d0eee2a5883f08c24d641d183c9120221f4a29813b0a8e118c210842303d232841e983d719521044991865f198a19ac1b792e3244e55bc1dd87628cd711841d1854708c6108c1eb83d3084207a41e494530cd6329418e872704b1331651e8a9915161f945494ca98a9620fc3d5879f2aa6329666c866b064e0c7414d80b9195232dc652466b821a336497180db0206005c857833d0cd6329626b83830a5e14b447c8e3919c6448c6dd466b99b24fac2a8895112a6469c49d88950cd632947da849b08f63882652cd9b1c264e1c6634ca18a9604ec41f84611a7e32843e1873712f64b8c193831d053602e46528cb7070623dc47c91a7112a468c65f8b9c994b342c4e08ccd19b2386c4028c8c994333642a584c909523ee49718327063a0a6c05c8cc51a1e32dc65084d711f2) (ReplayFast.packedGroup 6 0x37ee2cd8e711e4537a684083250fa20ccc9e88f250f3235e26efc3f907e63c7c79085e71bd50f3e0008e691e06014c76481c91e52068497e88bd236e0b544b483cf1bbe0f9c1fc93a51e3d377e7508f3327a24d1c75a43cf839200047948f0303423b2497e91b712d2172c7348203079e3cb41fd92569b971f543e8859d07f2180c75087810e5a3cca1e7c1c900023ca478181a11d924bf445b91f71cd2080c7968e8700e63c7c4b185991e063b2497e91b712d21cdc2e58e750c020f3c178c6bf1e5d01ce01885992809017621e9270800301cc02e8001034207247878077117a0b540e48f0f00bf014c0d093751d1d00060398333065a0b34000805f111a0bc47628f1305561afc61642f180be1e1c2e3805d0342014c03b88bd236e0b544b48fe7111a06849ba8e9280bf1e1c02e81a10d7a08ec02f860507f60fe47848f411b96420202fc78712d225bc4b891b711ce0b5403b8ec500a20aac178887504c64204782400180e60174199832d059a0684000823b00be26fe78a86db1e39017e02f87870b8e014c03b90df236e0f9c1fc83f312d217fc2cb89bf1b97098c1e849bf8fae1f540a38fef210258d42f18f4c8003017c44689bf0b32000478949bf8f0e171c2ff8969236e26fc1fd80771b963c524dfc9bf00a60ec24dfcec5055630b202fc7870b8e1af444680011e263b1478a85990d8a01446e5860312d225c493682d500be21d44df4dcb87f20fcc4dfc3cf1e0d22363eb87d1111900060298075117a0b54000805300ea22f416a887507ce0fec1f98fef079e4e947a643cf8bc637ac7a0405d8392068473b8e651cba1e1c1e7805d117e39f42f18e6d1bf6259a02ec1a125fa46dc4b4805d0f0e172c86f85ff07ce167417948bf8fae1f4435e86bf1cf622361019578879f06846f58e6b117e0fd4737407383920ccc19682cd03421f543e98073079e3a042f3877f094e39ca1e7c7d50fa60f3c78c85e70efe129c78543cf80a60f3c2f38fa51db2223445e82d510ea3d44000896387ce4e9243ac3f925fd0f3e02983a30fae1f543e981471bd616542cb85bd079e21d44df877f094e258a4dfced91f861e24733496380a61f5427b87d309fa12dc3bb87811cce3b3a43ac7d50fa621d21e7c7d50fa60f3c43acfa50efe129c7c543cf8faa1f4c1fc8f511e8a08c6253877e80e70724199832d059a06841188deb00e637941e7855d87e60fe479e43cf9bf639b2039c8750faa1f4c1e780731cee39947408e6b054e1ddc2ce8781030501ce1e780730ab90f3e3ea87d31da23b647668ecb1bd21dfc3bb84910f020f3c9888dde80e70a9c0398963111a3d82039c7d50fa622ec45e82a105aa4c040398491006e1dfc7a8455d8faa1f4c7878f071e323c143bb859d006e1e044df423190ea0724199832d059a06843e985c304623c3c7328f071e320fcc2ae886705aa49b44b883cf24aa12447858f170f321de22aec3f3000108c60e481a1046217847d28e811db23dac1f9855d111908c62e1887503920ccc19682cd03421f4c2f68231054e39747688ecd07e6384c3bc90e51b95384e76683f30af2170c3ea87d109221d841e7891712e249543958ed68463170c0e481a126ae22ec45e82a105aa245c11884911c263d847668e6d26020f9c1fc8fefa74a3cf2709c3cf07ce37ec1f993a51bc937ee1f38e7707d60bce9d28e6a846306842e19357236e25a445d88e70af207243eb87d10fa61de43c08e1305e6082411482310cfe37ec7f78e771cfa39ec7f3c5990d7e17fa6fdc5c3034237ec73b93191cf537ee2bc85c321b637ec1784e139c263d7a179c7d30ef21e040d085c326ae46dc4b488bd05aa22ec47382a10af207246e582f30d7a08ec7f38fef1cee0fbc7374fef83420fcc1788de504c642027f3c1a10c0a39dc17880731bf7098c01781709b97397476883f324aa3b743ca8ed685e70bcc1f3924485e71f4c3bc87810fa2372c6fd8e7d1f420fcc98082f31bfe3adc7004dfb8fa61de46fd8fe71c0137ee3e987790d263f9c6fd4dcb8fa61de46e58fe79fce1e7c7c583f31ce53f9e7d483f31d053f5e7ac83ed1d0539d67818ec91e42259c79b4e2d9ce63d7c1f68f44917301e445c4e1b9e761e1c7e34e138f3e3dc2706c5e709621dfa6f5c7d70faa051c1d085bf0b2937a62e485cb1e0d37967b08f4707da39da6f1c59d0b363d3a088c46d0c9e04426efc59d07d64b0a6ccc5cb0c05215613988549b171b0431681ef0cb506062e581809ab314346ac4d7d8d2648fa661c531249d056631381590bb6188a625c35b0a3e4cea4c9c8ff0f4b24b4873479785c60e023b2c36b2b9901263ce87a3189601243d1879d0eca070c88847658f461e746a9879d0f461e5c8c587650092072487947659c5a1e743d183e712f6430c153804903420bd43c0938b005e15b2024c3e70f461e740248d7d1aa501263ce87a31c5a264c66187a50092004c2ed8d3507ce354c1e483e50eca39d45e14d53a04245a41f891769a6b53cc0d481a31fd1330e3d1879d18952c5e58b916893271e743d18993189740848aa83f722ed2c5e8aa83e922ed2bb654e8aed1609264e1f382f5271505fe01a817e876b175c4c942f58b621e8c3ce91550f3a1e8c810879d0f461e943098159225e0ed430a85b30f2e00dc1f6878121e6462c2b682a31ce9056670d82f50c2a)) (q (ReplayFast.packedGroup 6 0x1dfa177c7d50fa617a43ba4001838e000211bc7d50fa61e9c0cf41c98faa1f4ca98405f8faa1f4402f419f8bce129c3ba415da3ce366202fc2910e5901061ca92b08003072402082f1033e3c3c000815d1f4a068403b88bd05aa017a0aecf8b0f3e3ea2000c1c905e201040cf800103421f5c3ea87d3028e0bbc6f58f47073208dc1d185950b2e16e42de815d1f3e3e8c2b784b10ee915be7878141065a1f4419982cf1f4a175415480770f0a1ba44488e091b2a19242bb4237839201041778deb1e1e06847b08de5046e0f463ea87d30eea1ddc24882a307610bbe17880410392068411b85e70bc23d847d08e8f0b9e3dda11bc04103923c3c178819f03420cb419982cf1f4a0aa403b88bb11ce090c0d087d50fa21f4c4468f9f046e1e147d48fa3107a0bbc39642378fa21f4c7028e090ca236547d4823710790f0e3a08fc6876347d41da42f18082072473b418989561dd2030c7d70faa0e8caec4041833e000417880411cca39ac03080591cb501860308e6d0b9606843ea87d3031225a48db807526ae3a041518e0c8313018473680650b3a172c0d08e73095206247408787076217fc1f388bf241639f20c4c7d50fa6179c4bd877507ce1e0430140618b3a172c0d0806107d60ec47408189241a495473988bf1cfe3a0c25592871cf906261f5806121c9010617881a10312010402a92e907e6172403983c30c0901ce1f9805521c901060c482f1033e00040d0814700823c14029807300ee46dc4b483d107f63d021e8c5cb21be0f0e98c86bd111a3d2a039cf3d0faa1f4c7a883c30962179c4bd85970efe0f9c1518182808306240d0859d07f201048fb896b0c0a366435e888d1e261b147844041834200040cf81890b7e212c1fc859d00820b544b886031b3215bc78b886f10aa3ac2020c1a1031216fc1fc807307a23c5c0208eb080e7167401b83f924e210940d08001033e06242df884b0fae1f440a38045015a21bc0298183054603540af815b0d0a21fc7b280731d1521fe3eb8501067213dc27783a32a9a49fc2548f9690df02b402287d70a020ce427b84ef028e3c1c78c83a324fe057c06a484b87f2167419683330e6e171c167860312d625a48fb91b700ee3c1c78b806500823c2c75884a9244116fe1fc859d034216fc2e3886f0c0516fe2de83f90b3a1f5c28087d5067213dc277814710960e8c2ca927f0b86180c4b882d50b7d212e3ea87d11ed626b47af418985e2067c00081a10faa1f443c087870f12552c0c445bf9e320f46029887487871f5c280833909ee13bc7a88f3d074649fa0c4c7d50fa6378c7ca8fc31f8a3c5c255884b00a61dd47de85e71ed206247bf42f185e20f0c1e485ef081e4e921e1c2f107a20fcc02a85bf033e06843ea87d110fe0f0c78b872b0f563c721e1cdeb0b860f0a43fc3d105e237ac2df819f0faa1f4443f85e112de26b63cc872a92df06841f98deb0b8625bc7be89ad1d3d25be1f9925f12d249547de85cf1d2921fe17883d107e637ac2e1819f034221fc4b78fc324fa49524b7c5bf0faa1f4439587ab1f8d21fe1f981a125210f4617885bf033e1f543e88e651ce60f4439587ab1d050f466f581a11cfe166c9d2806107ce0ec47378e811ce2178473e42f19bd6170c2df83a1033e06843eb8501067213dc19684ef0fa60ccc0a382f11cca39b40a0927f0bc60b3c7408e7d0f0e0aa445f8e8307a222347038aef1cf616643168fe712d64de43a383df1c050f466f585c3034208ec37090811cf6098c7f3929b12dd0bc617883d11eca22343708f7087a30bc40cf85bf07421f5c280833909ee13bc0a3927f1b963e3c101888d21021b841318e1b1e3a0f447e342f18342067c178887f1b9637ac27b85bf028e0e8427787d70a020ce493f85990b863e5c1e78f0a90ff16640d0819f05e237ac2e18f07079e3dac2f08f671bbe25a48db887f1d39377e4b193d6879f1e1c97d807685e337ac35e888d05e23c1c7b280530b321afc7b385e1079e3daa178cdeb0b7e0e843eb8501067213dc277814724fe178c1788fbf0d7e00ca178cdeb0bc60bc47d68f150b32014c1e7c96307610bc635f86c31ef5067e7348f03033e3c7c6f583cf1e4217742f18f291e5e377c6f585e31e5e177479482f112d246dc43f8e9a9b9710049d242f19bd61774794896305e10f3e1e781c91e510f3e7348f0300a60fcc1e790e505e1175e018807085e34f5c796888d0dc23cea0cfcf0305e23c840e48f290b3a39a41f685d700a606840cf83cf8d7a223479686c51e450bc63eb87d5028e0e8c1788f290b665762178cf03028e0004734805305e23cdc2ea83a303420fe41e785e31e5e372c9068ddf8d7a1afc4468f2c9b970fe401b805325e10f3e2ea8e69006e06843eb87d5028e16542dc815f1e5a372c4b591f7259e3c8a178c3a303421f5c28087d5067213dc27787d312f612c42f3927f07ce1dfc3ba85970c2a0a8c3c081831e5100060d0832d06660b340e480011cd23c0c79480530b960f3c79b8ddf1bd23c7c6fd859d0faa1f4c90686030d7a1e0444691df05e23cb26fdc97105aa21d26f4ce6903923ca46ef80530fae140419c84f709de051c1d085bf24fe3c848728deb0bc23cbc27b8147074213bc3eb8501067216fc93f8f211cd207247948ddf0b9606843ea87d11bf63ccc6f4815b04061cb479687812631) (q (ReplayFast.packedGroup 6 0x1f642c385910e1a1c3c2948b4915ae4744405853f0eea2d4c5a0874122951b1e1d0914d0fb215fc1d1859108a24c3c39586410d121b4c8a4942d108a1c344db83951692217c88d87890d8d137e1a8851b02224eac32784df11c9196e1d0914d1e823cfc3024659925610fa323c5632299167650085a30b3a19643cf87530c8e0d442d186590f3e2d145b495590cb51e7e2628a1c8ea716f432d8a108e5b0e8c1d2854708bd196e3ec857f0b221cac51489530b460e84386915f0ac6196a32cc51b0e5a16f44a986588b3b1674396c3a3074a2824216c42d09d2117a32dc51b143a19662e785508c8f282428e842c8c0b156c2b091d08bfb50b432084511411173e29585bf87460e9422f45bd86a222548d794d71e55168e1d183a10815167621a84331e4d11d68f0942c88e71a9c22e443b8e0202e4a38442d874a0e84227442787f6167401b92710d320f3a208c5790b061a021e7c04f07f601c2178c05105e10ce62cf860085e300d4a04405b80f2016a161cea50239067e1a786510a1a1f8a0aec7890ad901861f493652a71017e8fc93d50a3e04ea020c04326e100f61a8884928590016089813a8003001400040338ac60102002c72d1f6d000600089ad000a019c19c4005806626b403082c3000a067c01e8f471e1e00dc2d1843300a649c4484890d125e21c403881a91e521f443e9847308ea152c35e888d1f5100f601982c3000a067c362803d1e0a172c0d6805327ae25a48db935712c60a8c4d6806110aa067c00087d31ac235d4208823100be3d446b8874d098635b201ec00500661b144d682c3033e16fc8fb896b27ae00f40da8f0302ba3c5c1e7929f0f060bc21e7c5c705e33c6411b8f0a807b067c1618033000a1b142df91f712d64f5c2198855000235bc90685c5137d00ce00280331aa23d2c21a8e928067215421389ad00c221541e782c3006e26b40308005085a104442a80010fa616749318905121a47dc8db887112d610ec6ba8d510b3a10ec4d682c3033e00f478985cb00a636649ab82a30e8608c4019403d8b3a10ec4d682c3033e051c2b785bd1f5e3a8401982f1007910ee4d682c3000a21540cf8001036a06b44738f2d1e26057411b8067237a3ebc0198fad0b8e1e0c36185fc885b26b403082c310aa067c00085011ac2239c7cf81ad1e2617ac03391bd04b10b0e1618aef00c239b2161caef1cda215416188e71cf5109e4738f4a879f239c7cf4339a37a514a161c2c3074600140cf80010fae1f540a38e771cfa39ac2f185950b7a39fc19c8e590d8a16648f291f712d617f42e58e6500ce46f219cc7830f123a0473982371cd10b0e002819f1cee39ac72c91e5121224bc360896e85231edc310415d8faa1f4445f403d8b9e3b52002c855000a239c7bd40059e822bbc7ad80611eee16740cf82911efe37a43cf80051e462bbc7ad80611eee0a447bf8de91e8216740cf87d70fa6178c6e582c30d7a1aec1108e8d1e12057401e42c395de3d6c0308f77000a3c8c6e582911efe37a47a0859d033e0f3c302400595de3d6c0308f7705223dfc6f4864703d63d04729819f00021f2419c8f09271e019c15182c31f0200148de8f7c800b171c374859d073218b435f88e3135625ac4b487ff12ee47dc9bc93730cb619640a18005028a1d4c216843b0fb6109c9b8433995de3d6c0308f7705223dfc6f483391e811e7e7be83cf11c50ce60308f770b3a067c19c83cf92d647dc48a43399bc63662148caef1eb601847bb83a31e821f5c28087d5067213dc27787d1028e16f42b7927f0b2a170c2f18f7d0d7e0a447c08f090b3a3c8c0d583cf1cdd191e7a08aef1eb601847bb859d10aa067c00087d1028e3a345448f7b087a00f48fb896b0c8e3dfc2de8ddf0ade35cc69b8f090ca24f5c73746479e82167401e91f712d610f41cc8de90f3e3c8c4718f7d0bc62a5c6e586471ee92a5e3e88dcb1ae52a263eb87d128051e7e6f48f410fa210f43cf8e3d1eea1ee47c3479f9e82167401e91f712d6238c7be843d1f0e1e7c3dc8f748f3f36ac32886db1c75191e3ea87d31f0e191c7c084a70f3e1dd2323cea10dd2171c4b48a971a6e2a24323895e952f192432b8a9712bd37a63c187891f023c8c11b8f749bc706b47374ddf800249947918dcb836a39ba6cac7b91079354642a88e695df0f244d6c5012ac925be21c847491cf1f5c3e885b911cd258e21c8e88922b00f474648e784061a1202ec397107900f601e805c917f16f4148c2910e6522f68f9854e80831ee402048bb8faa1f4c2f482c30eed22361c9884090ff1f5c3e982212a4121d61cb884090df3ea43c18fc480ef06a403b419f87ce21bc48a819f10ea0fc41f68f4090eb39bc1f48e6a833f0f9c4378915033e39b479e83f71eb521be1f393a510ab1404277844e8abb3d7c73983f11ee90fae2ae8e6d07d639aa179d2831cde0fcc7ad419f833e0bca396c0010a0213bc4ba8452833f067c030872d12c63d1a0cfc72d07ce0fec42a405f8f021f543e98f4500be067c7a8405f8f021e1c3c18f1f00be3d3a42ad3a51e81196e31686bf0cb5212e1548d5085e71cb41f382f28e5b1cb41fa83f91cdd1cb603085ff1ced01860a385b300c117fe1fb8f7684631f543e985e7046100060de80008b9f014443a45bf806e4b3a2b7c7d70faa0e8c7fd42f189561f543e985e90596) (ReplayFast.packedGroup 6 0xb5403641898faa0cb43e98333059e0b342ed81889bd31f543e88de89c0b000477f87d50fa2098c1388fc50f5e56a26f4c5af0e5537963c282a91bb936963ea87d329f936560008eff0fa2098c1388fc50f321a1a699c5eb0a052df619683330e6e0b3c934445580fa000477f87d70faa3a0c0d981a51f523c740a485df1d2216542d88f591f0e0fdc19bcf591f76000477f83370a020c942778e97040e11540f78da496f3518408b4b6786d655f259ec3df02352cde1978321052d2c8634185b7089d2c563e887d30f6a20f2543c7d10fa636520fac15103e929765e28bd305d22f0252bc01725bd29365268a57208e10cc8214a57887210f48a24a4da2e2412c21a9150948330548dc8c16946f0bb41c24a1d867e4c22508c3430f2d28062868e5093af14bc3cfc50d1bf51e1e2879239088e49d23a9d2a712a51cb629e88108b230d942c846d38a5e4c0a339c82113f516fe4188f5c8b230bdc9c4458da99e06940d991128747406c0d2910c80fb0e8c03e84608b0f14bc286834f08e7216c3f143a587de1d4a1d0d1dd269d01f603e86d3143901f603e83a10d122c842e8407d80fa11cc51b43a187420e942284493ac424eca1d2c3a1074a01f43cf86410ce6124c508807d08e61a2452e8a57148214bc286834f0fc645b44d744938a1e01f43cf84730d12124c2e88b7c8927152c249452b8a56161c8ca87852261161e3c18789227514ae89c919f0f0e464a03ecde900f9137e4108f0c885b34cc2aa407d80fa0e8c1d2842c80fb0e8c1d2807d0a76117a03ec4df143a2cdc396868907460e9422f852b0a7e161c2c681350ba201f22c6ca1d166e154450089510e6e469c4008b1516fa35c454345878b1a161c35d84df046621022bfd3dd27b5137e2c685870b7e14ec50e853f0a5613a435d872d09be1a242bf8135149a15444a891a70e5a275a2bfca1d0b2216342bf88430f562cf43fd822b0d012cf61b0813a8b2316342bf8591167a0d7c1b08681149a1fcc3cc8a00967b1fdc3cc8b3c8b23161c2c88775167b2c84500c3a30aa225448d585d116f22cf4500846d22c928065bc8b3d150e2d9c2ab846d092e45fa2d1c35b26590fae1f58de484f70d3413d407d80fa2df226fc4df0b4628024ebc9d7276628da701c5230cfd37ee1a284d69bd70b6c19f942b283d37a61d183a50a8a117a6f1c4d51f55377e28783431985372e2868345198536ae40d947e9aeb0394a944d738a5a04426b8c50d1adf0d149654d6d87e640126a8c92b12ad353e22383809a6f202ca3c4cb5a246254a5b8c81d29b52da61bb93cc96a746aca0f4b378a1a142c59b447387460e942a28472949b143c2858a4c969303fc1694b458a8a1aec2304b418e4a20c49bb4b3387565752593c5f90d9d2b5e338930c958319bc9864a978e26473a544c35f0ce21fd253ac35f21711e7e291879e94e30c74a3c4a29ab66456c247484985d20d144248902942314942274a09904205a24dfc9a90f2526ae1b0811c930f05b414e48e386a6238a4bbc523283925be392896386b60a6a48ac25506e254f2484c70d1211243619f95e72bd524261a2919c920b0d2c424886c91df231408a48e7a29a10f482448e384aa0bdc14d48bf84aa0bdc1b282cc911b0c0c0ad829c90e3254c8d7886c90ab0dc465a47ffa47a15323cfc3a507424f1a03ec07d14b91b4e29d85be8cb7147c29e881f0ac918be9ef88f68c0b258424645618a8214122adc5230fed137e1d183a109be401c80783e92029137e1d183a109be0fc41fb913e89bf0e8c1d0914507da45821d3c531203d01f603e84930ab60e8c1d283a70ac2137c2b185590abe0fa47b68f710a0915861d183a10c0a398c2b0460587460e84716456187460e843028b168ab70e8c1d283a1074e18bc58b85610ab638b473185048c5f0e842b185590abe3d647aa91d0892701f41f385870afe0e8c317849307ee0fa41fa86d32026196c80846d38c5e01f424983e907ee0e8c80744938c5e124c50e45fd87f24032249c3a10aaa254c8d784930bf918be1d0862f229a0e8c89e914500fa0f9c2c3857f200a0fcc32d91468c5f01f41d183a10c5e1b4c8a0875387f6400a369c3a3074218bc89f91430da601f2317c07d07420fc4805807d07de0fc41d0900900fa18bc369c3e70b0e15fc32dc7b50dc6187a317c3f10742401a23ac4752a31173ea8993868b3b254c2aa45298286051442843cb8a362394a16407d80fa28742ce83cb09bf158c2ac855f1f063e1c8e843cb8b3a137c7ba8f73079645da26fc59d0ac245da1e5c55b23a101f62ce855500fa28241d08953235e56dca16407d80fa0f2c4a98493912a46bc795843d28590f2e2ce855480fb137c2ce8a01074201f43cf914480fb0e8c2ce83a1227a3cfc7a0865b0a36044c08387d90f96173c2a9895112a646ac8d38895235e54647958997285a1904228852923a2151429f86d30a8e124c491843100fa18bc4778a71167a2444a1983cb2765124e23d849314ea4df45a946d3964e2d0421886c7890e248a26fc59d0cb6146c50e84df1e5622544a985cf0aa5137e1d1859d074245341a8851b0d8e137c5998451261e190434486d3130e2dc226fc6c70b3a196c50e808d09be2b0411f8b708d8f167432d8a1d0d8e1d4c4cb87db9a9e26e23a9c59d0cb6287450484df07423cfc7a0914d0226)))) (q (q (ReplayFast.packedGroup 6 0x5ae35e878102d506060c78033008201340398043000239bc7328e7d1cc21b0c2cf81a70302396a0e4c7a1039108de3708b210cfd060610880590301063e0268e77009a010401980731e1e010c7d080011de2069401a93531d4500ce020804d0066063a118c7d50fa2429a0e2d61b11f1010e3e887d307261b6c41e8a870f021eb43d08042838300042cf859b1df1010e28084f708be00043eb87d30bc61aec104818f008607047408e611cb639942e3859f00b2069c1c541c18382167c01a81b3046225a40e291b711ba3c22118cd990c06171c78c41c592d225c48db82d511ba0f3c74c41c180023b8477c8efb035a23749458ea0808700047788f0f1f4a3a8c2ea80591cee0694021418f9f16057673983fb1ee901ce02094530db621fa033c2f31eee39dc1f88f60809b01043db81cd246d010e916817e8083115402080671ee23a0c1f88f86808301cc7d4804d0fa6010c248815d00823c740e282ef1ad20f0c6b24041809a01cc7d481cd008105763dd8f9a808301f40398fa902ba3f042ec80430922019c7b8804d00023bfc3eb87d50fa21f4c54a8d671ad24bb42ca8fc50b2e16c47ac8041116e42d4151874d0efe3f1a0aec0670d12519a021c06728ce01f40ae80731f52019c7b8804d00023bfc3eb87d509ee1f4427e85d9039a2a546b392ed0b2a3f142cb85b11eb2010448883b51e3a25fc25e82f51175010602191f7242a010438b815682bb01cc7d4804d039a358a039cf9b1d06013403987a711763c740ae80671ee2000477f859f07e60f442f08fc11ce23e1a039c15d00ce3dc402684f709fa3f1c74183f300e63b7425e849712ce358c0e08f1c80e7019c7b88e8307e6000477f80351f8e05742e4859f0bde0e6c09f87d10fa6063c78e807325861e044378237054608c485a83b11f7622dc44887410e7648542bb8e330c92256211bc0671ee20fcc0008eff006a17242cf87d3046e0b2c3a282c1281e49bc93342cb87621d0470042c183d617bc437878107e6000477f80350b92167c1cd813f0fa21d1439e940f1222245c90a937912e2055c324833904c63eec35e9206846f1f443e98e330e8637fa118c7d50fa216d4395418f80023bfc2cf80671ee201343e982c103820fcc2e48d691a921d343a19317281d05760008eff03663a0a033c45500fa019c7e3804d0fae1f5419683331f3605740c78fa90bba260c2d88edd0dba165478e82d7056627c20c7c18f1f0e0fec741418f80023bfc2cf815d1f36019c7e3804d0a0213bc0c78edd046e08c476089650b6e114c7744237915248548db896b25fa3a8478e8fc5029216ec2b7423180023bfc01f87d50fa2055c46982631f8a1ecc95f418f9f3605740338fc7009a000477f8503095215e498589651f8a3b04750921b11a505760ae8e971f0e3d640008eff0fae140427787d1086a0cdc2278e5f1ac207ac1218b210d0905767ac8e8307ee3e1a033c04d046e3e6a026ce8300ce05740268fa9031e08c40008cb11dfd063e0008eff009a3ea4033815d1d06063c1658cb11ee1063e0268fc7031e1efc7d48f3b00023bfc74181af1e3a073c03b8b7d116e0fe490a8f591dd64e6476042cb80ce4e3c1178918831f01347d4806702ba3a0c0008eff19623dc4165818f1f350b2e0ae8f3b00023bfc74181af1e3a073c425418f8292063c0268fa900ce05747418f3b0bd615bc28185bb1dba3d6415583f91bf9063e0268fa900ce057479d80011dfe3a0c0d7832506663f1414c82711bce37746a283f30556073c7b88f9b1a663b72026cf9b00ce01347e387a31b49013603e8067009a3cec0008eff1d0606bc01a87d7066613f40c787af1f8a169c45491b700ee3c740a485df0c1e242a0c7c07d1e763814033815d00021f5c3ea8325066637a414c8de71bba2b7415482ab1e3a3b742ef85030b2a3dc42d88fd682bb3cec3c0815d1b4a3f1c3c28de91f8905763c08f3b0fa21f4c7d487891c3618a47e2406780ce063c7b891a105963ea40ae8d431c35057674182cb1f52019c0a4818f1ee215bc0008eff1e7600d40d782a302ba3f142dd8f5907f246842f5832d06662bbc1688d43894e3e6a577c97b0a061f1462842cb80ce063c7b885eb009a0cb41998f9b245e140c168418f80fa019c0a487d70faa063c7d485df0b2a070c577418f8792019c79d80011dfe3a0c0d780350faa13dc19687d3066613f41f9859f031e3b7416882f1196221a43c0921521c636540ab418f80023bfc74180670596386c658406785463cec0008eff1d0606bc01a832d0fa60ccc78e82cf059a25ec7b890b5116e48542d38fc51f36365425581572476167c7d4404d9e76000477f8e83035e00d419687d306660134151818f00ce3c7416680fb00ca3dc485a88b7242a169c7e28f9b24763654ad18fa880cf013479d80011dfe3a0c0d780350fae1f540c58067032a3dc40118aef1f520fcc2e492a095df3cec0008eff1d0606bc19283330b5e16c49a28fc51fae23a61388d42831f0cb419982cf00c60b42026cf3b00023bfc74181af0fae1f5427b84fd009a019c0318f711dba23a47e384bd0556125c6a68df9031e3f5c1f980230b623ea2474c0671ee23a0c0008eff0fae1f543e985e900461ddc17a878119623ea2026c04d1f8e2bbc118cf7104623e6a026cf3b00023bfc74181af006a3c7402688e880db) (q (ReplayFast.packedGroup 6 0x166e40f835b0fed165629e851f102a140440b45838e1e0ba46aa456f8a2a030c514456d8d661ab4039404d87ee01322aec7f709d213c440a91d9038100de8e392d4801b00dc1fb80530019121603c8485272506ae2c182fb04aa16142bc81aa8a070d7cb088ca723f2199403945018bc247e431a807489fb1d7c96d44978c6a178c03944738a121542238c12308b754647c88f2a87d714dc1f54455935e1136a1683f38c824d421f5d1a7100e0f4634493ac878744bc8c682a922210cce23d852d09350c9619987d1064a000414b8732876b151421086ad08c50ece3bd90b30ee901f603e9208871701f46fb433980fa459a19bc07d1a610cb603e9490860b01f46eb42f380fa42ba178c07d25250b7603e82dc85df01f4ab742d580fa581a165c07d2c150b0603e8710857f01f4aba42bd80fa55ca157c07d0d5d09d603e951c84e301f4226423780fa43b2118c07d27fd083603e8efc841701f4a8641cb80fa547a0e4c07d2679028603e80a0838701f4a1241c180fa3aea0d8c07d0cc106ae03e9406834f01f4652418f80fa1d8a0c4c07d0765060e03e93f6830301f49fd417f80fa4fc20b5c07d27dd057603e917a81b301f4442407780fa4a9203ac07d01b101ce03e8594805b01f4016404380a609d402140678a821d744084055807607bc930815480830bec91340238046010428084f70fa21f4c878805480bb1434297847280ab158c43a405188f6144c666403380ce3cda011c0330046010402886bd02fd014662786db28a5008e0ae80228067008c0ae8033004601442f78001264d0146000805500a23b9202ac001036206ac77040518362069c781402380a2010401980231ce600047308e69064a0ccc3da924b1bd2070c14c8e7f1cca062413880551bca3a02011c05100821b8c01183971629008e0008eed00a2010401980730386068401a802300ba05ac0c0807703063cdc03a8f18830700d40b5818100ee0ccc19682cf00020c9414c8f251e1609c41548dda80ef3ccc78b8fc30ba64a3c03b4181865a0ccc4bd82cd00a905ae01a8f251f2a3d7c785932b0b4d01d62d388ab0ba5017602880410dc61f443e987a900b9008e2ae8051008200cc37187d10fa6017437185dd26de01cc0e187d70faa1e7430a802321de12447928f951f2e263c78540738dc6492c31387a900e601d40b5855d07ee01ac7a2417f90fe514a0b5c00106660c9414c8f251f2a06bc474407580023bb2039d24b1ee901b6000806d1dca3be41398eac80db3af413882771d69019e0008efb04de3afa02ac79d1b4901460008ef100663ca40208e77035e00d40288f0f00a60154033806d1f4a01d445b92150b4e3e8c7bb83f71f163d1c3d5823080db3c3c0008ef1006a3ca40d787d5065a1f4c199897b0bce3b4416682a70eee1e043ca856d1f45015601980511e1e00040e78f291de239dc0d7832d06662df47d289ad12f63b44166936a80a301f40008ef11cee00d479481af0fae1f540a480551da2014403682f110d2219c8fb921524da169c7bb8fa300e615bc2ca8f610b864a62039c0011de216ec2da8f472a723e7a036ce7700aa019c03685ff1e8d01b60a4856f1e523b4402880011de200d40d785bb1f46169c03688b080ab01548d084a91f150156794806700aa00047788f29064a0ccc039939905323e8c1388c0e80e700047788f29064a0ccc14b94151d71015673b8f6100aa3d1c1f58e8f00023bc40d78f77009b1f3c34c85d68087014c0bf4033808200043e9818f0066167c2cc81c1057e3bd2019c181008201cc02680430066063c11b8183057a014c1518001039605ac4b5896912e2485493682d5072a072422d8efa839300043e987a103921de424883b51dce00d4105416b8b961f443e9816a8397063c0208073009a010c0198181046e060c15e85cb0fa21f4c0e5896b02d718040b58d9883970abc106818f008201cc02680430066060411b8183057a172c0a0921503964de2157c03313fd08360208073009a010c019818f030208dc0c182bd055e172c16c87c90fa21f4c374873d0e92180c7188e331ad225a43d68305236e395c7de8e0f11ba08341a281d5a4f20dfa0e5c04100e601340218033031e060411b8183057a0abc16c87c90fa21f4c0e58e331ad20e4c707834506fe23dc47c91af03aa36a4114823b1b9e38bc0ec868d1caa23aa0eac1d50c92585447541cb8b9600043e487430c0625a44b891b705aa237434a81d91efa3bdc72a803502ae25641e7834703950af6151823700021f443e98ee11e123c5409f859f006a1b0c15e85c507260ce4005805512d625b47839215125e07244ac8f1903d60b049bc862d1e261b843418841084a152c23842c18fa61ba439e87491e2e1eb47184237800206b40d98ee0830706040c7803300820134039804300021f443e982371dee3c541c9859f0b96014c0c193570f0246dc41e89690d7a0ce211bc181031e00cc02080010fa21f4c2e2823700a60b2c9ab82c1236e000c77d896907261b0c3d093d7107a1b8477a4237831e17140c0803300e6010400087d70a0213bc3e88ee11e1200d4361833912d648544ac81eb1d0a055411b8f12857b000477080350b8a1b0c15e42cb8b8a00043e9805326ae46dc4b48ea10582000c77c86c3057e4f5c77a42c18b8a4d5c8db89690fa21f4c2cf83390306) (ReplayFast.packedGroup 6 0x14bc4c68a5115da2b0a395c0e31081180e46793b2827b04f451983531551171e38a87090aed11c64e78a2d13da57dc50640e3803200a4071847101a2171c22684c1109616042c9872b0ac642c22e3c9cf145a038c23884c110fe0b642c085930e5600a400c80d10f3612fc9c585c71c6e28922e3c6032b6e00f2238c9cf08e228b42e387ce90ff160400c80290b26051c06894648f9f28b443f87cf139d21fe137847111220d5c07189cf145a146c4f085390b9e28145438a7088e3038c4e7887f145a0b641a195a70e0211c243fc2d9145a289471b8a0c88e309bc23888390a360b6429c83430b0200640148fb3078e03443cd85c92b4e180c24491548c072c742e78aae88e30b6428d8a83156504f61ab8a3281c728b430189cf026600a401080ff068604f451289cb1426274c29a887f15a60e0471b871104c623dc47c80df01c646ac44a847090ff289416c82e310fe27c2569c51b06862b0c4dd884b0fc12b0e1a191b095070d5c5384959a12e25223e7c7cf089a51c23cdc14d028e4ce2301ca2d0c0614f44e78589003200a40a6814704de20949ce879b12b2205456192d901a22a0c14f4ac3939e28b43cd826f11222a0e1ab851b14e327846a38a2092b30c74137889105b20d0c00c8029029a051c068953b053d1e6e301882514e220941378019005205340a3889101a20a7c3cd905e8ec70be43b14603945a180c137895905b2273c2e3c1470a363944912870111f2171c14e4a33829a051c14c843b88760a5a4acc60304de16240a480210052164c0a689590efe0bec448831d059a04cc07f49598c0609bc54189cf0686284c519838111ee469c4ac4ab3868605340a3851b2b4e512c2e44a8382920bec5594603939e2a0c51285930b121dd40a4860305b22ace1f682d28c0728cc559860316bd2ace51985930b121dd41a18149029a051c28d86032b4e1724380870f01722b6414f831d026658fa541c9cf15662d8c57b8b7b142223dc8d5941f02662a0a559c343029a051c569927511ee23e48d38895235e2b0c98a8b5f007a569ca8c8f2b23a6190438080b915b20a7c9a88357164602345594ad3944a0b8c57a8ae90e823ada561cb591f6a2bc255cc73711d128a629e8a28954f0dec97c4a958dc64002543c8391f65299e2868848945320a47d949fda3de3f924f3c46f1a1526b61c088ff125a286450689d30a6211ca485c10d121526ae072952a9353224c9c3498f87d623da4b5c96b06de22146a7898f1352143c4e749a99fca284a4c7c36f0292053407c8f1092ff148c686496d8a1a15424b5c33f06822a9a4b4c52f100d259e00c80210052009c5288d39165925963e681d10d2613824accfb513e1245e3c7891193520e12485c7d306ee4762226c44d141923be29389aa91d30e044d4879091bb550c93a48b7916e27c239ecb051612299c39e8afa91a714c41a78110918f2aa45308ac315722af455583450e7922ae4558ac3157a193c55548bb900e1b042a948ab91562dcc3298b349157195c3288b2e8f9f1f3c569870d15b91f3e3878717169511364f680c3139d0fb60a480210052053407f955102050f9655e934f165d0aa629d82a886d30b6c1c24033806627c21b3d225064b23e4159d1af08990aa641c856484df04dc506826f13da28b4afb89ce84df16242c08019004200a413784c1098a03549c583e5141a27f44f68137139e030c15482b321460fdc84e42b387da0fc484f42a99fa23f3c1f48fd284df20bc28f934281fb20bc9ad406d8a3e3ecc3379252806722444f6806d006627dc4e78349070223e444a95b3141901b64e780330052006444880cf029201b41b389e7141a030c84381750482276a036c0290032224406782b30b02164c8ec832500d900ce01480191122033c1598021028e1f3c07e88b706d2476445d89ed04de01b445582a900661e5477f48bb8052006406789ed02923ac41548ebf00da1e5476048b793da0b6c4fb47cf8052006444880cf056605240a5814d0f9e22dc19d89ed05b60e1c4fb48b79d620a9c75548ab8292052c0a6814705b609bc4fb8ee106d20cea3e7c7cf139e030c50647cf912227b2159c0190052042c44880cf115627b40148021021a1f3c07e8149028e22dc7808ee31d8e3acc15982771e6a3cc43ca8f38916f05240a388b704de3b0c1538ede916f3abc1538ea8915727c43e7c32b021a05240108029029a1f3a448c019005205340a39504910b042c3e8836123b121fe2c481490b26053416682d306e21dd243ac8f709a64862437c84323f1212e51289ed0e1e28b240bc77101d91f3e166962b059d1f261b682268c7f0b6c45144f58cba1f2440b84e909ea47e4190863e8f930c7419491f909da18fa3d1c1c324611e863b685a68f130b6cb1447778d5220623b1c187244d1d2603290ea8e7b14c4088473bac620474293867c8e6714fc1e9872e8e2350ac09046dd8f96144c47846af83ca33ea223c44708e51a6628586858cae17fa25ac4b508c2036c34491a88333066432f46618a022052314c52d08e5183e3b6876700e5180e98a889b24e9180629d84b709d615922ffc345231e0e0a2f7c5270bd719ec43e45df8a5e142442d886c8baf1d7438e856d0b4d174e23d854f12c2123a2e4c34311de49d22e3c0b91c4117166a8843e8b4f1504408459f8a4e4f549bb8503118d))) (q (ReplayFast.packedGroup 6 0x476416c87ed0fd621f44fb838511f2225450289cf270e278236fc1a10b1216040a48147027627dc07187d1101e4764310835b0622197a09ec1a3074600cc1cb86df04560e8c0d18033072e1ed42c785890a7604f49c093510d76081495447b5834205240a3887705223bba36fc5890b02052c2c9814d0276043454388410fa60e2c2384623834216242c08149028e197c31187b50f3a00dc1f6413d83d606842c485810292052c0a681470dbe21dc32f8a870c42038c1378b0d027a291236fc1a10b1e16040a4814b029a051c1488eef150e19f4103835704de0c4236cc033048d189669a9107163243620d1c1a1074616242c08149028e163431081a30db243440d4862521b11b660d18589074606842c081470292163431081a5035e189488341a38b120e8c0d08581028e05242c686211fee3fa40d190010c4b1eec6d243a38db20e8c6b4823f046a1b7c3128aa514f62b2a3d8c1491acd1b661d18d690292051c36f858d10fa1b644804625874635a412182350b0205240a386df0b1a353436c84611aca36a40d281af1b4a189488346e3954a1f9456546e1955229140468afa8db72b245548b0d15f607441a78657258e4d3a1d1c6db12021b84122823f10fa0e8c419813701c62aa45868a450b9e2bea303c58f0b1216042c98b0515762ca43f28a5087471b8436d890110fa1b8c0a38d690292197c1d18245047e090c09d86070dc220b46714607943227dc4f08a2d0d3228121d1cd69048a08fc1218149028e04342a387b1025604cc1d186db0dc6514c9c08acd0cbe181c1b18b49060d181e2c785890b02164c00d8b0512ce2aea1d1cd690dbe151c12182350b02052400c81470b1a1b6423093811aca4e446d483a31b4a18946d08d35223e2a541fb86069b5305240a3906121a229941088aca9b4b05240a388cfa22243cc0d290208f6335a42c08149003200a42c9814702561b7c467858d0db224043f991f906b6033c398844d0f6234d484d48cf8fa2091412181490296051c371882d119e197a6cac6571b17145c2ff4ce399c60c426b4c24313b5359e88b910d207a07bc21c8aaa9acb05240a3911921f606948144a7b8292051c5328a77034a445c0f7903c94ef3f240f7902694cb000c81c843921f11b7e0a481470dc21b7c2c6c58d299e43440d690f48f93106c9d687c927ce29ec5328a770e9a32fa6b1c14902960dd4a884d618fa60dc48ec4d558fa6353e085835d23b135360a48147299e3fdc7e686d9042240a26a4c35708e135162869440952b05240a38a950cbd13c627784f123b1350e47b8d338d1245b2698ca4d25962bea686c6a7294132968d391ab0a6e3294090490985da242267dc3572165333606d9554996314342ff4caba6be226c5084ca5a3324df25bec5230ff52dee8c193bf10212d8e41c85390ac92d7e41792b696b305841964b4b814a015c423484f80ae01e44274607886654e4360860696930dbc8ec40498f8201243e349a58a1a1c3c4d28902915b0d84a354017802e004c0814155887216940aa88ad1b152cb61a793fc90eb557c43a8d46964714bcaf94b2185de492258ec34309ad2c562a0875d10360dd440a4b1185d22a3a57bc689263d2bd63378450857f0bec15f406d906601b22fec52f22a50fd61fa85fc8f370d7c3cd44f5903a13d2578c6d123c51dde1ba8776922b0bec48a44fd904a13f2135c34704d504661a6811882f305040bc421391fe084a577c7d1294513863e684e084cb0424132425b821e096a15fc36d057d08de29f8236878344741e04aed8bca32aa19cc23106712ba6198921295c7080ca2848df867e237a56ec33f27f10b561b882d495b30064acd41c98b120722569c34f28f92b3616c8ffc95870d7ca9241cb86e2072a559c541155f0d541b586608ce7097437f4661904219843394a9d8a7e525254cc36b104e4f32547cd4f0aa1165640f8594950f1f44b074a83807649849334a3f86820d0c51f4a718b560032524c51919410a462c48581052128ce3808788944b46d49da4a2185b6092cb13479b8296051c3cd4a138686030c7e54a0d85b634e24f8c3431f9527b60a68147272900de1e9803693970c3c32f498d85260c2a467c311061e0d6ca10489186da0b5a43fc5f511d120f65848ac90d262c42407cc4b04dd1f260a4814b0f911e6e33d820680670c740a581470066081a39dca93153e297c51e8a9d0f9e2a6206bca4314a61a4c52c40338b1e16241118033045608e41c485810292051c407837113ee1cec06b8621108620f432f8137275a1f9c16c8311070a1e6c50288f711f202e48d388951442212c51c8a59276a290a425c3430a32045239dc147153e2a3452f8aa30a6e4c0c4e48863070648941c2833f15420b6454787e7195d035e1c48239045600cc2c7858904461184407858102920084014873b01ae188c3ce83d316911cee1c4831d0b1e16040a480190052051c32f82fb04de04ec06a873a901f163c2c08379101e118c20d867d103616242c086210292051c18791748f9f11b46ef40338c8208ac11c858f0b12088c1c4831d06de0ddc2a3812b0266118c8b1884108361f9c3e78a43159200cc56647cf82921f3c5498b0915c62c445828afb08da05d4349910a8f9f212c5298a591492294423687ce90972864019c3431f9602e43cd830700651f3e34989850d96) (q (ReplayFast.packedGroup 6 0x2aac5658341070623dc466800d222e00a487c400d83a219343608215008607bc7f4800d21b9010e81c8fc914e2411201ac451028e29943d88029087210cc8224029a0ee409c82a915d00b2013200cc58100320f1c0678033045e008401383a30b0200640a3842500c200a4a69887d26a224049c58689080600d47f48fc91f9a409c53b80790b4a2a0a01ac14700aa09044e78107029200d483290611d4e010c83940358292051c02780e3207a40e482a904f006a16942e586c50799038e02780792726219c99f92f901350156824800320da45f403c8054805300cc11c85810b1e0e8c33f844b045e0904010801927160184201802880c3163c2c48b450e5d00a601485930e66120c3e8841b0b0246cc07180610a0a15142a3813d063a0de43fb82f905fe1cc209ec8850275038e2c78589021a13e408592eb2702100435d865b0275033e2c0801907ce4e2c01982390042009c1d1858f0b02033c22880d79c06483a067c58f0b02051c34080a1019e457483490dd208a16940f7843900f22a0a067c14707ee3fa47e48a77086a2aaa050d049000641b48a6917d00f216ac0f788e7150501f69ed857f22f20fe480d40618a46106c29d935b101e117c20093a88067009c4ed4021872e018401985230836009c1d1887d00fa2a4c11780a100fa009c549803300c2148c43e920f074616242c78223065608bc20d802101ad01f603080330a46483c43e841b0746163c2c4802100fa08bc067832b0446035e231813d275a09642a285470806210c1bc82ff2365033e03e822f00660184291887d08360e8c050c7d10fd6476427c810d110a163c2c484630d76207c09d407d80660184291887d0fd61e6c3e88027074616242c081490296164c0a682471516358c1a08aa3070623dc03e80a12bbe043452f407d804e358c551806100661e6c5458341070623dc8d3858f0b12088c1b9836d0f924c7c54894f5153500ce0308027074601f406780330472038c32081a31aaa035a0d1caa1152628f40aac51b0bfd038e0a5814729a6352410340cf80fa018401383a30b1e160433f94d3019e08bc6b1872b1525033e03e83a3048e01f403085810b1e0e8c33f858100324d4443e8451108a14949c584710c3a0c0c8d9407d80c20e8c2c78581047a0e3c1c4867f09e221f2030c3970746018403e80d70fa6033c0198d4e819f0e8c030807d0256033c5868aa9069e04dc39e40d7826e2102067c0611a2a0e8c03e812b026e231c1c188f911fe46bc49689d3019e035c59a8b6b0a624d2a06bcd451a8d033e1f28b7280fb018401383a3028e01f406780d701c632dc4e78841108a358c485824706c605543038303053a02e47e540cf804e08e44ed407d80c2009c1d180cf047201f2067c061004e033c06b80e30c0d035e54986e1045e1b6a067c0610746152c66c8841118e358c0678b2f15f6351c59a40cf8a16073451f80cf08da330c53087e51471033e52987e51579018606b881f1ac610141d1802704de181c123881b034604ec152837712160d6c03091b305b20c2c067896b039b2c241488a44819f242c1ad896b15f5018600c8029019e009c1d185890b0205240a68147039a187c27b846110120b3c1f688b7006e253422690932132421c84a907f00c2424227bc5890b02187c00c8029019e1ff40a4802113060f4c08183ed089a0a8c4049059215242ac34e908a880b0e8c013826f01ae358c123881b103e068c2c785890292051c08588ad110a0d840958d61044611844778ea5131a073c9b784050b1e16242c0859309ee2c1455d9463068226b227bd1c5149a29b457d8aab068234c206bc3a3004e068c06b88ad13b6055409b884282ab05240a387ad29dd035e1d1802704de035c0aa81330c0e13dc3108b09148a2b2457d827b1551188651f838289ef23dc8d3862109ee2cbc59c86d31595188655e8ac50da62a9227bc8f9112a23dc8d3938714a6290c52c86d3026629420aac02702a9035e1d1802704de035c0aac22f1989035e1d18027034609bc09d851f01ae0c743fd8379105e091c2c0859302aa1cc2148caa904f62b220aac01900520be406889ec81af163c2c483a30d76009c13787d1052247641ad86210b1e16241d186bb0032009c2c081490052051c06783c7089a188c06b908920fa423c0aa902e81af163c2c486bb028e016406b8fd5214240c4852804d2105035e41e84f701ad188e0a3902b20ae07bc4f046218b1e16241d186bb004e068c0a4801900521884067844d20b642b445c908c8c43163c2c486bb029240ec828883d01ae40b427bc2110dc50a4629d8ef284df068c0a5814706be081a0d1c58f0b02052c0a6867d0d021f4411e8033045608e45438d4f151a2a7c5498a3d021a0d0c39d8a5f103e0e0c55188f7234e4ed209ec58f0b121184397822309ee151429d890723b101f654980e30e75009e1d181a3034204f40138291072605240a38623026e210c3dc8fe2804f06842c48581029200640108029028e009c32f86210f5201f413783970c46210436cc0d511dd188e3e98d630c46353c123462387121b6209ec3a3034606842c78589072e04f4123862306e6088c1b6813b275a1b7c41788ab01c62c3452286e11e4d1b7e0d085890b0205240a386211395188e0d083a303460e5c09e82471ac61ed436f92490266210442187d10c46) (ReplayFast.packedGroup 6 0x10c288839f07321f341ce89d5021214dc491893109161c044d7889310720f2c11489d10b9610ca021c4450796010a222ca270bb628d411489d50dbe28ba1e5c3cb146a0dec1cc839d0a7a1e742b1873d09ce45643cd813313c6274428c808d270e226449584450c82017c5af831d0f322052273c5630f3a1cec1cf839b142a28bc4e887cb0a2e041c09989d50a6a139c27892db127a1cdc24c479d84521e743d18829104a2dba3d1c73b0e7a1e8c25a84cd145e357c0a387990d461cb23d1c53d0a2e1f2c39d84b5099a4e7409789d5142a139e4f9853501ca139a3cec7810f371cec25a84cc8e7b08a4511473b8452288c50786db09820f2c51385db146a28bc414897d22b227cc4f182e31a711b762dd87f28c472dbc5a385db16e90f2e1e586f68867288c51791591abe278c9c389d0879704dc1e585190a22293a1e5c53702121f341cc839f073a248c27884e7112623dc49889c126fa0f2c31184c1141e274450a95b3091612349c3927529ea27bc38080b913c60b6421989f28c470e641cf8a55169a212c9c392752b66122c05c8abf05b20aac56f870106ae496c57943cb87320e7c50789d109161e1493a42298dba0e641e587cd073a0e7c37b85370212248c493873b087e194c32084f113824ed447b8623145e147c1c1833d23f220bc1148a268e770f2c37b853702121f341ce839f124623dc25a846b07060d0c09b8a468c470e7c1ce86228d7f1c04456456d87320e742b643cb826e12d41e589fe8c432d9456d941d16b50f2e2358a3513a21bdc08f84250c1e188429a87d307360f2c5178a150a3e1cac40f9165094e129422c872c8c431bdc08f84250c1e158c4e886f706861464084839f073a3e1431043cb87320e741e5460f8c1e1afc503472b86560c8c15f46bf8d7e28bc29b865b14691afe35f871b8cb628ba35fc109096a0e641cf839b073a1c6c5238a4f14b611ac28887cd1242248c4e3891b124e4ecc21f86bf07f91c6e38d87cd14691c6e28c834302120e7c1ce8621924223fc1c1461d86ea0afa307c4b50e36183c08485ff0c9e188430e8b3a8c43351c25a85ff0c9e2ab435e8399244a394447c8701235e2c7c310886d104a2b441e091548e370e641ce8a6b14de28ec23583ca896b12d437bc13313a915b61a285170ad91b8e8e982e9212d15be389856e8dc30e7c1cd85330e82558c98a45a584aa538a2b6c64f11ca4eaa25ac5a50ada196c51a85a50dc220dc4fc84b5140e0fac47b95fd0db508a61c282ed13c627a411489dc8dc3169428f856d26851b7e29b87cd02120e7c1ce86db144614648ac89231352278a36dc13713a112d62d2851f0ada4d0c41784b502121f3429b86db138213c436ec511141d1b6e51393151429139e084839f073a139c45381208d3b12cca84467d868a0e02326c64f0bfd175e3ae92d48b4b28bc3268a0f0212144c2eb85370a6a28d450a85a5144e19869988f428c9b04e44fc46238a2e193c5404621868a5874310870d163e193c5a3462196de4eac598461d8a6e175a307c51b0a2e292a303c64f28590f2e32783ca8bb70e641cf870d0a264a047a145d78f960e7c1ce931309cd12d61e984b48b975874a1b85ab887245da2d2c56d104a1d7496a84eb2685167e29e88250ac916564c792248b270e7c1cd858f81ca126c4a188a7283d16263a280e51f5515fe1a28d568adb042426284bf142a289c5078535135627cc2b68a2f0a2615fa2b6c53502120e7c1cd8589093224f449f856d138614544e883610b024c5451a45898e6e1d0451a881f25b516061b882be8aff0e641cf839d0f961c347ed89248adb0e741cf86dd145e147c499839909e2122c3e687010e2628d42cd89ee8437061c17f836d0436089a290c545298507563e681d1068207520d4d131204606a4889450392b62972280c4c116c513e612a8962851b0a3491144f78ce220749ea44f1873a0e7c47844978cc601ca238c2e305be3032226cc1b05b63102225c3610a4e19bcaa28af5291a114c9f284fb27c6100425e41ed83da2de2006c36b06aa148c006443384aa432a202c8ff125a23dc8d3852f0a1a22ec6584403904a1cb21fcc64f1b150f1629d83c487db09dca9343e58e36055a1e6c5db0f3a187a1d1c5b50c6e01ca006c00d0cc10e3e0068aae871300345594339801a2c8219bc00d0f450c16006849685e300342b642ef801a183a16ec00d0a010b560068502859700342cf42c1801a175a15fc00d0b2906ae00681aa857b003419c42af801a0cda148c00d060909d6006943484e30034178426f801a2bba12cc00d05b908de00682ee8463003416a420d801a0b2a105c00d0581073600682be8397003415e41c3801a0aba0e0c00d04e906c60068270834f003411b41a3801a08c20c7c00d04190626006820a830700340e54181801a070a0bfc00d038105ae00681b082bb00340d3414d801a063a0a5c00d031105260068182828f00340c0413d801a05fa071c00d02d50366006815c81af003406c40cf801a262a03ac00d00e901ce0068072805b003401640a18dee1fda030c31f0fe21bfa02ac5232bd1010e29082a8806b0cfca9b40338eba50ba014c80b1e91009e9bb813a80430b9c69c4019811a51bc9c3400d8b1e16041d18027004200cc1208239045e006400680d70d0100360a4814708a2028401a8b2f15f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19742ae817f064e1bfc40886a3027918163d4800b2b66030c44b89350c091fc6320887c8fdb558498147eb80160e7c2b747c9903a58e4a3c47b586e21da440c47b188fa515a3d6c24b05be47a23bbc35f0eda0bbc071867702c650f238dc69f09e91a7633b87fa8cb31dc43bb462f87a6106ca8344098a8a10222eec81b2ad1172e1ae811c8b8b150c0a4812889cf4f8c9f3445587a6201c40286890e6e1a721d1ccbf0e6e00da105c3611036019c10581470c6a0b2a18ac5dd11dd0aae40482dc854716bc2d688ac8163151429387d10216206c9bb93d50eb61c7439183a30582141424180b111dd04b61cc839d0a1611b42e2934a81cf1944596400b93a2039c3d4800b0a1a0e7c1ce87cd0a5e4bd418a859d13aa04b42e589f88017002c50a80e70f522744151812d13aa1f34155859c854728bc07387a90a5e274427380b913f20a8c22a812b14e6149c29f85ef083621f49078ab11e360f4c317955e8c0b0e641cf850909191776023939923fa22b2151ca070a5e1f3428582a289cf27e44e884e706c25132273c0e70f5214bc3e6839f073a177497a831509ad11561cc839f0a12181423940e78046039c50d42c38ee2115498340e78586289c15580e682bb150498383710ee20d8408590b304aa4e2416b82930bca0894489944702b9116635187a081cf274416184e7145e19644e8852701ce0e2451a40e781ce27e222ac4590979039e32c89d10f5a28d422a871b0a62039a22ac2d905c627cc3b8837108aa4e248e089d48f5b1eb451a871b0a6227443d8833f0f6a1f2453e838106c20e641cf88f911fe24cc496855508da29bca26934114e51f2640e905f26ee1cdc38089168f6b04ac4e847b18256298a3d6c2e913dd19660058a1489cf1ea4273812b026a29fc53485db14e511561bb877129c1102640a88190d4e2112161c9d10016008c1618a350cb21eb42048b5515322c1a204c7cb0a1a1024580859d08a9102654c850d0f960e7c1ce812b081229a23d6cb6115322c3a32cca2f0cb21ea60118a1a8cb3139c3d4856d0cb204ac9e58a7c8adb11b42b647a989ce04ac53787a3a9a619046584659825629e22cec39f073a1026084853125e90b0e161840910362cec32c859c8f3b1234370c0b911dd19661b08b5100462db42988399073e142423989531266123405c944c88130b0c29380230b4610245b68b3b15c22d442848f0d158e0d1c32c8135162519660118b6d259616760958a8488134ddc38082c300460e641cf84090b3a2d5459f8b250a12122c786893925a62ad22ced3770f3a4f52204d37727aa16d4160813516010b0e20480230586206c5b68b7708da2d442858399073e0e742ce843f0c8222b4380848b12c215522cec9290b390b0e204842506c2149c01193d526ee190438082c30dc21964ab4879d14f22d5429886da8cb31094370802307320e7c1ce8b6d16a22ddc245846d0cb224da3cec5b505811026212802307320e7c1ce930d297e051c41686410b1e1b84380879d091624dc495843f08122d543cd8b6c8f3b2cfc3cd8b50881311a4204875b16c910263cd8b1b098610223cdc6a300cd1e662aa891d12a9139e29884e68e7b0d143cb473b9ef212ac25891688dc3008c2ee8b430a222caa2eec5090a162c7a2e5c50d09ad139e084839d073e1f2c28688f112a625b2219c52d07320e7c284847309e21c6c4a987851b21002e0118a1b13a2002c155c509141d002e0118a1b07360e7c00587370555002e0118a1b07360e7c00582ab9a7624fc4aa8fe48017008c50d852d001628bc0118a1b09ce283a151c73b01cf04ac4ea400b801627cc0118a1b0a5a0e7c1cd85cb0936039415589d5025a1bdc4fc400b88661f2c0118a1b0a5a0e7c1ce82a30bba1cf43e58023143615d4007800b073e15c41ce811f01ce04b4447855125ea27e44cf8953062a1bdc3a891af0f0a1f822e5c0230b96286a2eec0230bba286a219c7cb0046286c2968399073e0e6c370874d144e27cc507843313de0d6417d879901b60ccc49e8933091a122c05c870124b51e6612a802314360b441b789d50e770e7c1ce873a8e7b275439dc10925e91c6e1cf839d0aa22a3c4a88317062a248a37bc50d068a2a3a36fc50d13fa240a36dc399073e0e747ab8f5325e9183eaaf8ab08bbb0e6c1cf852d19a1172e49f89550aa1167e2a2800c871f15141c7458f91de011c75283c70b6e22b22afc7b30f721fda27cc2fb09f113c61cf839b1a7647cc31444e78a120d842938399073e11cc4a989332b0e123225ac81f240511560968a78879702e447140238272008c4fc404386b61602011c4b513fe1bdc0218a070046288c1e595d7145d0f2e1e585db141d11161f584548047008c36d43c5931e557a011c11f0226008c30784e706860e0c47b83eb0e3628d2011c44507961e0435e85f50ac6008c1cc839b078a45ac8a185d91299008e20d85630abe12d41cc80232592455c2d685dd0c3d008e2b1855f096a008c9998fa72751139e1a184450566524a1e5ca270086281c28e839f073604cc4ea83cb146a13f42cf89f30982285429a858e879704dc4e8813313aa010c50383eb08aa28bc47b83ca888b010c50343cb905e3c34aaf89e2845320bc78640438452288c02183cb105214f43538f9288670e641cf886d0e2e4a02021c1330452288c5078a35088a) (ReplayFast.packedGroup 6 0x2de249cc34109ad24de1bb85490c4524c607582a185420042495c527124f206c2b641c38eaa070a05ac0b52a991be637c80b50905249633b866500e5247638081c129361e3a48dc52f0205229e2d088a6922f0d2408b490b8afa43220acc7c1009205643e34907931e0e0a453c8a726d1240e962899a905720ac9e248e58fa6106c076854524ba1412447c853111d231e2fb82eb0f2522f60da9592840307ec100833a91572f9c6a38c728b8f22ac2e348bb8c361efa45cc7d52451229e4bc88a6800f001c5a5484f800e213a2e3c0070b8d116e003845a916f001c9214705800e1c12455c0072b8505e600381788023001c0084857800e215a423c007108d023e003808e914f001c4a2488f800e251a2bbc0070aed2216003895e90a7001c429484d800e21323a7c0070e9d1866262861890ef1f540e5483d869e50a241bc371102320a4a3c480ba2e244748a247eb898a4d0a26dd1af0f96587426d92728fd30d141be88f90f96351c32881d11ad6136e26d826a8f53137424643cb879654621d9d44307651d461a581108e77143c670456b904615aa38cc255218918be32080188c5b1c04370827c831f15140c746239036329c0c746218a4617aa307c46f29f5063e40a8755031d176e47c8a108207469498140b38166040a2ced02523de11ca081c0630205164eafc89528b070d44a9b457585c60e122b6c75b05a915ae82f86a70eaa1d6c0b582bd0c221b920b1c163053113c602b8095097722548d78433800e0d4428d9519022e4eac052803926990ac63e681092356469c15888ea880b01dc98e439f868a3ec444d8796873b001c1a4838311f2225428d8e510bfe3caca8c862d00f2570c2e3439b880a48921ccccb5269504b628c8a492b2e50da011c8a113824df4aca873701b61642005c3451365001e003812d144d001e003856b06ee04b42c987a900460e642048737073a14b40058b0f16021dc4572839b1a6e2b3c16f89a487371ea41ce852d0b26002c58083990ad604b400380230736211439d82a480171ea41ce852d142a002c3d480230ad60e640968593000e0ddc204839f0bb61dc4219855512ba218c5088ae68867008c2b58399025a164c003837708121dc400587a90a1e1cdc1cf85830bb60d0c5738ad505c634dc9cd88e90d8a188a1cfc399145d0e761cc800b0f52143c083839f073a15d497a43998ad6001cae98a23141e1d441cc87a900161fac21984bb140e11b42aa895d10c628442b644bb800e15ac2a487d3021a148c20d8505142a12ec25682a48977001c25d856b0fa6148c0038549021a106c282847d05e219d47c489ee8733002c3d4850f073e13c42a8839d020e4bd418b895d10c60e0c380800b0f52143c1cf839909e215444a989330916164c57f44f18e0215ac003859300161ea42878399073e14b42788b012ba62c2c2ce8af915fe1fac2458acf126607044a9862f0aaa11b457e44f189e21ea4296860f0adb15b450a460f80160d0c380856b000e1ea43cb82e311f623fc42e892d0f1e155439b8f79103a1fa43f387a910fa2c7c2368b468adb27cc7dc800689e3002c3d48701000e15ac2a4850f07320e7c3f5848b127224cc431895314221c644f789f303824c1a096c56b0ada001c0968b69103620dc9128750825b164c3d48877111e1cdc307812d15fe13c4580460f8f522b9c2788aea825b002c1a1883d111e1cdc2b687a907020b6c09684f115aa2d3c40d860f0fe62d1a307c83d0f52223c39b800b068615b41c082db025a13c45a7860f0f52223c39b812d09e2206c3108f0d163d18863d4846d101504b6442883d0f0220443d48b6115b6206c3108f5d0fe6148c3208b57025a2c92442c8850f5120f63d48885107a002a447c56d000e002c3d4850f020e0e7c1ce8f79103620dc3e592f50b261ea42969225160121de3d48877110b14b450a4877801615b400394e7106e20f63e587a90a1e041c1cf839d25e920de00585932bfa2c3a3ccc89312a226bc79594d70aa51d462c989f88adb164c4fc8a0f0f52002c287800711fe24b438c8b69103628bc47c91af06a21f8c32089970e022254411875d285e56cc4f78a230aaa54542b6894908de0bc450389e313fe184c0b194108e331ea400591b914291b6e1b88771081118163d880728b3b1ea41cc839b0bea11bc3cc83fc800f001c4ea4593800e04c44ea400780161ea428780070b3a15d63e58a2e8ad7204451a4007800e047c2b5457186e254b22b5c8110016044c0118836800f001c3d48531023e2044005850f0226008c1cd859d0db63e647b784010276134454c8a34801f0d7c78683bf223a16ec3fa400780161ea4287859d062e14c42a88953112a04544998951127620f43ec88110aea0e7c2b8839b0c0a164c69d8751133226544c880072b662d445a68dab15cd001e00587a90a1e15d41cc800f000e0e7c2b580c90e32122a302c81100161ea4287839b16ca18145ad881b283a3d7436d8f6f1f3210044d0483d80161ea428787810b3a047c40881130046132c7cc88378276208451a4811873e0e743d4800b0a5e143c3e6810725e9202e3d4852d1015203e1608cc105e1202e00587a90a1e0e7c1cd88bd1a7513ce3af939d09e6097408292d10d461a7c09e94c500e5097612e941a8c0b2cfc3028ada8fe71f44a0e8f5d06b61c9427584e90cd2)) (q (ReplayFast.packedGroup 6 0x46ac090895510ba036c2b6854b1842310496e8291089a0c2c35f876702350a46477852712ce033406583e1080a0a423b3c919260a391235fc7370eda1d9c3c789250d7d15b640d856c947f13dc09d4a1b84722efa44dccd91136286c4ff452186ee148250dcd471962193c5f149ff98ba2fac4d9c7e5172d226e5f78c610fca2e6a0b2c16511360d1450d489b8256059444d8a5917351b5e11c8bd48a431a9cab58520834b30dc621894f17bd05960b2889b19de3114621852f247e04ac2a986891716254c1a88895235e4f9c08a87e1082630e424393f482cb059444d93cb00661a240958c3718862e2c61f83511365059644d8cef1f7205944ff8c4482cb3ee444d89a7054a152c1bb8409095606940b28c36834b3d2435386d724550596621812b1716173c5ef837701e23ee442289d302ca069244dc89b148e28fc0958c0914aa2e1252dcb9d18c634e45f8489b948e28fc44d812b14b22e745c7852f0a16154c6be895d172e218c07c955f170529661a18a1b9a160e0a44dcfb9025628fc5238a1b149e29545cc8b8311362e2252ac50f14a70d0ca9b4a4f945e318a50dcfb90256291c51f8a1b173a2e645c78b890e86142c6cb4a1b847e143c07b8a4b186614bc50d4a4b9a162842523ca3f14963ee409582bd148e0d0c6858a4e94a32f843f28c46949f557c1c08bdd05c62fb2525cfb902560af4523834313e202e43bb844d1a160e02523cb8919e22e6251fcbf7148e28fc61b8c4517be142c297855312a622549c38a42948f28fc52340f9905a03e2523cc37188a142c6be823f187d28fe51f8bf6948b16dc340477786ee03c40b08fb9057a08e418783b528020a743bb87e71ef128feae98c37187e28fc5ef827b148704ac5c54a3f86ee0af42a182a51f7250e46108a3f089a0c2c11c8fd9178928fe1bb80f11f720af40b081a584722f1418781a4947b04ac66c4a3b8c0e300a51cd55717b128d65ec9387170928be5f88a2d8fca2e72513d1731739260e4c18b8e9447286c2ba91731731286e8b98b88943317d47054a1586b61ca43fa4a0f8ca61b2a503c2390d9b1b342fb8bc4940b194c4c2489b85c64d7c44d929c835b0f4c0d646d787a61b5c20749ff9b2e27f66108743188127e65f6935f17b927dea608bda93e7371c3278dc8935b54543938072902709c447741718d5a4e5c157404582e2011447742a3aa160a8a182d2b906090a1e7868387050e23ba368c50b135918ee34985d08c3f0f4c975863a85470a8c30f463b87a614fca4c8421238e18ea354c97d0d5206a440986248bb318d42ec86d10d7527be80d9179221a45940d49200810302045ac8206917b30645cb8c2d0f5a31a22b0c7d30ac11dce28585091c6903de6458c051afa320a078d2e301e2171421180f68b631504983440b881e102c2d8927a89670f4c97582c309651dae1e9853f081e529ca8593628ce72f445df86d317ad06be23e81ae87b70f6c03442c38a7e1084230845f238e12f416187730c7512ce29f8461238e4aac25e442187a643aa0d6c53f08c2117c2598421035906be3b58672835b178495141a5800606b47fc81a521fd06b60d78df4835306a445e9001035a441a4f6cc69190a3064afb8b9693d346ac4a890e6832f24648c18197277e53524f1c52529a647f4907463b8c761aea4f0cba31afa2ed24eec52f1775276e286850b1ba1275638d82ef00e61a8c2d3480f86960d246654789986631bc3c48b9c8adb4f3419380670eba329c407856c93a725cc7bc876705e126b62368d7c8f4b1e944e3496f8e4a26b44b749d18a824f124e7c357239526b6acc9258935351ec17849a5924a3d721e0c3bf0b760f0226ec4dd08e5268629182ae933f1c3472849998a5e3d8caff47db8fb63fb24cac54110364e7232cc5410cb126464168f0c8bdb208c5b442bd90362da207cc22d0a7e29d46538a8909d61c7415e81a30ec218241ef85ed097a018c11d80f9032d263e8d3898ba9724eca23fc10f08fd117620d845d246a0bc234ec35f0e461a724c1c50f22e525e69d291fd040d25b619f924e92d7471c25e42c38a820b0a155c52706ba070435988ad124a0aac3d849678a82046c23387670eda108449282ae889b259c226896a81e703ec079802c92d730bc1748c0a92cf113461047578a4e1d843ab82d492c72544a40895c8b4b0bec2d2447189d64cd2226c47108990a16197828492c3095416b495f8cf2199c03948bd917a06a24adc72512251e562278f1b08a5184e1ae926b0781052680b83f51ada44f207bc0f7029201dc040460d8c1a184c03947578eae1e5442c45a1a38e168242cc92511591ba60f082068db311f437f467d88c2170698284e68b4312f439b8f8c8aff005436c408f8afe023a0b5d51502d61d843528b3c82d705ac15e86110b81023e8d3937d2356155c67b961d0cfa1ba42d0924d011d1cc670c8e1110da3782354d183277e2d9a263c6a9098d1c3e387871718d515de42c85768577060476940af803e004c06a4025804a02bc15d42878a4e042c1aa87d1072e4ee49bb85b50cca07f487480a1050e1cc24a6c7230e3a1ebc0d186e49123064c44849478cc605324a2c27b17cd07fe0ff829e8eab18dc23141b188361bd40d844f58d4e51e482f875b09ea0c743aa817f027a58ea4a1cca702fd153e28583ab0a9e3544221493d8686) (q (ReplayFast.packedGroup 6 0x8fc5f8457599062ed462786a10bb630b41718575190a1afe71b8c688d43101464345db875a25f22bacc8305c614c41d68a8f067a0e7e21080aa8557142c008846902ca0aac2ba85210bb614bc2028fb918a2314c1cf8c228bb73234645812b1f722e7461985bd0bb515d6155801108d20594ae9857518a231540958fb9171a32ac61145758556142c0b284052ba604ac7dc84212932293c35086a506be19c415787fb183e1c043c442ab802211b40b28fb9185a15d464282ab025623e42de8b968aeb3ee46168c8302ca04ac4ff8b970aea27c447b80b9234e4d7c6438777117919f640e871b06b612dc07184eb0fea19a409e82ef28ad184e2878343151d12e6298927682cb30dc008816508d230d2160d34f17bd05960b28cef097200442cc82c08b77130c2d3c75d006d168626183d32961166635394988adb152c7c685d10ada07e22b8c53f12d515b634480db0e6e19f2055c1f901b602aa276d5151eba168c334813d09da068ca1f44e387a614fc8d591a70242036ca4c91c70d1253ac25e44b9880a31120b2c165186d12de1ad80e30fed0596008816508d2142c6228c35080b52641d7c6890ba105960b28405058200421d6c1f901b612ca160cc3708da30fa0b2c011186e11b4ae98c3e815714fc1e99499238e0b7425e40358e460b02008c1650922004405583af006a276c1d6443f8c9e58721d6cc0718122e8c297923f1b2e21942a9895112a625748d591af10c6048402b808e806b0ebc0558011087e12dc25c853117f630242858553247e365c4a8895d0d121cdc8d588630242036c1d6803517e50eb629395151a7e557c1d68bd8897312e425b83af087e14c405580110a962fec602850b1332154c91f8d9717e625444ae86890e6e46ac431812101b6138c11f8a3889c7210caaf937727aa2f6439083ac897302ac0088c08896f059496e443f815605945d143af81562fda1d6cb3d12490b0e886820d84864d620b5c3af075a223a062c3d325d60b0a055c01102ca02ac106952f018a14c46e5855312a225748d588630242557c06d843f191a2fbc91f8d7d0d12321401a8ddf293230745cd861302d510fe06285310aa62574431955f0a9610fc25b8bf1006a27dc09d44b78a9611c656b813a887f14c42a989512356048406d895d10c6557c1ff8471087e318a238c53f0a62154c4a891ab0242036c6be85a1006a377c1ef8c19172e54543928858887f154c4ae88632abe0ffc4a989331252289c92785270eae0cfc25c88ef18de307c62a80b9075634fc24686412a8d03160628bba841b54bc1064413847e3212106c01101560594106843f0825110619f8cc2887f14c42a989512356048406d895d10c6557c2a5823f17e214fc91f8d970b421a2439b85c0882700440558165041a14c42a98951234e257443180f7146e19cc298855312ba218caaf823907ff2fac6be8bf0841b2eb45dd850b018b14bc6be8553176a2574431955f047e2e82055c01102ca346461b89f5188a2ea428587cd247e365c084855310ca1a2434a869712a2254c4ab8097012a52648d58929123e11849f38c3502420f2420988f101561bb461c83ab087e11041ff83fd006216644474011841a031400884711b963182238c20d0022031428584710a62142c2a989512356048406d84b71b9630c448a896d183912de298850b0aa625744318dcb2abe2fbc7ce86d688e3004406285310aa62574431820d08e2557c11f922517dd11c62a9895d10c6152c422897d0556489461842aba44a0e141718c88841b0834062853100220aac4c18c572ace14244b68c1085570834062801118be0aac51b8bc904720f86aaf8be2855714c447f892d08e6315a148c0a5109d08360b2854b04de004406285310a16154c4ae88632abe083440d83e10ada1d6c35682cb1bbe2e0a106c5310a16154c4ae88632abe25448d5812101b608345f695ff070a2f6c16c82e30ae22f72106c50b0a62154c4a891ab0242036c2a0854b06be0a444be93070ee21acc25984d1096e11c423e820d124a1fec2dd8a4c8523154c4ae886314460a44226838485230aac14840c582ca2eb40088165018a138c9e58bb71772152c36d8ba705c638dc5d744e397722ed4151c64f196103160088165018a0a8a202c54b04df1a9c38d881d0a82169c137964085472e8408dcd0b2abd03160088165018a26542aa895d10c62edc51b8239173d03162b68d0b174e15d45db401197ee046c67781650a96004436d94dd175214c42a9895112a646ac8d7812101b624543988c43187e1d446064011823633bc151853110ca154c04b809512a246ac0908c37018a08fc00840c58a620692008ccef03d6036c298855312a646bc499892913ea310c6108c3f0976037432787510fba30e43868c410eba12e461a83ab0a9e10fc271848d007203144438010854705945d4411b8236537461f82a302ca10145d442a382ca046c5d48541260e1acc1b894dd0ee225f44ca854b286207e406d84b309a212dc23e813b124a163c1518a4d22de385450c8e16823715040b2854b02361a9c40e871b28f2417c137c7a1063a09bc09d411b82ca046c5d48c3f080b14c461b8bdf2696194c4ab885f141e1b3c3449499186a17d462083e19036019a08dc165286230fc5d485310aa6255c42f811b0d1215b45038c4082372ea4298855312a2) (ReplayFast.packedGroup 6 0x67c21983a287630ec4284800f18ad0ec60088131001e2eb43a9800f18ba1b4c4e3892d01890eb609a8cd8874704d45c74391826a336a062c5310aa1003e062846d08d200443a983911532003c2d38e2e801f0e443a980c508da003c0088c85026214bc23684690746346c2618455138216f42cc43a388da142c25c85bd1b4d0e463a980c508da003c0088c85026204d42368bb508da14c46418b9706a20e1e2ce8c68818b004409a8011070e2a640628753094e003c09884c30a160e444ee8552872325444a991a7235e0e8c3ab4387802204d40078753002208f412080c5026215544a98957112a46bc42f84210aea0f3436785f71a5a4d3c68240c58a1614c42a989512356129c09080db018a130cac440c58a62142c2a989512356048406d8753094e0f9c0088491048203141e99499075a53648b28571221a53b41c883870d5243041d840c58a62142c2a989512356048406d80c4894f004425385d70022003c2538245180e04d428585310aa6254c8d78a3b1709175e0988ba2894f1d4c00884a71532003c09a855512a646bc44a85d7173a4e1c646942d047a27ca2ebc55512a646bc2858d7d047a0ffa25ec3510979129e00882450ec2176c31380110bae04c4007850b0aaa254c44a86730a8227ec5bd8689047a04d42538421079a10b2253c36b0a8220540fc80db072245dc86084a713dd19ce2aa8951234e176c31380110bae0e4433947618bb6189c00885d712fa15544a88391234e19ce8929179203606d43394757993e34bc3038d2a8bb7090400845a18bca51a22baccf9191e181c67a44bd869632521ffcbeb269e32121fec64f0ca62fba1e6c64f0ca6341a0b2c3910c4903e638e8072801f0044122800e806f13448bb400f806e176c008800f01f220c40988555026a059429f8953112a25448d58bbb18de2e7429893872b6604845f88c1f01b654542d189a509d60f7c3b084bc82cb04d441881310aaa254c44a89510a1605946be8b9718d22ed49c395b30d4a0ffc60c83df2a2a26920b2c1350aaa254c44a823d1469003e01b85db002204d401b854b09a2142c007852f0aa2254400881310a7e3e342e887370d1208f42ba86a526c212b4273400f81f200dc007846908da38ba007c011026a003a07bcc55075631ba007c0370a96134407c80f70aaa254c44a850b18aa2e746048c6f270e0ffc1d5800f22a903de07c8c870aaa255c48f8953112a00dc2a584d1002204c407c850b18aa03dc5dd8b9d181231bc2fa853103f20e64ad983ff07560ff406d8c1f079251241e093f325720f348a7403782ca16840b284c301f200da0b2c1650ea7091400846a5a34e46ac29f93df2b2a4df427d8ccc8baf0e5c0084165802205942eb852f0262142c2a9895109c627822ebc46d0a5e04c4285855112a2138c5da4599826a326a2bac50b0a5e154c4a98895084235f467e83991925108668193871935059600880f902ca142c0988355073e2eea1f0c46d190d059607c80110262142c1d68bba81f300442a58a99104203e42688fdd0bb645da07cc01108420e22055cb99190609ec5f64027972231a413d8be4802300440b280f9004e31846ec8d6f175900d61a083451b59004609580f9006a05940558010828f0b841218bc88157318c2978b8f132608fc1f040358022152c290813a8023059407c8b8f002216645d6401181f2059462e802718c20e6c631801102e20f4c2a591c70bae21142ba4027804e02ac416803526ee051c38e87230d4a069a01ac0270156059407c93cb006a13b641684ec890b00c424242cb8a5a0b2a07cc42501f10c1698d83048e6312a415246ed903a275236bc81b12850a161ab82848c471514311461990721862281c37b0a05175e26185d68d430cfc40744f5903a13d22e9c81b0fe515b6411879a84bb1d6412e44f3903a13ca2aec36d0ec506ae1b681aa880b206c2ae42c99a1a0b22109c34104250b2e28485d284df051c165403598c6315c6088b8f0a5e11cc0618752804f02ac07c8011004e169c0b840278156152c40d8035057a009a055c54b0156101413780f918c62eb4a7c856c880b02ac07c81652ba6101230fc5091271101662f8c6302563ee45c78cab184902ae00880f9015605c6623846f18b902ae07c81650a9605c45d680ab04de318ca7c8404815716645c7852706c2315c28483ad0155166629882ab8a1e2c720b8c0f902e2574c631812b080a143c5c7417182ca03e462f8bfb18ba04ac7dc8b8f184a27c450880b911ee469c3698c6302e230443d68c5681f300440b2859901f20aac234850b175635bc62942ab82ca03e415580110b32176c2858469105a13b45d58c0f0c2f0cfc96540f98b320aac00881650c2e03e42348c530d3208fc5f040f988d203e4528812b1719185e2cc80110bb711b42348c4e8b33166415545a7898600da2ccc4c30b42169c01bd4990c3e178401b457593a63de41bb83d3054a12ac20786170ed505c61e994990d660ed4210877702e20abc522840c8557142c008846d08d2059415585750b3231445d585310bb6314c1a2859d1891176e5d5854b04de15b462a459980220594234846d0a160aac2ba85db0b3210146468bbb19160d14298859d18dd176e008816508d211b428582ab0aea10142a5826f02ca2eec64585db0d420bb41218bd68d4314c454745db8682)))) (q (q (ReplayFast.packedGroup 6 0x4b62bf8c85191a310c5cd8537068604b4081808d180e08ac5f7457f8a2e15fc622864d190d15fe29b86c70c9e15fc4fa8b8b0c0e0d4479389af2c8e02248d595952866037442746c78a6e145c3e58109187e2e5c1a285cf025a520c3f08beb0d5210c411c8e3924ea172447b86c718d115fe28b8345290610fa0f6cc5d18c230dc6318b8f184a2eb428d81ed06a214dc5f184f7820608ac5fd42bba7aa19a427b85270e360d8408587d306e20cdc15d857e90b3184403945999ef216643bd483185b224723b5c50d2c390cde40e871b096e15e419b42878ed62084143426b867e23a43c786c504d51da61b8881928260b5a09ec769030204f450a43378d460cda39ec25502c20d5c39e402b904600aa3cdc2fb04aa04343cd8cfb03c2522438f82308f1314bc4498895113a469c4a989bb276656e42a9471985f61c6237dd2d110aa168448a459992e61a7ca478f7906ee04343e986f30df62a2419d878903d10476138811c8aff0cdc351825b027a22e42bf81e8805709541b8875f00560bec76984c90b3119761ad87251eba0bec12a86690cba55240a688ba905722944e39576902f557c6dc480f86821ffe2368cc28f930d84293881d0d4e1f248fc905f0de604f42f384608fe70dc43ce47dd85f2543a15dc71b103a0aec33491f88f6f11b4927479d86be0954a4586aa8f37043467d82fb02c251623ccc35728411e2600e82a4802b005400988128edb1dbc56c476b90424ddc39493d502160d4c859863908661b5419b476786a6040452b825505ee0904ace4763882e05aa0fdc1fb166d1d8617884608eaf1ee43db8fe2880b0d5c3e9881b0e4a3d74653866508091d4e40e8a890e363de44b985e101c51aae12a837105f21aaa39ed1af112a532a0b0c7d306ae50840ef8161046e0a92355d11501c61dbc0c692268ce70dc469b45db84aa0dbc0868a8703be0d5ca4585da885f10bc3ce4279867e054435a831904f119b61e483328cb34accaf780d489f31c9427c45bf8b7e1c94aa4461b909a21ea2edc2fb0e4a5224acc814d046e4e222ccc7c505a20b3c30d860928d105c63a08f8c801f023ca7c85990bb605c40478673186e003c3368b8f02562eb4298855312ba218caaf86588cdb16642ed8171011e19cc61b800f068619b458a8c5f19862eb47dc8a4b184919b62ed85990ce6003c2a5921e8b33023c63194f9011e19cc61b800f0b320d0432cc22b17c516660478673274e30da0f6d623068a520c15881ed2859153e2868d46898f0d0419f8d8c879b0d041a18cac82e3023c00783cd02e111a641885a2875b30441c8d5b318ad08b625884a90f79023e047800f025608b4234846d0456176c1c88c4f0de2321ca4c88930a5e34ca116c08f001e04ac09885db045608b435c956c845b142c11683ad098e154c2978a2c898f254c4ae889510c61d5a1d6cb8314a62fc2116cc4517162f7c61f852f0731086e9c38bde811f08b400793c9045a086c0478bb50ce62ea40078bb704562e841a0881701da1ae4a4c8ba70e6e2eac171887e843708b4047800f098e2edc3398ba90cb22e9c17189d1103a2ee410d939b0cae2e82116c08f001e19cc11a8bb508da2ea45dd852f0a16154c4ae88632abe06961158ba0811f023c1168673072214c4285800f0aa6255c4ae885f10c61aac0d28b15045e0eb4aaf8bed146e2ef21d6cc41187e2f7c1d68bc488ab1d4c5c141a58a1614c42a9895d10c6254c8d781a507fe557c21f8bee87472e0c5ee8bdb0f5a2f921c8c00f08d211b41e68c4e845b023c00789d1103a131c32c83910a62142c10d822d08d216641d1885b269d08b62858553034a2574431822d129e0d046448797186108b65f78bed0e7a2f7210dc22d001d06765f693871731023e33985db0a62003c0478c45190e4d2c4ae88632abe08ac5f8408f8bb619b44a891a727661a24047846908da5264627408f8bb619b44a891a726fa1cdc9d98689235650ccaca80db12ba218c4ab885f0ce614c400782090d56023c0ce821b0ec2194caaf89f518420374a4c8c39186a11542a7476197be2f7492683848437086c21087610ca6557c5e29499164e30d23b0cbdf177a28745ed4757a70e1d4eaaf8b8a833b25744318beb2abe30fa047c6ab0bb619b44a891a726fa25744318673001e152c04792dd033a27e4aaf89fc8de32fac9c38b96811f19b44ae88630a62142c0d2955f011d1aae115800e8d533214b0e8c3e8ce708cc007466d8a62142c2a843a387462f822edc235001d023e298800f0922154c91f8d9710ca25444a9895d235646bc431959500ae08ac0d2808f17dd175e06190848b8356cc5f245998746314a2bad1a726fa1cdc9d986892356565406d85c10d4915c61b692968abb1574acf45078ca6129e0fa84558116213a219c52727aa104425b419da34e46ac1b087d102161ff4115959527664df442180db0d121cdc9ea937723b610440c8819d266e1bc2210c2fb266d0f3635c94988763217c89943ad8ca644ca1d1c6ab29310e7e1a8850b0f310e462a0882a806f14bc3ff880080234e1c046866c801f003c5fd800f076200dc283801107220e3c1d643918a1e0e440084037802204c40078bad00220ec40078c6315321d4c2a583a318c20d54410839f02e200da1d1c5310aa2254c8d7889527c2025c04a81f9001e00443a98c5d1406) (q (ReplayFast.packedGroup 6 0xde44e48863070628dc1a18b8086f34c540d6813317610a460998bba83730a440dc8a250a6e040c1a18b9905da2e020dcc29107ce28c45ce8c8b17ae0f641bc8a370bee022404288f711f223f48d588951186217c42581ad18f214d40918121012e001c433806f03720844364843923a906b625f81ac852330241e082910afd16ee11c822b01920d7c28f87f723f201f438086411792317c5fd82ed146e17dc47e88fb10be2174364878d0d121a4c39b872d18c5101e19f95f48523047c5128b850a32172493a8a4911ee02248d58290814308ac4178563080e11ac11c8627014245ba203c133078d02862fc80a0878f30d45c68c5517562fe41a183bf8a6e040a1bccc4514922e7216ac3110ae20c3a050c5f517a501f605080c90912147c1af91f90fee16d403e87eb077d01f611581330a3e0b54625835f23f21fdc11c807d098a52b203ec37900fa1ebc6a58b1686f330d45fc8bab18aa303c5e382e714490b765c58c3901863032050c0c909120d7c28f91f9040619943fb85b50e0208e41158133014214ec2b285bb06f20efc1e384bf0802101c52b84612a420b742c682d317ae2f145cf82d914490de61bc80e30b86189c2de807d11ee30d45e38a3718a1170ea8b83d50bb210322dec627099a01f41ef8bab0d4a31522ddcbf7180a2efc1e083850bee26fa1eccc8b05da2f5a1e0cbf7180a0bb45df4379862213dc52e85030e6a09861758c40814308ac11c835f0a3e47e40fe82030cca1fdc3e8830f06f216ec79c912520824364833900109ee43a4050846b006204fc03c804f1d4a2494037909b0b8621a4433884d24da001c0519299217e0984890810107b20f022ddc30f29b218947ef44f7a23e410421a91248913032409b835f0a3e207c8fc8203057e0c9c561861d01b214f411c8b7b124e0c3c24485bb052e1134187862509ee419c8839001224a2e045cf89d9178202fc05d8059012a11ac45b45bb817213de1878625178a2e045e98bc31422231442544898c4a2efa064c48918b631fc06484f717d2173c09a8b9489ef08f40644489827203220f6c9df041204cc0f68ba0832f2fc42e78b9c825b2f740ba8bbc819304b40648c4318fe065c63083f9026e2e6c1a18c610a3213f464483710a7a32141c188f911fa225442f811709ee10e411c8bd50bee0bb424486c889ef04dc5cd8343190a13f4644838311fa217c1b8853d04722f542fb82ed23aa12263448ab91031065e45c8c4318c2065c1fccbef07a71f941c0c1371735065e08f8c85188630c4630813717360d0c115838311ee46aca0f8c77032e20941e985bb279a4b84629831d065213dc636419798c204dc5cd851918860d0c1c188f9112a045405c8197183a0a0ead98c6c832f310c6188c8905c632146038c6104722f540cb830f050605d42fb846b2206314cac592cd29310a0e6218c3119120b8c6038bd5032e0c3c7ec40c981920a0c63d83f918b50a0e064812d050631741c084fd087b317c09b8b8f0a36267c62b443b814a116a1c0c87f07022f8c6a3851b026e2e3a1c0cc25068a04dc5c7851b2662531c91288f711f246ac44a941f022a316462b95f7133e12246088c5f104a16ec26083c122a90a0e09680c90506145c1c083f90d0a2faa1c0c4fd0a2e0d1409b83f919062e5c4248c1904aa0e0447c91af204a31a21c0c357068a0e0451b82d917a244540ad843a850704b406483f90d8e193c616843d0506320a21ec137172e145c1a2843d135e26e44dd91ab10c2218ca0f811507020da463980b905b230642019515135110f609b8b970a2e1aa4a638701244a209428b834511ee23e48d588950b7a507c08b8c73087a13043ae914d0f7a16ec4ce464f97d6173c300c137172d15fe0998ba288572e245cc941f104a4f3c5c943d3904a13043ae860085070b8c35f420f904a4f3a064c12d187a30fc09b8b8b113a30dc28b83510c0e26e44308115136e217c4da885d135e193c79380850112173c5ef89bb020e14f43e5822b17ee0a0c27e8c4107a610ac4438371235627d42fb86c90d1216c440c8c3b0e6e14d409081231246037c003820f08f6220c47980c904da1e2a1e9c4fd11763102141cc370c9e181c4d785cf17be26d44db885f0456047c46091ab1e4e3084a0f8c3b0afe3104478846b186a0f4c11c8c4118422fdc5e28197061e0b940ba85f721fa06e414186c891e3181c4db885f0c9e173c5ef88bba266221e11c8bc48aff30dc41284c10eba16ec9e68601186a0c741948c3925c213de23589792b89100e3ae8402825b04b427b813718fd13de09684f7026e30f227bc4f7025a0fe409b8c5a89ef04b409b8c7a825b04b46228c63173a321c2bf8c8c825b04b427b8c6118862e6c63f83430fca2fbc44388b982662ee2443c537020608ac60344f789ee30f461b8b8b0c0e173c4d78bdf110e22760998ba8910f469c11593b517ed13de1fc8c5b171e146c6a38be309ee21fe0998bac89ef0d1429b84f685232e8c4f281edab2a0a44a19412d825a07b462e46c782662ed20f6cc85172e173c5f58c3f13da4cc40f68c831e8631a20f6c357068a1c64a49412d825a07b40998c5a83db04b40f6813318fd07b60f6812d0d8e04cc5ca46c78afe04cc61e41ed825a04cc63d412d83da04b45da8ba916fe15fc5dc412d825a30b45c48c21186215fe32785190bfd) (ReplayFast.packedGroup 6 0x2404a8b83b3055e038c19781fe80ef2e541a1838311f22254ade8c16802b0284013813b0192149c2e5810b10860d7c62d87d105221904456827d002a032c1428729052a1c841038761065201dc1f1838a84fb22b4380822b0a4e172c05c8c7d187a305c19f82e9070623e446b8933144209f4615824906e2319c05793e90472144454b819b062231c43b882ce8523009c63d88430142032409d8c7d0372305c1328c6718b63134268846b0756202a132c5270b961514085835f076a099440686b3055e24940fe944284df17dc89582f9179d0996231846108460f5c13841b98192009c09d85270142172c61e8c7b18b60cfc1c188f911fa24cc42f88d5189a06e4105c6890d9217dc097c239179d02860138c3d18b62fa405080ed82561f945ca40a18192009c63d8c5b187a2fa4076812f176604ec9ea841104de18ac31a8c670a22149c2d18c1726ee1c040848653142e02c464087cd0a6e0994aaf88f711f223f48d591a71266217c050959528664ecc9be8c4d00ae1a3ca4c8c71092a1d1c06f848b0ec6248a097c3410ca6285c40d87e519022e540958383176623dc47c88fd0a6e46ac8d388c910be040c40288070246048460087370d12036c0508c4d293231c4a2d80df084208bc60b84a7179d03b60138c3d18f62fa462d8653019231f43f28b9502562eccaaf88f711fa46ac8d3885f11aa313407693d526ee16d434086350c6e54246389315283e32040c18c2a81db009c63e8c7b18b62fa43298c3d0fca2e540958bb32abe23f442f88d5189a23e449980c9108603b42a288ef025e1b2c344846108c606e41eb84231026305a0dcc0b9293231c46338511152d04be0138c7b18b62fa43298c7d2abe23e44648c0127a610d421b80c90fca2e5447780b911fa217c46a8c4d126623dc8d58c672baa31c425980db0f520482076cbe9187a557c47d885d18fa03b439b822f179e517c2fb879081433004329846b0d9e17e403ec22f179d009e09c8026808709ec5f84027819201f40138c3f17d6317409b89b2804f02840138bdf186e2fdc13d81371715009e050802717c62fec0218c4b182206e463184fd184a0b6c94e88f711f246ac44a812f07222e3a097c4fd184a20bc09793d5175a1044105941f18b106e60e8834102061a4caaf85370a6623dc5d68c5909c23ee461240438142009c5fd8be318be04dc5c783412abe23dc0218c6311f6217447c88952356207c0998bad0cb606e461292db0b021cdc1ad8c1121ee315a0dcc51f05c6507c62c84bf18ae311cad985f518221e4c1ad96448087469c0e8869309c24c549da8c2518b23ee45d640278142010c625829117b22f6c19f8137170606e427e8bdd05b60df447c88952b66009a148c043014204dc14884fd189604cc32d84c106f209ec5d18bfd17e62fd44a58bfe86f32e1c5c48b7f1bd62e4a148c13700860284417851f02661fac1e3846b0fca28bc0d68b850a6e2812021c0a105222fb45ec813717060d0c1c188f911fa225442f8379103e04cc5d0865b00862f8423585f511aa45e44ce88e6808712fc5f28be72b6626ac5ed804317b90de65c1834303730e0c47b91a717e24ed40dc406987ae01a2148c0a10a3e04dc148881f268604cc40f86530fca2e645bf955f11fa23ec42f885d11aa2e3425f8b91172626ac5c492db0b021cdc1ad90f7170d0a461a087e5145e2e140818537037304cc0d640a1814230dc5ef86530a3e06e4625882f181a04dc5c587eb186a11ac4a08c38837302840998ba9186e04dc25a8b8b17be194c9c3889910be224c8d38c41188a14dc403931511aa1a2461d94991869028605081b91896304409b8b8f052223e444a839083db0b6c5c440a1826604dc0dc882f03da1f945d08291014223dc5f891ab09fa4f3c5ee941f17cd07b6099813703721e045bf829111ee46ac0508b9d09fa10aa050c137052223dc8d381b9105e147c9d986890a761fac05084610aca0c7419084c12342577a0dcc137096a07b46318c5f079a0e0c47b91a7262a31648d581b902662eb4aca93b326fa036c34487370ac6139a0f6c133035a28bc14888f711f223f48d591a7112a217c0ce931506f20d0c0f643798a6e2e0c5c9865309c623545c641ed8a324e1c4258117007207b2148d5fd08a906e60dc83cd171e0e0c47c88950a76147c050835b075906e625a8133035a08bc28f8a2f0a6e14ec050831f063a0cf4190835b07060c4428188f7116a5614aef938f2a0506b65bf87e5174102863fb91f90b6a1a0431a875480fb0324115823900fa30fc5e880a11896306463482e7067e0df447c88952b661802050cc5d0142207c64386011806320c61f8bd1146e23dc8d3931511f222548d582ed143e29244258089010a1b1c06cd59528664df405280970e8624c2050cc5d026e0d7c28f87f70e022f4461f8c8305da2e5c1a1837d11f223ec44a885d109602e40508c87071a31cc29c8565097e17ec3c940a199060d7c28f91f901b20afc187832704060a5c45e407d826e08e411580c906be06e461b848900fa028444e8bc5105e31042fb8bf7188a1a4c28f93b51386271442e885f0d9206b43208c3b0ff61d04380878a837303240dc8c4b105e01f462b8b8f080e30420dcc239045603242dd881f03722f2462f8bfb18c60bb4512887e8373207c05081b905220de40998bb686f3))) (q (ReplayFast.packedGroup 6 0x2f642e7808b826e2e12044c08917be2fb49988f4317c902263e5834f0cae07446ca89f5175231046228109269e26bc4db91ab234e0ac447588cb2b2a50cc98a81f70152025c04a808b126100660998019186e2f8c5d6843d09fa3094044941f27963162044c4fd184a46ac47b81472539006609b8829011213f400c8bd9146a2e8c5c28bf50cae224c04691ab1fd6507c3808bff080613049e6875d0ada1a7c19387bd0db2216200cc137023213f409b801917422f7406c93cb17cd03661a2941f235623dc1be82e104862ef200cc657003227345bf8b8901b2507c9e58b9281b31f2c08480d90cae07441a288a12356229446491af10a223dc10995a10d6a465c128929d012e025404585a910a60b844588156811302245ec85cf17090226044811997be2e2c1a681d10cae0042044c5171b2a2fb44cf8be480eb01dc0998077002a01d40448c4317de0f4c6304089989613d409b8089186e131c6088b8f0486315c5e480ebab660b9c2b44089989602245d48ba117762dfc5d18ba503a20982044cc4b01122fdc5ec8b8517e600861218021177d0226625851f107202246068bdb170e00643208b5f129a0aa2044c51f0a0220e40448bdf171630ec28c9387112e24d43f58c39186a030c59940898a3e1404121833f01122e0c5de82e706fa23e444a85c081130744044820b02320b9c3e68bd68113074419f8109173a2e4c5c087cd0a6e0544173837d11f223fc5c888c90a2211ec35a81f10862248203ac077002a1af40448c61186e2f8c5fd8c5f175a20cc1a081d1021201d463187cd0a6e557c47b91ab234e0ac4475959528664c5440380a9012e1a24108846101d60b0c445892f08ed01d6419851f18be30dc38d8837184a0b8c1be88f72356507c62c86a720be3f843d08074811306e404481ad07f2310a0d6c51f106604dc0d681c517ee2f643f28b84838b0d6c8fc8641038a2f7c5c581d5869a074400841c586b647e43fb87210e52190412186d5038a00641a18bf117da2ef4176838d034e07fa0e2cb83173a2e645c0834105da0e340d38b92835b30345ed87e5170d02260dc81ad1886301c5158bb9191232340448380835b098c09b81ad03aa1134121827d04c611340e28bdf04162e2a0e2c263089a0cfc52d837d0a6e23e444a819d038a2e2415b8b80835b06b45d441d590660752130c7cd02310756131824303aa140c1308a5c83ab075413ecbf717b234e45c241d583aa082c5ef89df17e202245f6420b8692074469c80a102a22f120eac263062204245c58b83173a2e040ea929d02a2092447b90d9116a0c74b1641b9826e06e41058c4317de32245cd8d3905c620dc618420b906e1c6c32d851f026e20a4121830f04160d6c25b82bf0fee47e42c285790d460c9c73c86ed0e5a13342f3840d12ea55ea105cc0d17b62f0439a8d39170d06e609b81b918862fbc6448b9b05d234e20e2c1c504c61eb41d18d39187107fe61d8d3917cd07166108d3917b906e613188370616113409b824303722ea45d08d3916fd06e629e882916f606e418e881083731c6c28f8263105247e4b1686690daa39e4396865f0e6e0bbc5e28bc30c7e2f32097cfed08b501de03b80ed848a0052050c08d1fe64e1a03bc077046a005203bcc5b002a300403b8c7f187a365405040d985b6092c0e2929c80ef01dc61e8c5b002a20b407680d9185607fc416812f19021f340dc81d106820b6c1258119253a2e5447c94bf11ae18b2097c5dd0ba62e545068c1681b330f411f84f319021f34416865d17d2305c0e880d90233146404681191a7103b600a8077105a30f462d8bb301da30ac09781ff97d252ec56b8a89182e2e545198c66825f042441684f5190204bc0dccc1729823d743178b94825f0b6c12581d481db01dc62d8015187a11c4416865d17d2305c1a081d104862f3c17381511a724a745ca88f9261a23248ff407798b6005403b80a081d33ee46384077987a03b403b40d982562e5203bcbb300ee028611f8be881131464174890d2bfe29242e488f7011202148d591a701b101de61e80771b2a31fa03bcc3d00ee32045b894631a721f245ca407798fa557c47b91a70aea4c546384027a83e1a4c4154015804e005462d8077172a31ec050823d17d103264d58c70814309ec1198c0080ef04d400ac02718b631ec06480a1002a01dc0958c3d172a0d0c28c838311f22254a1b884b0112021409780b9187a2e541a1893719020e0c47c889511ee236c46691a7023e285c34994e518e23ee46158c6709c256cc05e8319182e1c944468bcf115e05d410c82b500ae0a840744077987a2ecc09d892b1902149c03b812f8456300203bc5370d3a28949da869302060b644e291a906260cfc46880db042a305c0b982a71a7e30ac332814d05a50056050802718b631ec0648015025630f45ca834318fa01dc64091a5262a31c41158fb92b9e300203bc37700ed00560138c5b002a032409d85270142172c9bb835f00be19dc75281ff19021c0405c86650c8230f45d98c7d0372305c25b8c670a2226f463883df0d4a23dc51b812e83ff060ca31898d09ed00560138c7b0142316c0648843002a04ac8b18077987a2e541a1851918fa0e0c47c88fd112a217ca1b884b017201dc3bb81ff087208e45e7945f0bee4754a4e88e883ff31f446a8c4d04160ed4086835f285e) (q (ReplayFast.packedGroup 6 0x39c4ac88750ca2134c65184db04f207d409181d30072001c0528883018d0a3608596310a4a0a32189c293002a0974123430b8a4a0322184c52501f50a4e60b8c3d000a31fc1218bcf000a08fc6c782e72b760dfa145c221051507a60f48363067505a6122816881ff019407f40ad815a4a5200fc2f704aa238cacc925901a222fc2c8801f25dd065629388ad055e0a4c3b78195121d026e02c861b01350bfe40d835f0fa20ddc2a48f790dae07841844005800a188400a413d903a04141ad8973027a1a8c2cc401183a20d1c00880a1286619540a98097012a223a166d48d08a2033c40a42c58a7e262a002c0052bae005215dc81d057500160028c7a855b14fc17f409f8a460b12002c0050262027a0a2c373021a151c924841b028a02d201ac03500e500160028be882e70c0412a830a800b2ecc04f8233059a00140b9809f002a30ac6408c010a4604d45ca834d055a11a463e42ad8d26074429b8109270646a467389c5055a41d2166c09f046605cc1669643182d05a61cb816882e7027c119809f02e60b3429b8c0103a21a4c8d4880701b6271445f88d12b8d0c2e1aa82410b7d0b360028c8082e7027c119809f06160014640853706ca04245ca8c01069a05a40e886932352201c67380db138a0924468821502e60e54166430b826a027a064c0fb289900165d98005013e0c2c00a8c2b18ce148ca0e8389019231f2185c00506b6095404f82f7026a33a412087670466449c2c892ef003e004c90e409f813e30f2002c30b14120012185ca09013e005429187d11992042c1b0944d051b151420d828d089d027e63d809f17d10bfe20d931f0a0a11f40e542c583260b0e2a39381060a1cba15bcfb90a8e492420d846301ea1cbc9059583241e0ee419c427f8a8e106c161846281df1f44291810d288e09541ad836f25c63ee407782c5241e4a542f9824684df0bec17f419386b634fc43740e98fe21ad206ac27f23b5027e0c980150a461f4404f80d5176604341b980e90a8654fc20d81458a0a12b439740e9802a03a41b985230fa202d62a380b481d33ee46408c710a8e14ccaaf8d432701035604f819301aa52f40748c01190230ac4b2962281d352f464082b7176614cc074409f802a097404f82a70029027e00a8523028a064c3e88bb30a920ddcaaf88fd10be027c05ac10d08364b8c28280b5238d027e2a4810d06b6148c3e890b3288e14141ad830d0a46507463e809f076a1a2440486b30382132c157826f2bb9051606a94bd03262e5460b8bb3028a30ac16d837d11f22254ade4145982e31c4a738c7d028a319a17fc72504aa05342ae42ef8a6e3922167c53f263e0b0e397830510f90afe291887d246a251a15bcc010206320215ac7210f610ac605e8930854f1504291841b27020ed4229923505e20bbc23e83350ac109fe0b981b684bb1514ac7425b8dba4b22118c6af00e5064e06a8aa68303198c33a818082bb1fdc8fc85b503050246439809081ab149c00a812b17d22ecc1a080d5190214dcaaf810311ee3004a6992352356469c331959526fa4ecc06d87370d124c7c04f8c7128b61d048ed8c7d0326097403940d586c204ac5d98be906825134293825918fa0354615879702ba23da108c675134105768d5941f18e203ee20d87330f2903561b88be906820d840958bb3289a042c63e955f11ee23f48d5885f01aa42cc11881e3102606441088c7101f60572108c5350242036ca8787dd12c20b641088bce84630d8408590b318fa513429394470a8a534c91a81830f2a190433187e70e6608c40c084cb0f6a09bca5540d598fa305c1b08be92abe23e446b944d0172149c3e880d518ce1c4c13f807c81ab0dc42a2920f2702011c12d80d485430744aaf94270d690a467238a251ba504661a08118808b0d84293936700890a16416865c827b207422c867c820b1c6c40e8337020a1dbc09e427d868a0b6c26d857284e71f9caa442618a3224f2129c16b091903ae1a180ea833315e42dc85ad033103e640d80f882c709541af876f0302038c0b1425183c252a2109c3712c1108462fb8ab883b30dc491393890b4220620bcc3510f96092c05d870904e61c5442882b503b205e2105c89f283d077e0ef931c81f3329c1af875b0c46249c193820b248e03e43fa420b89d6199449287ef0dae1bfa0ffc4150d1a19140ec8632828b11ec2b741438286051447541f796fe03945c441f186a20d3c5c141c586960d445c341b98d12124a0d6c3a12629061e176837e823304649ae41478d26124a08cd427253903b61ad82be81b3208c9ce40a997ea1d345ff408d97121d345c94089abee2ff200ac0ed002901de5f6874117cd01d65cc874117250126644874118ed00d61b6818705fe0534b02401985c230ba00ac015047e005411a8077002a01d43e587d90032012461b8be317f6318c01a81d1244a23dc47c8895235e04dc62b8b8f0a2657dc0838f2b2a3250b44cb88eb010602f424386490e0e21fc29b82b1124610641294049802a01dc03a8133011a006404488390a2e02a45ef8bf117420d14998961d298e1c0429d8137170601245f384c10a0213ac9b088930b563caa024cbe52bee2f6c08485371072145c3e594f508f62f7417d8619273e2f841d580490c8e10a4a6b892311263caa054c34f0cae07446ca813700222e2a044c089011b) (ReplayFast.packedGroup 6 0x323448d8c84814f02ac0958cb7014e2e5c5cd839b1739026e11f809a80931e046ac80491f19026e04d80ab801e02ac0958b8f17362e745c181ad172502ae08983811ab2065c631409b825632dc053838311ee54cc8d3868902810236046809b025604f405581db042a003c1338c5f19062e640fa8c74842b026c31080ab813604f4095837b02fe08540558c5e842b026c095837b02fe4b0410a8b99070623fc49691b918e90856153809a82ff04f4095835b06ee1c9415e881b29ce1fd44b9830d0c6a1a04971801724b252bc123413d8ba604f204dc02906f6152c04d817f042a21144b986891906322462f800b88da002a10ac00f147a04ac1288345042a2e3c5c98d73172d0856007879b06ee08e419692250bfe0a8c47b88ff18b230945e488cd11b624b429682e102ea154c36092e3042a036ca64432d801e31cc62e852d062509460078c61173632140fa8c7682ff026c1ab802906ee1f4c1bd810d0a9605fc42289731ef21784644825107660cbc9718a010e0208e41009385053109467dc89a704720dec1878c2f17a60b84a80417f871214343cd838b140217fc38086410a920ddc3e9841b25c6077c05a82510e5e118c228944509d61d2490583b7065a0bc40bf86fe87170ddc2868a010bfe1c0432080f1a88a03c21c4c12b1736085c1bb8033aa2a00cc07882f10cf20ef4228409b8052026c644850d1906351c5f6409b813604ac44d438198c21f945f7409b8256026c5cd850d172e351c5c1409b8136085c28782ab0a5a22aa1bcce3f1a8e36ba10bc2ab0a5a31da04dc0330eba54542a4837725c61acc35682f10e5e26b4254809b060618543e1409b86f6091a046c09b0a960dec10b8379070204ac046837c8703148c33d819286fb003c6318c79173a321c28581f588da14b48b9408d86f2085c09581f51732256c2ed800f171e02345cb850b006f11b4349803683eb14bc1a18103190614bc1a1810312b6176c0078c2d18e607d411c8bd086f308fc10b42618682550210bc21704c20bbc1af809f86f6152c04f426184c22e74a608c8a84c309841afcc630fca2fc2130c17d1915085e10b826106be04ac29792c1020633aa1afc35b0e4a0cdc095835e86df14bc5f18beb06c711b44c2435f8a5e2e3c5c18b9706ab11b4502433785862df2130c2170a5e0dec2a583430206027c0898da304c2317210bc217066e04ac5cc4337850a05f4a60800f17062e245c9834103ea090c5c0421786b6085c19a81b18a465514086854703610cd65f687e518bd0c6629181b12a89085e41685a31202143c1d7409b842e026c177c12b1739026e10b809b06860bbc0078c63191a31e42968111047e321a189c3430a1e09842ff8439249d0bbe10b809b191a0b2e287835706f6152c2a3841b27021cbc2f1823f10820b0c13f92b926361aec11c845109de078403589f11ca250844e780b90e024e2c1eb8401059602041878d3c85974c6c2d394b50f79085e04d821702562e6c1cd823f172d085e297809b0686040c10b8293047e003c297835718ba320c639839f234e3ed4616871912a646e2149c52f0a8e4e0434487a512d1085e29783430206104a04dc12b0136085c5c78b9b1b2a2e0a10bd53317061a24aaf88f7234e05064b48b9c813732dc04d8bef13ae2fc2053c09b2a661a241c188f7234e25a45f8409b8a1e047c0e887e52abe27c447b88f9119a2254a1b80390106029c04d86892a6631844eb8c628137085410b81410135029e08380a711d61f343e58c8c852316745fe428d8a96132c8bb415b8a5a2f0c613815b08f64ab4574423b84762f5a133c50f0a16335a127c92d1fc908663a68fb511ea47320fac2e104cd076e1bb840482b7056c1ab8297222a02e438082ca83a70d045f7417d905a05a629185a281cf092cb0d8456802314dc3e681d1068e4e1c44991ab234e23acaca8249049e093406d82d10e6e200434b8695002100f628d87cb2c4600f4af28ca0800f05a40038c3c818f0d2c3e5961881274ad4907407da44a23dc47c91ab024613c4090407b8a36351a003cc17000a31fc003823901ce56ec1c240078526001c173807d180231ec5f492252c2e23e2003c007052604ac63d8be9070a23e48d7886d12b23372003c293002a001c11c822f067e0e0c47c807b17d2024c63d96171801024e5f480930fd23002049c33f070623e46de8dd503a2534c32084da80f70cfc1c188f92c6601ecad78cb31972584c672407b80f60e1447c91af10da36c44ac87e9197101ee1c288f9235e587a003c07b000e039c11589050526390c1488d1e800f039c1498c7b17660054149807b01261494089833f070623e48d7886d11ee46ac3e58425000a042429494d3241e48d448592b5034e0bbc09081231aee36c446b88c90ca2001c26d4093867e0e0c47b91a7235623e43e596330a52024c7278d2919ca3574aca937d2766015c2e6839c8127024c68089591931024e19f838311f246bc436809312b236c2049c0c7196501ee1898293002a1f4c146833f070623e48d7886d112a23dc46681eb0f961094b1985291c863374a1689971e565464321864b0e1200e405d826d11d601ec0498873108e22140ed817d0d22086404b8d1e800f074c00340e785ce2f3a003c27903ea00e40038090818f0cfc3e5838311f2042429491af10da235c46488f72356))))) (q (q (q (ReplayFast.packedGroup 6 0x94a04fcba3025e14c45fb895b17fa111c04f412f97ee35c4603402b904625f401540dd8c82534a05ac00b016a03745d18c050a6204d45c2850f025e30240b88bff001e20d46038351052104be05a8fdd01bb02d460280dd181204d45c2850f02e22ffc00780e195ee174206ec00b016a2e8c2988c03026a2e1406e8bfb073208f45ec40dd970a143c0058ba30a62301405a83530aa2254c06e8bf504aa0bdc8628c071042137c67487f90ece05fa06ec50f00162e8c298855112a646bc44a895123562794a0f81f927c22ffc06e80e10a8200340978c0682ff06042c840b5801605fc5fb80b5001e2ffc5d18c0517f6142c0fc817101ca30245fa81051ade301a05acbf7016a065a0bfc17f17ee065e5d18c05180e2ff429883450b3905fe05a800f17ee2ffc6028c0317f614b49a5895d10c6027c51b8a1a816b148c2f58bf717462f645fe8341014f1424965409faabe2f62014c35b293d002e005802902622fda04dc52308d100a6098802900163032046c625116606a2019c9530c5100a604f800b06ee04c40958b8b0a1e00cc620802925c630fc06d809b17be023461d8fe512a2254c4ab893b235e217c0538c3708da181c62181970e6e1d14a178c210d121ab435586cc814f0ddc97180db0a92106c22f866d1871026e0988029187e00cc620812b1716152c1a6827b186e026c61c80b51876310c296859c811b152c007823f014d00ce098812b171615241bb802925c630fc06d817f03b6310c1a88033187614b40888c370836117c61c83c9011900ce1bb8033001d05fe0988029187e04ac5c5854917be05fc13d8c43186e067c9c089b918721a2449689890c5211bc61d87331869026e1bb82a701361022053c621014d06c6a21895e835b1bc462e4197a39a30e20b0c2fb0ebe076204fc00b013e04c452140ef97be03bc61f413d985e3fb461340f197ca40945f6409f8a1e002c078809f0a5e04f4392813102c220b4a5d865d09da168c6108c3b187243ac3a68fb508f60f24ab141618a5e0d6c61f86d3138e24b419b934b186d04f604f835b021a04c46208547027a0c640078160827b14bc1ad854b187e210c36989c7187224b49bd846d027a30da078c00b01e2003c04f81970262310c61b8c3b187214bc3d285cf0c523ed45ef895318420d5c38c4197813e003c2878131188205860b88c3a81e3002c149809f8262311202ec3af2a6500de297850f0aa2254c8d785d10f9a041c1a8805d0fc214a4453400b80162fcc04f800b032e002c0b08037054e03c20a0c81d0281065e0078161835a30520a0c9731ef217841bb871b12fe19bc16640f1806e002c68680f1028230542968993244905060d68dee81e31ccc60e8c19181e279c91240ef8a5e0d5201bc037013f002c0958b86806f002c1a18037183e304429781030fca306403ac23f17b500de005854727021a2460f850f0ba1002e005807501de00dc089810d001e2ffc5fd91b912a2254c4aa895d234e225442e88630bfa28d48d18a1118120d5c05c8bf506ee095439e81612916301c979829f0d561d4c16c8701177e4ec46014037825600da03ac00b00ea301404f80ef82562e1204fc00f06862fec5ff852d013e30241bb802918060e640888bd9080a301a04fcbff0a5a0d0c287809f180611b41cc81111b2e2f6460385db0151027e5ff850f022646e47c689530152225451a835729761c6460340758256002c01bcb85001601d401b854906ee1cbc97183c901b62ff45ff808d866647cc8dc4075801601d401b83770a8604ac1bd854b054e1cbc9c0809b25c60ed41ef8731081226b4a8a82f1011a52bc12385430e5e0f7c4af80f0811b02b422886790b5a091c18187c280eb002c2908037aa661a2428785d11811002e0468075006e0ddc086809f01de003c005812b171e2e5c5c9850b08da14b42a6895d10c605045c18ced146e0b8c5c0879d17110506236811a801703bc04f8075006e1e041bd854b108a25cc344812b171e2e5c0058b9a81df01d401b837b025603bc05a819701df04ac04f814117262e6c296879e813f01d401b8343013e03bc1ad81b104aa07d40b089f1070602e447d92f3053e217441841f5801e0d0c1c182ab11f214b444a8c59270e2f9a0d8c00f055614b462c8c2918e611b452540ef8a1e044c3c0837b0a96211412889730d1203bc0d6c52d055503be0078c59001631ca04fc11300ea00dc1bd809f035a02d6291835b0a920ddc3e9810d270202d40e090b3122603ba0d6c09f032f0a9c01b409f80ea00dc1bb878106f604342a5884512e63de42f0819706ae027c1d992e313e202e40fd82392709065e01b807506f6152c3c08845032e25f410b850f055614b44cf8378832f00dc03a837b0a961e044228f7912e6178428781410ef61bcc26582ab231614b410b870d06f1050601b807506f6152c3c080a7908a027e7bc809b8a920ddc39792e30e6625ea03ac029006f1e04053809b001e04ac1be8cd3013e01d45cb8037171d027e29783431f1a040c3a08c728137026c053809e827b0b0c3fc40a7847e029c09e82ef014e04f4007952f0f023e340958074827b0d7c055c52f0555029e04d835b0361026e04d80a7147a003c0248c63191a0a8c64340a78136029c09580ab17362e745cb83450a5e4c0c4e4886306fe0bb411c8b808157026c05383430596) (q (ReplayFast.packedGroup 6 0x9541b8948b01f5056e1c282d909223094617846d146e15140ad415d8a4e0d5c61f8c390a1218a423d81f90c76254c2f780e5188a24cc61b8c210b96057405c8265091a0eac61a40ef97522ed45d7810b0a1218a44ae863b10c62eec1c29567176e0bb41718b9f0fe62e9a00dc00d0016006c077852d025e062c0e9c52d0a12135c6b881d2831731b4634854f17c904be61f8bdf1886143442d819e81df2ea45d08bb50a9e2ee200dc00b0a96006c09d4027973a2e5c0138b88809b14b428481f901ca07dc1558c20803704bc006852d013e006c02682e101de31bc6348be50fda30e2077c2fb0a96149c0c9835b0b46095413986410a1218a40fc895d01b6218c0c580ef2abe0dbc5f840ef986e03bc622418b85f60d6c3928255053216e427c8663029a4e241698329031648cc13842e1809a04bc006828d03790a5661294f518c50a3628482ce837b309ca7a8c6e809b003400582b08037044c097800d0a5a124404f800b0a96210c9bb84cb0036091c0d0907120420a34477904d012e0a54879804d22aa163c18a842507ce1212097c00b0a9604bc09d418d81ca07dc6128bdd04f630b2097c00b001a559c158810b06b6091c17090b305f204bc893890f01b61cdc6f181f8825f0be412a835b037a062c0c68299052e04bc13842ef98d24d2c62b42e1859e13542848c270b1231aa167c52d0aa207e44ae80e50593218c610955f17b90ac6296801b97522e8430f8bae801b006c122800c811f31645f385cf18ed003600d823d013e006c00682b118e62f9c13d808e8563002c04f801b001a2ec462c808f05620b245f342cd869a074408487cb129226bc4db89b911d6232c430824915a653fc08a42c998e6143c298855112a646bc0cf8c768563023c63985230a1e0e3c31d8c78811f04d45c9400d801a109404740f1a3e24e1a01bd1af0971003601b801b048a027c078850d001e003409a931f0d1217446438293973a28c402b40f1801a003c09a81e7263e337c34485d119190036149800f026a14fc0068cdf153214c42a88953235e08f40f880f1033e31a45cb8fed19050a4e00781350a7e003454c931f0e661a242988cdf0aa2255c42f8c851912183c62941f58f1204520bed38d00e500de00d809f001600dc1228a99001e026c5dc8bbb176a1b4c4e091af033e085a01bc01b013e002c5db800f02fa3f7409a8293177614bc41a81f50d7a3e342e893ed0aa21cfc39c869512a622548d7823f056200dc64842b1869e475c2ce8701192e0f2c6844293801e20d45dc4217847a2e820bec17d176a003c09a8b7f176e2ee45d787db08de1ccc5d541d98a1e18ea0bec1e7001d020e0e88903033d006e04181d90016006c0be8bb10a16076c11f8be683b70d04965417d810630ea00dc08300363162041c00f003707640ed8293003630ec041817d0f46085a041c17d18ed006e14981db03b2006caeb82b1059235bc2988e4b16ba390467080830c2636e417682391af50ac629882b10aa22574431955f207e343440b8db71ab236ea158c50d0a123902014c35b2a8a148c33784cb08a64f9420f841d102626841ee860b081d006e14981db03b2388c29882b1198e006c71283510b3a387200dc01b00510ac681f8d0d29a6575c6cd8e270c82161c71241db80162ec40ec800b03b62ea49e5823f02fa37c414888ff125a48e45dd42a3aa2a208c3ae856d00ce1a7c4d680730c221ef20edc1db1a22348c68e8509133e575c69241f58a1a143c64e41d9854631cc15181d9013e002c0fa8bb1056230ec6ec8c770c9a3162158c531056230ec5c987cf18b10ac63929567115a31e4320836318b107d615181d9013e002c5d88c3b03ea0ac410b42c98a1a1cea158c3590a4a51cca2680cb0562534c4f181df246a19041388cb107ae39041648e4d0597142431d42b18a4a042c20d94d3089e48d4320890b0cfe32c424187d71c8211242848545056107d64ad89770a6231e40fa8102856318ec96583411b750a8e00782938016076e0ed92dc852314342848d20828f19441a78146842f14c41558d7119c1015e287853103f24f842a88057012a254c8d7821684cf01ec03e425380164b7210bc9490975079e29182a7059d076600592dd0a960d640f38531042e0764265825328e651340ef823904e2278c1eb840b08c1094e62c8c73187631d49a5895d10c628dc11c8bcc84a314fc9dd421783ce076410acc3b0a62319428484d703eb0d045f341e783b22ec20edd4730e66278a0ecc3590616003a041c50f0a6211cc9f0861303f2254c02b82e3112a020a0cbc7190045059634f89ac82c7015c21d8114825f079c0714083869a38ac041811500720ac207dc1632711027e04f8bf28193150406c40b58a4a0d8406440a981f658c204fc09f016a002c1228ba30152003c5fd8bff0a62300c180934b12a246aca0f8bf506ca095445a8165181102a65d18165026a026c603850d181214c42a880e11f1a04bc054416586020dac4138241177e1beca748165035205fe2d9818e825f254c4a8830106a60d9412a8719116a32ea04fc00b0a9604ec0058bf7016a027ca608c07068a14349658ba2813f002c05a8c03174614c408489e5025e559c60487cd013e003c5fd8bff0a164d2ca7a81f90ba24f847c6895317ea015c06f868f0d1612543a3893309f24bd405c8bfd082e) (ReplayFast.packedGroup 6 0x8c393871f02bb072ca99415ba65e0a720a5d259130d051609888410e4a064c9d7829c825b098c0069591025904f6207840d0f721eaca5b412d84c60034098854b004e210207ac01724b205b414f40d1a2122e3461a878718a901be5ee8fb517e1008e131800d046a008a02cc19d18bd01360d4932f0c4900c65c08bc9270e2ef2011c059009a008c2968491023e098c006854b099641c4095820919a615444a98895045600240d6904d22ee4084972846f0062013c435806e80b30134131800d2406098c006822f04c6003402c924880ef0d34287811480b301340118491023e0434131800d0412152c2658f9b20e2049c02c80f503ba56348269177204208dc03c804f013221ec8fb9533004a1cbc2758523241603441dc845080b301340118491024e152c265811f04c60034104877902620c3caf08058804f1f44013404d84c60034117854b009a008c2488263001a01dc1528397108a0d6c09e812b025904f608682d5270a0874a17412d8a960e5c1158845054a0a2c0268373025a0cbca88412d86b60dcc08686e706760874ace942f0eda005a03bc54b072e210a026c7d30fa220ea011c13104c6003411a8023009a01dc61d8c7518ee356463c40d19f361124578915523ca460203bc54b108a098c0068373023e08242a1800f2a7e3ee4ac685c500ee08bc187872f09624e3c02cd071209a463488883c300f201642ea92e7030901de131800d001e08ac2a584a9045e13441dc84512ae21032026c02304c600342a59204804704ac131800d0046013462c8c3b17261f941158be6809b1f44131800d004f148c012c2b70289008e3e88263001a003c291800f1f72051200dc4d50a161dcc2c48c24801b006c122800c803f15f42bc877e801b002c04f800d0036007c0118027004a04d466f8353009a01dc0688c87032e2e5a068c63b052501de642863b191901362968bb517762dfc3d294e4804b04d466f8024804f026c5a08cd3004a08f40b94025827a18a44a88077234e2ed4a728bba80473f74248945d0202209c1b5830106a604d4120823d29d2008c66f8025004e507c07288a1217646bc0ba812d17aa067c5e84027985a30c45c482cd17b900965cf81a902fe1892011c82706d608f4120813524820c044bb941d1eba13a4320814b03322e045de81d51791007e00d800d013e002c013801f048a01340128135047a337c068802302e246bc6418c89033e2fb2068ca31190e2e7402b8c8c804b04d4026852d004a254402fc62923722e42012c7d105ee09541b28353092246ac09080db117e16442f488890eea238c14c95990b165034068823d0049013609a804c803f006c7ee800b001a006c013801f026a017c17b825506a6337c0fc80db117e16446bc932504824bba015c3ff18b9007e1a9859f050e09040c4801e804f006c006809f001600ac1228026827b06f45d74027826a0134013850f00ef14b42a881f912a203948d38c2d29ca30ca026cbb5177607645bf402b80363f7400d800d013e002c026801b001a002c09a805f0056337c0fc895303ee03948d7813d1861017e09a852d176e2ee45bf83510b3a2eba026c4910202152c41081350996430c2cf804d047a0632026c491026a0404410854b0996430c0fb859f176a2eb413d8216805718a429685510a1a31b2014c7d30a8a119200dc00d0016006c015802900be01dc0268d7118da3234284862929ea17447c681f928da30c4344873701b60b640e982d3047254d2026c07729765304142804d037901de2e98d7118da14240ae405f805200ac00d800d0016017c5dd8baf0c522574431955f174252ec4eb8bb880bf002c014802b003600342e9815a805300ac00d800d0016017c106802880930cd45cc40299ae212440148c6b191614249658f8d068208fc03b4029892200a46368c8d0a120122014c4910a9608ec287850b0a122e440148c56847714b40b8855112ba218caaf8a3704762fc2106c00b001a006c106802a82bb07e4072815c841b017c07d8d71191231b44d5815d8ce630c207dc54b0f9204ea02fcbb700be2eec0b88509175d017e5db8baf0c52254c4ae91af10c63d0caaf8bb917420d6c40e867100bd00ae0058ba9003600340ae80fb18861434296854b0aa207e44a880e518420bec0158c450ba23294344820d08c1057607d8c430a1a31040fc817101ca31143398c2081f703eca5d82850ba6041661094f5188903ee6208c390a1226ac0b88c21020a3112077c3592899006e006809f0016006c07780fb02b605746b88c8482bb35c463685090c5207e431d895d01b60394646886318620e1411c891517aa0bb4644415b8a5a0a446fd8bb881f730fc5d48c430a1a152c61c862903f218ec4aa80db01ca311442e8c2104720dc448a8bc51882102438685f72ab903be00d800d013e002c2a580ef027503de5d4941f184103be293835701de057407b8c690a1218a423d81f912a62574072893310c630b42e582550172123c1c2870105b2546c45640f78a9603bc0ae85270bde03ec0c9864101ee31bc3688c5681ef0424293852d0a1218a423d92cb0c76254c18b8c63125224cc97a85cb08da10bc0ef8443085a09c407b8689281503ee293810b2ace03ec6358c5708da33b41768239179503ee08483570a1218a40fc92cb12a2257406d80e5062e218c1c282d902b6))) (q (ReplayFast.packedGroup 6 0x4be2d483e4806b14c43d289e906a2142401a93030f1250ccaca80bd0182213c79541138692044a096c5090a5a4a1454b41138a12030c004c53100121542082c1d112a2254c49188c903e610c4aa040f18a62142c07840518186014207ac52d0a623442079c52d1621039e01b886c81ab18c434d88ed1301032e4388628814b042407280ca810f092c18d941e80ef25448d5959512a62254287834d00ee38ac04380a523560424068c7cd0286012a066d3b3197e1a24361873701a900f61a1824b0079010616d804080cb019421c82a08197092c29682df0e8a039c15c84e5093900f616d803c813756cc44a895309ba15ba047c3692abe364a03cc341030d01be072821880cb557ca13826080b7507c8d6955e809b26bc4dc91ab10c204848d587cb0212048c0a1816280975654427943280830394388402b81ca53d41f083a68007000c131822b0019008e1608c36803731845f793871735005e6128b89270e2f72001c00304c608d40064003800600ac011802b009614c4032812f1ae20134032804b0a6200ac03c812f0316142407780cb28e60d64085801b18ee0b3c131800d0a960db412a82fb0dce073400b829903c600b40c892bd10aa010406d88410e6e053417a81a925ae057c6c3404b80062ed4026800300ca03bc0658525021600ac00d8263001a2ea45dc839b17764f2447240358a1a0d440fa402b84c60034001801b046600ac007804d2ace00d40258c73185a016c5da404b801e349c025808e806b1c94456810b06b60db412a82fb05321b9c2dc80348097003c0258099269625444ae91a710c6557c0378be68133003c14a8c58811f2eb45d48ba11776142c2369556806b06ac17d82550e4a0d6c01a94548057006c392835b04c600344bb809b0a4600fc5be866304de00aca3980ef0196023c04c80cd18f20a3463740cd819a2f9ca7a8bdc819b012caaf88f7234e4ecc344958d005a02cea0589e28133006c131800d2a2a01cc20d83df0a7e072c233408f80062ea45d08bbb175e0d04297850909ad016ea7a8c868097041461d402b8036026c00192dc8037000c025801b00473764011852d1fca254c4ae91af10c60194097802b2abe2fbc21f8be2809b000c2a580650275008e0078bb118b231cc5f388d318ed006e00d825504c600341b6806500960d6c3e8800f0006152c09d810b0a4e15c437384cb03c610cc421804d0a5a08bc10f88ef102603340ca80231cf209cc7f182d9173e2ef402d8385068223fc965892d0a120bba02dcc37178a30fc620934b08da194c1d88956803701940258003009a016c00d82ce80b72eb45d48ba7176a2edc2368cf0809b003c10a8bb08097012c131800d2b1a1094001854b00b608cc09d811306b251cca268271032208bc04784d10c4e45dc810804d07f64602047c54b07ce023c265804da09a41c48108485009a0a3c467408f81e60f6a02dc04b04c60034001854b00ca04eca398079099604048269071218608bc187805b225e01349a4911080f3098c006958d0a96000c032813b06b25134128827080cb098c119800c8097098c006825d0a96098c0068233108500fe2bc857b0421008e2b3816d0af20aba00bc2550ae2000414c4009ab62254a001c263001a08d4131800d0456098c0068003004608cc117812b00f214b40048683007e254c4ab8895235e217c01881ad003e0ff423690190d9e06d402540098256492400b94b30011005e1ad825505f625ba004c72506b61f44ac1812b045e08cc2a39249001e0dcc086854b002e4964004833b28860bcc12b80b30e9201940e482270fee34fc2678073272e051409e85b705b2157c0684009a49204ac00b92590e4a08bc10e80091b6624042dc8d3e80f3003c62c8c3b00e32e4c027c7e517cd012e669855312a6257444a8863070a30dc10d8b8a807f334c2a8402f811e2e4a00fcbe318c225245c7400983ca0c8419783730d0234fc27480f50251000e131800d292e098c006812d2406098c0068023003e0bec2d28255025a10941b9811f0412563492485472a661ac439795e10672012c020802f07720f9c3ac814d0c1a165c0b381a90012055c01f8002801322a4458933f242e00249389068807f418487a8fe9084e437200fc023003e0c0c0968169023e098c006820902e600fc3dd814b231641c4879904d204216a401d8079009e026443d805b242a233c0ab405b84124e3c1108d5322d2016c8c3403f82e6098c0068023003e0c0c0968169023e08240ad814b00e200fc8c0907121e641348109177007605fa01fc7810f4e00fa038c58d271e056201fc54b09920f9c08f82092492049c032954d251a4884200825f02ba165c0c2800911024b9443589710312013c9c98071206600fc81c4189a04636647fb4185a0d2418483c907b07da41720bfc3cf10f200220a5c22b2646052c2b3845082b7008c131800d025a0dcc2a1953f045a1cba0acc2090b1a08840ac8fc9207206cc827415982b6408c7e6901320360564814415b82b645ac839919122f20fc402d415b8366418400190e121f605661f7805a829708ac1b9810d05020a2499181670dce19fc22841278a8e1cba00fc263001a08bc0958263001a08ac011812d04c600340b99249003e049c00b925902b5049e093872f0e6612a40ac401f8f8e1efc255801f002e052a0b9c263001a) (q (ReplayFast.packedGroup 6 0x2fd40378bfc809330446128b8f1296315a020c245004500e6669804100722e640788bec8083318c0b88c5e80733f944a891a7262a2e740788bf0804700e400f811f02c630dc2988023187e4d2c4a891ab01ee000c6068751188611b40508dab1882000c6068c39013604b43708b8a804700e4011823517ed008e0018039181a058c050801f023e1a9c0208c430dbe3104a3b856b01ee227c01140418072007c0018c0d02c6028408f80ab020a13d45ef8c21014a310201cc039003e000c0208c110a16012460c880f0109012611a8038808300e4007804118b208ac5f1955f11fe24b43148c56808300e411a800f008231cc23680488083142c00f80a100720cfc11a853101e60104024846d0d7215146168213190501262858441003d00e600f85310092016c0668071007103360a580031822306460e83450f6d01c602d8049003e01c403acc610196315a038c531067e052c3db81171909016e02480030142003c02d8c1502ba31dc6ca8a6717ce15ac63a405b8092052c00f8003014214c402d8c11067e03cc0208c5f29be309202dc0490006016c60e8d9500e9016e024814b003e0284298833f01e6010411f854500b603646188d9517b9016e5f686991911012600180a1003e14c40078049182a057419f850b00b61edc639405b847e1f2403840498006028400f80df0092016c6088c1917b6142c407405b8a62042419f804100b62fec6128c5d17c6557c0e888f711f223ec47f85451b5646ac466885d125a317c2ab8fe502360ba406d84d904d6586c39b82490ed1016e298833f0082142c07980cd00b602c40c3405b8fca36ac5ee404981be000c050801f023e04140248bdb00b6302a024c01f023e02840828531067e01240208c24820b152c15d813a8093007c298833f0082037c050850b01e61f2402484f317ba1f945c440df803e000c05085310156041404f8c1113d63064285846d269621946ef895112a6255c07c8095012e2e1c8d581ff1266217c60d85270aae17c42e580df0172304c8e795d50e0605aa082c33f070623fc0ac824e819b142c3db8c828157028400f811f0a9628fa050c01f000602840558c63188a307c285833f046a1ffc64340ab81420824001801f0a6202ac61b89f502c630342858173187e11b49a5886512a2254c8d5822b119208bc0908bdf178a037c28340ab803e028400180ab1822026419f817318ba08ac5f1838311ee23f447f91ab234e230c4968557045e155406d8bc905ce054406640ab803e0284001850b020a08ac0554105867e142c0824173846a028208bc0cb18d102860508c4518c6142c0018c1f067e0416965801e8143007c0018531020a028408b8bfb1822317419f8102822f000c00f850b022e1b4430b8c18822f142c00f8531013e300c19f87b6820b1f3400f80030a62042408b8c3702c630345fb850b047e090c5ef8c39178a0d1c314847b02a2041208bc01f022e08fc5f1815903b5045e00f850b047e185c00180ab83b62f6a00fc01f026a02ac0078bb10a5a2eb40018ba516fe045c5da934b12a605a644a95b3175d045e122801e815704c400f4039801e31cc01c815c803f007c0078bb1175a142c0018ba517520cfc032c52d09ad007e095801e809f019463c40219872032c621401f8a9604ec0018021003e013c6068b8718221f94042c22b17b5013e0278c3702c630fc5c5852d073208ac5ef404f801e08ac042804f172502161158085015627c40618c56815714b4055934b0fca2faa055c95312ba22544319387045e28745de40858a5a0cfc6698b8f0f6e2e5a01cc75118ed007e010816d0072007c61b8bdf17ee30fc13d8b8a803f00e4007833f030e007c5ff8c73128a057200fc0ab06ee0cfc0c3803919a614b40798335070623e447f8895235e24b497181ad2696036c00f94e710363de439b88df002d014e5fd8c0307322f6201cccd3000608e40b48c3713ea058c5fb8c3f17162f14236852d0da21d441a4934b188a310c4a8895312ae255417f81ff112a230c42f885d18820c4408b81150be2231c2fb82eb1ff200e404280bb0e0a09dc0db805310ad05a611c8cd3001e0cfc0c380ab02d22f340758c6482d30cfc001852d02e60bfc4b6817f070627c447c88fd118606245018c5d18c22f2472881690bfd06262368313190905ce0018fe50a0651b2055c33f030e02ac0b9418799a6003c5c78b93172e14b43db417f97f6300c3a88c06814330dc5fb86d1187d01960078bff18e61b440ae402f971e2e145ce86d1172d0086669800f047e090c11a816d00ca0cfc01094cd2ba600bc0bf80f30669019661b8bdf17ee2e2c5e281d102a20282010c33f19a6008403293a706bd06165f38bf1121a2fb20bfcb8f17061a645cd406582fe2e3c5c1955f00ca23e40a88895048600c20bfccd3001e05fc0c2804f809e05720c2c33f24a105fe5c19557173900865fd8bf7170a00845ec417798861b7c620416792ba218c0b380f306d22e64ae58b8882cf254c44a95b302ce31b2028c051187105ce1be8c4482db00340058ba482d31b1432187cb020e56bc136827710a206dc0dd81d700a605dc2e341678692254caf8895c82c7003c61d40a1869a02820aec00f18b10006000820082b708fc66a4159aa5e00520a5cdd900290036131800c81030cbc04041458a1e160a09ec54508b9) (ReplayFast.packedGroup 6 0x1904b1892b50ed6017c10989bb0eba218c04740598086032c3ec800f0a4a013c085826300ba062a021c043001e007c131806f00b231dc2a0875d00bd010e007804f003e098c015806f0a8a02c402f8bb90ebe010a037c00f0a4a042c131805d80a6172a027c00f1a1a007c027875d0a82003c131805900ba017e292810b29a6014c907944d256a32f202ec04f001e1494054404f8256012400f80b11c3e03d400782630aa225444a991ab235e149408585451a1a534c029920f0c8258c4a2692b5067a084c3f191291a2d007e02f8c6b00be013c02e8b99003e2fb40248c4100cb1df4ad94033912a00ca02fc05f009e003c015806501360a9c632406582560a9c5c9405f8092152c09d805d809e0166007852302160d84a26800f04c6014e90796250051013e02c850d009e014c1ae800f289a017c424805d061231d202ec04f00b2014c02f850d1092017202fc00f06ba51340248c410dbe0c2461d405d819631aa02dd5f71871013e024805300b21434007804f00623102027c0590a1a212402c93bd135e1b7c029800f06961f2c0248bdf18760974024854b009e04ac5d4404f82121b6c027405980a604ac5dc8c890092310caff853111fe24b42398c6c80a701240298b8b1732299c5cd405380a657dc0248c390dc631aa02bc04925b9013e5fb804f18410126024804d84ba003a017c02f19090126024859f001d012611e81310092209c7ee813500ae013404f8b850112301a02bc00300b22e92026ccdf000614c402b81c500b62e1c5ed8c1b183225242ce804c80b7000c02b81c500b62e0cafb8be480b71f2c298810919be074402d81110ca2067c04180c7135e26dc4dc88a111d6050c4658861024609340f98095012e054c13488470776024202dc3871905015e00180531839012602d85450eca1cdca3f8a991fba017409a80030092015a02ecc031746301c5fa8bff17b2082c0cf4049800601245dc8ba1097a2e9c5da8b7f0f960744125819f020e26c2024c10100ba01245f38b8317ba507cb0688a28093000c080805d038a1f2c08481d10092067c4d789b9134621845c495b3184d01266398049185901765f78c77186207441a380e51db6012202dcfdd026a000c02d809f00af2e1c60e8ba513d6015c60c405b99be014c1a5870f0fc226e449680c500b32edc5bf809b175d014e5cd8c89013631b2028c895122d013e0e889a2809304240434043986237ac60e402b8056000c024802b0016000c0218c1d00223064007825d0736307a024c1311819010e015800b004e003a015c12b008600ac09880511715010e020800f04ba01041bb854900560d2c3ec87cb00221244007953325c61cbc35980db218e032c5c88bfd020e48940c58cb113e2280447b88f903be190405f826d11b623ac22881d7077205e411b8c26808304ac0158131019630e4015800f019654cc3448b91164631ba015c12b005614b40208b9b02620aac6214041801e148c1bb8549021a14b401492e30e5e11e406d83c9093624fc4aa805e805704ac007802b191a337c02e402b801e148c3e88011004a09fa00bc00f106a050407d4011848a000c0088c0d002e0076007800329a6575c3208cb11839005e11a82530023005c01080170022007400787a3005500c606e85fe8057003c81f912d1772076c5f74017802e0044007854b158204ea00bc0171a1a003a00ec54b002204ea00bc00f002e310436f95d71885005e2a5801d107e005a00ec491001e188400d955f11ee23fc8d3892d0c5231ac98a8c6e8023003ca4b8010802f00ac248890d002e3222008c12b021a000c007849100221f4c0a083770062208c81a95cb1ef21a7c152823f003a0b1c0f440318256003c00881410d4205dc007814119be059c079862918d500460958003001e004411f824302b600c45ef8bc502a200845c5882d01a6175c61c403182560cfc0188039abae003a018ccdf00c9008e6048b851646301a008c12b0a5a008c1558010804731045c58c450e82143c7c6401f8c42003a00dc18517bd005e131854b0d0e132c387918a80232e2c5ce890d1731003e007801f0a62005c008815d18ee010463980030ea23052008c0110006304400b80748023010400180170046007c2988011183a30640888135038900460208011002e008c00f85310036209c018875128fe30b4a0f91ab073e369a018c531190a4d2ca3f895116a630c200dc01f0a6201040118031026a006a018c751005f1b7c641401b802e052c7f28953112a008c11e801a8057323436f8c8a802f008c00f8531001e010409a8003002e05746398c15172631942c9934a802f0044011802b000604d4020801f005e00c4024853101f24d2c4a8895323562254a0f80168063000c60c8c2d172e252c634402f805636ac008402b8006008c09a800f005631d460a8b9301363192015c003004604d40158c1118be2e3c04d8c56805701040118011026a334c7f2895710be254c44a8821048200ac236806f00b200c4a7b91d48057000c60c8b971906026c6344011804608cc020801f009e0564008809900b600ac619863b185900460118041009e00e4006801f0a620d9417e8135047a00bc029801118c6010c643401182b2004431d8c5c802304243688a1f183200445f5404f801e013a01cc023003e01bc09a803880df08f4011405b9812)))) (q (q (ReplayFast.packedGroup 6 0x1dc2a9846f181e1ccc520400d801200345c34017802e307c004c00b04660024287801d0a5e15444a988952b662574431801b003e0da461c401f801608ac297850f0aa20b244ae40098012008400d8009003a007c297800d17362e2c0f686f6803f003c291800b0fa200340128b7e803b007400f801700b2323200fc009001e148c3e8800b002e00945dd4009803e008c29881090016082428783490012154405f80bb12a2254c01780508047007c00d800b001a2e24011800d001608ac5c183470a62258c2398b90803f14c40058209002e007428783490012154405f80bb12a628c444a93e103f2213c48b401b8016082400d852f003e041c28783490aa225444a98895122e0eec05f80bb005e2574431822b0466005c01980411f7230ecaaf8be680672ea4aaf8ba0805f46ac0684021801a008200fc00d1722006c006800b0a12007c011c233171500860988b7e8037007400d801718de31e40898fb91775007e19f93a68037005c00d401d801a007a00dc03318dd0036005800d0036003c292810b025648d45d8931f10ee0ab200dc01b00420074006800f0006002c896802329a6190411a8c1918e6321419f81b9263d008e896800f0736038463b4021803a006c09a8c430006008c606401d801a003c095801d016a2ec200ec00f001a007428480b518c9007600e800f001608ac00681db016a2f9a00ec00f001a04d405a8c3a801b04d4005802b0022003400e8ba9176a2ee42868d47034900760068003026a002c896801d0456363c965401d80060084606400d805604d4005822b0562003c47780b9001608ac2928003026a003400b801d0a12304c61c81bd17ca0db4aaf88f929a6483c46488d70c820afc11780470cb22f2c16c8278803b000c25c8933003a4b2c0ed833f17b500760078c3908f60ea4907401b801e04d40058017188a006c63c801d191a14340178bf11a8e2a74643402f8456002a00ec017003631e405a800e8037005c09a8c45001608ac5f8955f11fe24b43148c6e801b005c00681350006006c60e8c1f18363564606401b826a006c00e800f001600bc6208c7519120e6c54e8c82805f04d400d852f225a00bc19f8b10805f310c011c5df18710076008802f003a31041cd8c88803b1b7c4868c42803704d400b8c8d1916299c622400d8016003400781350006306c1158c0d17b6006c05a8c148037005c0018c1f2ac24c52006c03904c60d84293800b0412005c2a5800f025604d4a268621016a210c90780af0036011426590f324464aec8269071027e054c051884f2185002e0068131003a00d400680430016005c007953317ee1a240114043801a00ac01a800f006e2ffa01ec283173500d601a8131001900d600e8035001a002c01e800f2a661a244b489c1235e21b461c8b23172100f600e80350a5e00340058017001e00f419f8103008254cc34489692b0a27044e482e905b62254431955f0086015cad98c6b17ca2644636404398e63ee4616403d8016005c6218041187600deaeb81e6806b005c00e8b9d001a002c63780c3026227c46224033806656ca00ec12b001b00745d18035003a00345d28baf006e177c5dc4037975e2e94007803716fe56cc44991a70da6575c5da4037974a14bc007813517520cfc0818bb50022013c5d84035807a007600e8035170a027c0898bfc806b2ff404f813517ee0cfc053401d809a014c00e8531001a003c01a8011006e30543d282c4806f0044007850d0f960424afb8c65097214fc4c795ed2c3608fc5f24035801a00dc60c8c1313d600d201bc50d2bee31a40a3839b17ca08f461c401d809a00340218037001a2e1c09a801d1819010e3ec8037170e010c09a8c0c806f14341a5803701ce2e4201bc00f0a1a534c32080370fc5014e026800d00a6005c60f8059abee31ba029c04d0a1a003c00b8b9d026a534c62286410bfd0136026805300b2003400795d700b50166006805880b7143c6368c1d2bf212e202cc50f00b218ec60c40598a1e044c31d8c6880a701340068017183e044c637404d809a014c0078057abae2e6a029c053009a2e5c1658b9080a7013400f404f8cde2bd41b08ac111de5514057804727d24d5406b80cf08950136026800d009e014c008800f00ae575c81f853f17de263cb114057abae31da029c01100a5013e0068135009d014e0078525026a310c61d920f083614fc3e888ef08fe488a027c04f001e014c19f834117b6188460e40538a62040c0538c68809f30fc1658c38809b003409a8017009a307c00b833f014e31ba026c017188900f600b8bba803f2e7400bc00f1a1a013400b816d001a005c04f801f007a010a024c5252c62042c02940438a62003c4f58c19183a14346a38cb100fa1904a698b86807b14c4006800f002e007c3108c130c3e2f6a00fc017009200346064017809e010c00f804900ae17b4ae58011002e08fc61d8c77172630a45f381070079015e026805900b657dc027802b00ae0ddc00f87810ffa4b8c06d8c6517fa31a45058fb9184e32c450088df15ba05ec32586430e121d3a02dc05900ae010c500871717210166027802b001e015c021801f00b209645098c6c80b32e4c15e8b9a80af010c0248b8b009e007c0158c3b057a016c621404f80ae010e0078d0d00b2010c3ec800f0a4a013c085801f04c61514a698053241e) (q (ReplayFast.packedGroup 6 0x1140158949135e46ac32884751e4e02f4060801f00e60974025801c80931af40018525000a0004a69920f246a022433f80490c7248cc027408d8ca20212044c6d5256901f637a8032800f001c03e40298bea00a2005c07b001501c60e0806280df12bc37c406781120012031c0990009017e0768004809b312c0024049802602ca011c1a10119001e02693c900c6008c0038a990022012409d402380462a6403a4023810a020c00381d10046017c9e580590ca209f4038405f80ba001c0028d8f0106008c06480670706016400288f9235e585c02f406781920164003808300e21fa40424063804e17b402c4007a796001c1818a99279202a2003c007012e018c54c806701de0042033c0a500b1018e003882300ce4f340559484800f001ca4c800709861d74a3a8062800f001c54c8097015e208c002921e800f02bc41195150a822a643ae80b1016a203435986ad05e226b43e180a902be001c0378ee9039e2464397406f82be073c48c806e800f025c0028a990eba4e2400384a9015a01ba05ac75d016202bc41195150a822a6440c80b50f5632bc054815f034d02d6a8a87c30e4e069a058c0af2a2a15043ae80b110320c9c18e9345034d02c6411951515320bc430a80a8815f54543ae8067279a0c9c18e82f1268a513a055c56d02c9025e04b84c10546083c54c8303015300041234097904a025a052c0270275027e29d949480333f7c04f80191881027e17682e5184102261ad8833293d01a6099802700d20162037c40d013e00a2027c359023900a60148c350272013a014c04f00de0224395851f0022196c12c8029099a127c23e813c8113004402780a5171a333c04440a5826e013a026c4c1009901be0378c5481130e0c47c82b318a501be00880a500de02240008cfe8113013c04480a78686241a052d55f11ee01bc027801107d62eaa044c089009d015600880a5105a19bc37286090c2202944168055293e1c74190817c814b20b405280550021029638e872303450136412804c811304dc5c64081868a0d3c0224063aa2a0bc2003c359021609541b890b312fa1dc42d8890f108a0b442f280810c7a018c0cd89ad000e0a62004c51d08360022040c225121d01a6a4b8010806719d424b40278066008c013851b000200e66a38084804f0004013812b1705009e0118d470256008c2898026806704c403a402f84ba0042011c00500a500060008010804314ec2608016802b1a4c9da91a920a613c44e040018002147409b823f047208ac11e91bb275a18849089351246a07f410182050cce0c14178806b26b2106c29d80150656043c94a80231dde0082016c4010999008e412818e8043008416c8bd317962f1471b8bd480430cc427f90cd052e1a1c22686ff25563ce200ac5e3002a147422482750dea11f437e848106764a541b88223053e159418384010f7e1332000c023011200bc008823d282e000c1ab812707aa00841bb800103fa06c2000c23d282e00bc008812707ae077c001802106ee000415295330256106c1ab823908a2020410383b9076e02b40fd823705e20a7c38f830e804300bc008812707ae0f5411582392a662bb4399841b03be08f4a0b800306ae001411f884105864ae498d86bb10fa1144040801503c2522c27583b900d610043cc8207024a00b43bf80b702de0a3c29587bd03520082017c01100060d5c11f822b047a0294571813b0a8e54cc39785e3005e0b0c37486ba805f004411e8003014a04eca9985470e5e178c0ef8005076a0ddc152897b218e10242e29515135a257ca224023800608f408f813b03be0d5c002823f047208ac034802f0022534ca39944d0a4a48d4101866704e2060c05980230bb254842c6402f908a21042a28160804700cc01c802f004600941a283be80d3000c11e811f0276077c1ab82390456536400894d328e6149490791fd0e665134080806904e10296a3989e2813f027c0a483f50749028e2528d8880032d6400040a18a26242204fc149013e0fdc1f49010813f40241f8914081372e5c09b80588133147c2cd409789825454201875d0f8a1f042d782f080df04cc027405f9832017c41e806e812b08cc0414091883614ec8dd830508c501369ad8010808701343868042800f057c30240038006001a002c0030009023e00196328113000c5d9408780062ada042c00317d1020e0018c0080ff000c633407d800636d203bc0031a2501d60018c3c80e7000c58140718006305a037c0031bd9017e0018df280bb000c615405b8006320202cc00318f5015e0018b9480a7000c63f4051800631f2027c003189901360018dc0808f000c680404580063672021c0031b7d01060018bce8073000c6a04035800633ca019c0031ab500be0018d828057000c664402780063372012c0031b09008e0018d7e8043000c6c0401f8006373200ec0031c51006e0018dc2802f147c4178564802b1f543eb80728023000c00a400d904a0034007c375037d00360e193c2801714cc3e681070a36588c2e791ab234e5654a19937d27661d2c24a892300fe0352004c53b0a09000e001800d0022003c004800b153a3052006c01b0262005c00e801b001a003c0048c190056303460a814508de1ccc607401d8036003c004800b004e307200dc017001230645d28009001a143c297800f001608242a5822b17b6) (ReplayFast.packedGroup 6 0x4dc5c2822f170202845c8401b8042006c0068003005a20a4004881f177204dc022402f8d221a342bb402d803600960018011001a14f401c80170002343490180250e5e484401b802c8037000c008802100021ff429d841b003a00bc009872f275a48441178221173e006c035858c805f000c2b18016803b00740014017800604dc00880010006005c021802f004e000c008802117522e2c00b84451885005e0138021005e2ea400180110cb6012400680090a76004c00b822f26a22f143208046805f00bc01f8001006a012e0088907000501260368002807f000c0088001001a196c01f4043801a00fe5148024805f00bc0108b7f174a00840008ba12abe05a447c402f800600440108027005e2dfc5d4803f1772019c02692110a76010c9a8872f045e001c4ba806b271e272c5cf403f804200bc01f8bb5008b00040108ba116fe009c03d8ba8807f009c0108ba90006004428e8243173e00fc1548bb6807f02845d7402f800600441f9801100060074013804503420044054825d004e01140d080a9000200bc5c58035013a000c008851d001a00fc9d6809326a100fe3e8803f009a2e64176838d055a2e4a017c04500060044000802f0cb6019c026800d0012011c01a8906808f009c0018011188217dc1e88602805f01140088003003a00040138ca90342004400180a9005e241c12e800c805f009c0008ca900060044621851b005e00341e88492805f009c0d0802f0151011600880270002000c0228049009600240238bc518862f7c117851b17ee051c012800c808f012c000801100060094023404b804e090c5e2815517a9012600880670006196c0138047178a08bc0214047801a0044010800100060f1400a40458006009c0008b8b170200d4121822f00122e14022865b077e0032022cb81045e2e141218009004e2e2c0008b83173601143308b90808b2e6401580388087000c0098071275900d61a183411705007e28a8c6c8013002400f8c85008e30fc0088059008600d200fc0590022011400f8bea808b01640048047187e004409983c5176900d62ca8bb48013004420d80590a76011c28e800d008a207c3958009037e1cb418e86b323f201f42ad4009802201640068047008a01243e9872b0012196c39b84a100de0a9401a4049903e147496d818104b6060a023c13900b101166428c3f0ffa00e4641866118d1010e0998058808300040128012807300340198002806b30b45da8c731aea31a2019c0110002343412c80258a3a4d4491a83b50cfd00860998002803f19ec9a8400d801a00045f8401d8a76007a006c00d004a2e72006c01d191a0034622805b00420042012c13700b50086192955e803b0094604805b0022007404f8c86803b0034622801100b600cc0108733191600a4687801c80670094604805b0022106c29d84630d621adc019800d0efa3112019c01100b604dc5ce8c6f0a2a106c29d800d188a0d040f5851d2b66045460f80b901c60d6c574829f241e0a6c0e39322804b016c00880250cde4d42012c01100b60824009c09126a1003609c805a800b009c0268011000a08a40098bdb00aa20bcaed80a9181a04cc0068ba5078a307a009c011000a08a40098bbd004e2f1409b8bcb00ca2e02009c027002200144178043008200e4002882f0022010c0268041060e576c29187d116be156c01a831f0646053402284c50066018412f84fb23f6009400980a3237500ce002801100aa02a402683070fa200cc44884a30011011600880fd0009010e0088005045204dc417804d0a4623845ef815105ba034c8424041800a00444178229009a148c4708137008203ac17395ad1705010617395ad17c900e63d9935a806b198c5af4031826e000a015c1d10d264ecc4e091af119204243e6834f028e031c569899b10a21f7c289803b0dd604ba013c1390005009626291fc803f4e0436a935080374c8c8fd40078fb2000c09b800706b61604026801b06860e0c47e885f045e2f5c64585f7000600769d693510d12577200dc003014e0004001822f00d20d6c2c08015009a2edc5cf807911ee469c001803f06b609541b6806923764eb434485e30442087435881cb1006038c33581af0e6e03fc16b401586862fc44838ba0800f08cc1178235000200440038dc51b3e2e0c1a18014800f08d4008822f000e0d04642801580d2026c1b6805f009a00fc12a8bd11906321c5da82ed071a14dc46e8c730e22561406d87370d12224415a8230800f08d41198c3e800700440028053000e01641228075002a0004001807f000e01641228243046a020c04085130bfe0e0c72886610c8223e4380889500361144a46932300ae5464a1b8041010a014405c81ef053a435417d812900ba4e840ba875721a1006e0038059048a04ec00ac07f0a2600c2003c001011a0004042801d00fe144c000804903e21f8c0038075048201049bf801d0d12012400081f1000e01fc28987e3135e26dc4658ad3029e01d401382410006023c3e581d111d6092400a836b0fa60d4c04e833b00ae11d405c8b3707264e8a00ac9af234e00549bf869300b5005601a93b50049001e00e8049004e01fc28980050002351c2898087008e2e0c00a82671ca2006c29a80070085007603f85130002025400e8027008e19442ff8076803b000403f8513007201fc0248001012a))) (q (ReplayFast.packedGroup 4 0x557c00b8003098200040088be717ca11ec24c83c92375002e00880210002000c0058033005e005401e400b801608d4004800f003e00040018bed191201ec015c1371731002e007801f003600440138001005a002c5f68c0500563222005c02d001e006c00b80010006130401d8c0717b22ffc005808a8077000c00d802d0a6e003c000802f17de277c01d800904ce00f609b8b8280770074008402b803a00240548651034200aa017c01b005a0d04025402d801e007c01c8c8900022fb40088031173201ec017400f801e00dc00880030ffa0074009400f800200440018137006a1cdc00d838311ee003c1f5800c803f00b400d80110002000c00f8bef026e00d401d400f903e003a00fc737005a0d0400d80030022007c01dc907006f000c006881f0049007e008801d000600c41a08781003614740008b9b0706241c47c800d004a2254464825d180e0744074814f003e14ec01e8c1d26a2484404490d321aa206200fc0b9003e0452016c011005a00be00e8008805b00440008003005a00c41b38b82805b1af41a287cb003604240138651238600b410481d10152068401b803f253a23dc47c88fd028623ac46491af10be1bbc569927300761c2c3c18157005e1b2201fc3450f0a508c3ef40378ca20d1408c935d0f0a55fa016c07b0006) (q (ReplayFast.packedGroup 3 0x4429d841b003a002432894870925001e001800f000e00ac003800f003e006c00a8235001201ec644822f17a60d040058003004e00041c188f7234e4df4006853d06ea207c02f88d9062208840114007803e005411a8009045e002c00d8031000e4a7447b88fb10ba469c3c8878f26fa17dc380800d170201ec5e58bd521ee018c5e040078062005411a8009003e08bc0078011004e0bb428180191702001c03d8bd4803f005411a8009045e003c005800117da2ef417685f712221e4200ac0110006005400e8040802b00dc0008003026e00d4005801b0a6e4694402400f803600e429b800b100a272443189c3127e) (ReplayFast.packedGroup 2 0x3002e15642b18027000e000462080211752004420d801d08c61cbc9a89211004a00243448641080200a43014001800200141178055000600cc00980108003009c0038c43000e009c0018c3900622e2c28a800117be0d3401c80211752)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39173 : (runProg 6 (evenMask 217) (s39173,get4 s39173 0) p39173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h31 h44 h64 h72 h76 h80 h88 h103 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39173 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3232 u64 64),(R (R Z6838 u64 64) u68 68),(R u1 Z3 1)⟩,⟨(R u88 Z1132 88),(R (R Z4084 u12 12) u76 76),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1846,(R (R Z4974 u12 12) u76 76),Z1846,Z1846⟩,⟨Z2651,Z5671,Z2651,Z2651⟩⟩,⟨⟨(R (R Z244 u70 70) u71 71),Z3388,(R Z7207 u104 104),(R (R Z244 u70 70) u71 71)⟩,⟨Z1335,Z4246,Z1335,Z1335⟩,⟨(R u109 Z2128 109),(R (R Z5050 u12 12) u76 76),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2783,(R Z6024 u68 68),Z2783,Z2783⟩⟩,⟨⟨(R Z561 u76 76),Z3619,(R Z7581 u44 44),(R Z561 u76 76)⟩,⟨Z1452,Z4531,Z1452,Z1452⟩,⟨(R u109 Z2325 109),Z5217,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2946,Z6406,Z2946,Z2946⟩⟩,⟨⟨Z959,Z3824,(R (R Z7822 u44 44) u64 64),Z959⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z4905 u12 12) u76 76),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2510 113),Z5409,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3052,(R Z6624 u104 104),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3294,(R (R (R Z6868 u44 44) u64 64) u68 68),(R u65 Z26 65)⟩,⟨(R u88 Z1181 88),(R (R Z4106 u12 12) u76 76),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z4991 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2676,(R Z5737 u106 106),Z2676,Z2676⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3462,Z7253,(R (R Z325 u8 8) u39 39)⟩,⟨Z1359,Z4306,Z1359,Z1359⟩,⟨Z2218,Z5073,Z2218,Z2218⟩,⟨(R u103 Z2816 103),(R (R Z6142 u44 44) u71 71),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z3663,(R Z7704 u64 64),(R (R Z747 u16 16) u31 31)⟩,⟨(R u93 Z1486 93),(R Z4596 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),(R Z5296 u106 106),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z2979,Z6500,Z2979,Z2979⟩⟩,⟨⟨Z989,Z3857,Z989,Z989⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4922 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),Z5462,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3085,Z6660,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3314,(R (R Z6991 u64 64) u70 70),(R u1 Z44 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4132,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z1946,(R (R Z5009 u12 12) u76 76),Z1946,Z1946⟩,⟨Z2734,(R Z5841 u106 106),Z2734,Z2734⟩⟩,⟨⟨Z477,Z3510,(R (R Z7376 u64 64) u104 104),Z477⟩,⟨Z1394,Z4360,Z1394,Z1394⟩,⟨Z2274,Z5133,Z2274,Z2274⟩,⟨Z2843,(R Z6232 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3722,Z7735,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),(R Z4652 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),Z5335,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3005,(R Z6540 u104 104),Z3005,Z3005⟩⟩,⟨⟨(R u88 Z1020 88),Z3882,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1760 u106 106),(R (R Z4939 u12 12) u76 76),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2574,Z5501,Z2574,Z2574⟩,⟨Z3101,(R Z6700 u64 64),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3337,(R (R Z7094 u64 64) u71 71),(R u1 Z104 1)⟩,⟨Z1304,Z4194,Z1304,Z1304⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R Z5027 u12 12) u76 76),(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R u103 (R Z2026 u71 71) 103) u104 104)⟩,⟨Z2764,(R Z5976 u68 68),Z2764,Z2764⟩⟩,⟨⟨Z529,Z3578,(R Z7538 u64 64),Z529⟩,⟨Z1418,Z4467,Z1418,Z1418⟩,⟨(R u45 Z2305 45),Z5181,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u88 Z2881 88),Z6352,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z926,Z3767,(R (R Z7769 u44 44) u104 104),Z926⟩,⟨(R u93 Z1536 93),Z4687,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2477 80),Z5373,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3033,Z6580,Z3033,Z3033⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4062 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1809 103),(R (R Z4956 u12 12) u76 76),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2612 113),Z5599,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R Z3181 u64 64),(R (R Z6798 u68 68) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3242,(R Z6842 u68 68),(R u1 Z8 1)⟩,⟨Z1148,(R (R Z4088 u12 12) u76 76),Z1148,Z1148⟩,⟨(R Z1865 u104 104),(R (R Z4978 u12 12) u76 76),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2659,Z5705,Z2659,Z2659⟩⟩,⟨⟨Z265,Z3422,(R Z7219 u104 104),Z265⟩,⟨Z1344,Z4253,Z1344,Z1344⟩,⟨Z2156,(R (R Z5054 u12 12) u76 76),Z2156,Z2156⟩,⟨Z2787,(R Z6064 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3635,(R (R Z7605 u44 44) u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1461,Z4538,Z1461,Z1461⟩,⟨(R u45 Z2330 45),(R Z5251 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2953,(R Z6420 u104 104),Z2953,Z2953⟩⟩,⟨⟨Z968,Z3829,(R Z7830 u44 44),Z968⟩,⟨(R u88 Z1641 88),(R (R Z4909 u12 12) u76 76),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2514 113),Z5426,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3067,(R Z6630 u44 44),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3298,(R (R Z6880 u64 64) u68 68),(R u65 Z31 65)⟩,⟨(R u88 Z1228 88),(R (R Z4112 u12 12) u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1927,(R (R Z4996 u12 12) u76 76),Z1927,Z1927⟩,⟨Z2680,Z5746,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z420 1),Z3488,(R Z7273 u44 44),(R u1 Z420 1)⟩,⟨Z1369,Z4326,Z1369,Z1369⟩,⟨Z2224,Z5091,Z2224,Z2224⟩,⟨Z2822,Z6170,Z2822,Z2822⟩⟩,⟨⟨(R Z776 u71 71),Z3672,(R Z7714 u44 44),(R Z776 u71 71)⟩,⟨(R u93 Z1490 93),Z4602,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2381 u106 106),Z5303,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z2990,Z6512,Z2990,Z2990⟩⟩,⟨⟨Z997,Z3864,Z997,Z997⟩,⟨Z1712,(R (R Z4926 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u49 Z2531 49),Z5472,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3089,(R Z6672 u64 64),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3318,(R (R (R Z7015 u64 64) u70 70) u104 104),(R u65 Z71 65)⟩,⟨Z1254,Z4154,Z1254,Z1254⟩,⟨Z1956,(R (R (R Z5014 u12 12) u76 76) u106 106),Z1956,Z1956⟩,⟨Z2743,Z5856,Z2743,Z2743⟩⟩,⟨⟨(R Z483 u12 12),Z3528,(R Z7493 u104 104),(R Z483 u12 12)⟩,⟨Z1404,Z4378,Z1404,Z1404⟩,⟨(R (R Z2290 u76 76) u106 106),Z5143,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6252,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3737,(R Z7745 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1506 29),(R Z4660 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2424 109),Z5353,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3012,Z6550,Z3012,Z3012⟩⟩,⟨⟨(R u88 Z1028 88),Z3886,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1765,(R (R Z4943 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z5508,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3105,(R (R (R Z6730 u64 64) u68 68) u70 70),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3352,(R (R Z7136 u64 64) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1315,Z4211,Z1315,Z1315⟩,⟨Z2041,(R (R (R Z5038 u12 12) u76 76) u106 106),Z2041,Z2041⟩,⟨Z2771,(R Z5988 u68 68),Z2771,Z2771⟩⟩,⟨⟨(R Z534 u12 12),Z3586,(R Z7542 u104 104),(R Z534 u12 12)⟩,⟨Z1426,Z4490,Z1426,Z1426⟩,⟨(R u109 Z2313 109),Z5185,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u49 Z2895 49),(R Z6370 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z930,Z3793,(R (R Z7781 u44 44) u64 64),Z930⟩,⟨(R u93 Z1582 93),Z4700,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),Z5381,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3038,Z6592,Z3038,Z3038⟩⟩,⟨⟨Z1091,(R (R Z4067 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1819,(R (R Z4961 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u113 Z2616 113),Z5615,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3196,(R (R Z6805 u64 64) u68 68),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3258,(R Z6850 u68 68),(R u1 Z18 1)⟩,⟨Z1167,(R (R (R Z4096 u12 12) u76 76) u106 106),Z1167,Z1167⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z4982 u12 12) u76 76),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2665,(R Z5718 u106 106),Z2665,Z2665⟩⟩,⟨⟨(R Z269 u8 8),Z3430,Z7238,(R Z269 u8 8)⟩,⟨Z1348,Z4266,Z1348,Z1348⟩,⟨Z2189,Z5058,Z2189,Z2189⟩,⟨Z2794,(R Z6082 u70 70),Z2794,Z2794⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3644,(R (R Z7617 u44 44) u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1465 u76 76),Z4550,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2334 45),Z5262,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2961,Z6430,Z2961,Z2961⟩⟩,⟨⟨Z979,Z3843,(R Z7839 u64 64),Z979⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R (R Z4914 u12 12) u76 76) u106 106),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2518 113),Z5443,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z6638 u44 44),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3303,(R Z6913 u70 70),(R u1 Z36 1)⟩,⟨(R u88 Z1234 88),(R (R Z4117 u12 12) u76 76),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z1934,(R (R Z5000 u12 12) u76 76),Z1934,Z1934⟩,⟨(R u49 Z2693 49),Z5787,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3495,(R Z7291 u64 64),(R u65 Z441 65)⟩,⟨Z1376,(R Z4343 u106 106),Z1376,Z1376⟩,⟨Z2235,Z5096,Z2235,Z2235⟩,⟨(R u103 Z2829 103),Z6184,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z3707,(R Z7722 u64 64),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1494 93),Z4611,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),Z5315,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z2996 u106 106),Z6522,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z1004,Z3874,Z1004,Z1004⟩,⟨Z1735,(R (R Z4931 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u113 Z2551 113),(R Z5489 u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3093,Z6681,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3323,(R Z7027 u70 70),(R u1 Z90 1)⟩,⟨(R u29 Z1266 29),Z4170,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z1973 u70 70) u104 104),(R (R Z5018 u12 12) u76 76),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2749,Z5866,Z2749,Z2749⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3540,(R Z7500 u64 64),(R (R Z507 u76 76) u106 106)⟩,⟨Z1409,Z4435,Z1409,Z1409⟩,⟨(R (R Z2294 u76 76) u106 106),Z5156,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2867,Z6272,Z2867,Z2867⟩⟩,⟨⟨Z894,Z3758,(R Z7749 u44 44),Z894⟩,⟨(R u29 Z1510 29),(R Z4671 u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5360,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3021,Z6564,Z3021,Z3021⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4051 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1791 u39 39),(R (R Z4948 u12 12) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2588 49),Z5557,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6755 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3359,(R (R (R Z7157 u44 44) u64 64) u71 71),(R Z164 u8 8)⟩,⟨Z1322,Z4220,Z1322,Z1322⟩,⟨(R Z2051 u39 39),(R (R Z5042 u12 12) u76 76),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2775,(R (R Z6002 u44 44) u68 68),Z2775,Z2775⟩⟩,⟨⟨Z551,Z3595,(R Z7546 u44 44),Z551⟩,⟨(R Z1437 u12 12),Z4502,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2317 109),Z5197,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2916,Z6380,Z2916,Z2916⟩⟩,⟨⟨Z934,Z3799,(R (R Z7798 u44 44) u104 104),Z934⟩,⟨(R u93 Z1592 93),Z4712,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2497 49),Z5387,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3044,(R Z6600 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R Z1116 u24 24),(R (R Z4074 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1825,(R (R Z4965 u12 12) u76 76),Z1825,Z1825⟩,⟨Z2633,Z5644,Z2633,Z2633⟩,⟨Z3202,(R (R Z6811 u44 44) u68 68),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3263,(R (R Z6858 u68 68) u104 104),(R u65 Z22 65)⟩,⟨(R (R Z1173 u24 24) u31 31),(R (R Z4102 u12 12) u76 76),(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R Z1894 u39 39),(R (R Z4987 u12 12) u76 76),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2671,Z5723,Z2671,Z2671⟩⟩,⟨⟨(R Z321 u8 8),Z3455,Z7243,(R Z321 u8 8)⟩,⟨Z1355,Z4278,Z1355,Z1355⟩,⟨(R Z2210 u44 44),Z5068,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2808 u39 39),(R Z6120 u71 71),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z696,Z3651,(R Z7629 u64 64),Z696⟩,⟨(R u29 Z1477 29),Z4567,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),Z5267,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z2968,Z6444,Z2968,Z2968⟩⟩,⟨⟨Z984,Z3852,Z7846,Z984⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4918 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),Z5454,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3081,(R (R Z6651 u44 44) u64 64),Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3307,(R (R Z6958 u64 64) u70 70),(R u1 Z40 1)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z4122,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1940,(R (R (R Z5005 u12 12) u76 76) u106 106),Z1940,Z1940⟩,⟨(R u113 Z2714 113),Z5806,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z3501,Z7323,Z459⟩,⟨(R Z1383 u31 31),Z4350,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2239,Z5110,Z2239,Z2239⟩,⟨(R u103 Z2833 103),Z6212,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z3715,(R Z7731 u64 64),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1498 93),Z4618,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),Z5321,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3000,(R Z6530 u64 64),Z3000,Z3000⟩⟩,⟨⟨(R Z1014 u24 24),Z3878,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1751,(R (R Z4935 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u113 Z2555 113),Z5497,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3097,(R Z6686 u64 64),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3328,(R (R Z7046 u44 44) u71 71),(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),Z4186,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2015 103),(R (R Z5023 u12 12) u76 76),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2756,(R (R Z5956 u68 68) u70 70),Z2756,Z2756⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3566,(R Z7521 u64 64),(R (R Z511 u76 76) u106 106)⟩,⟨Z1413,Z4446,Z1413,Z1413⟩,⟨(R u45 Z2300 45),Z5163,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u88 Z2873 88),Z6288,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z908,Z3762,Z7760,Z908⟩,⟨(R u93 Z1532 93),Z4682,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2468 80),Z5367,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3029,(R Z6568 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4057 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1799,(R (R Z4952 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u113 Z2602 113),Z5579,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3158,(R Z6768 u68 68),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3382,(R (R Z7171 u64 64) u71 71),(R u1 Z195 1)⟩,⟨Z1328,Z4231,Z1328,Z1328⟩,⟨Z2083,(R (R Z5046 u12 12) u76 76),Z2083,Z2083⟩,⟨Z2779,(R Z6010 u68 68),Z2779,Z2779⟩⟩,⟨⟨Z557,Z3615,(R Z7560 u64 64),Z557⟩,⟨Z1441,Z4515,Z1441,Z1441⟩,⟨(R u109 Z2321 109),Z5206,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u113 Z2933 113),Z6392,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z953,Z3813,(R (R Z7807 u64 64) u104 104),Z953⟩,⟨Z1604,Z4720,Z1604,Z1604⟩,⟨(R u113 Z2506 113),Z5403,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3048,(R Z6610 u104 104),Z3048,Z3048⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z4079 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1834,(R (R Z4969 u12 12) u76 76),Z1834,Z1834⟩,⟨Z2647,Z5666,Z2647,Z2647⟩,⟨Z3208,(R (R Z6831 u68 68) u104 104),Z3208,Z3208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3233 u31 31) u64 64),(R Z6839 u68 68),(R u1 Z5 1)⟩,⟨(R u88 Z1134 88),(R (R Z4085 u12 12) u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1847,(R (R Z4975 u12 12) u76 76),Z1847,Z1847⟩,⟨Z2652,Z5694,Z2652,Z2652⟩⟩,⟨⟨Z255,Z3412,Z7211,Z255⟩,⟨Z1336,Z4250,Z1336,Z1336⟩,⟨(R Z2133 u106 106),(R (R Z5051 u12 12) u76 76),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2784,(R (R Z6028 u64 64) u68 68),Z2784,Z2784⟩⟩,⟨⟨(R Z562 u76 76),Z3620,Z7582,(R Z562 u76 76)⟩,⟨Z1454,Z4533,Z1454,Z1454⟩,⟨(R u109 Z2326 109),Z5218,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2949,Z6408,Z2949,Z2949⟩⟩,⟨⟨Z960,Z3825,(R Z7825 u44 44),Z960⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R Z4906 u12 12) u76 76),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2511 113),Z5410,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3054,(R (R Z6626 u64 64) u104 104),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3295,(R (R Z6873 u64 64) u68 68),(R u65 Z27 65)⟩,⟨(R u88 Z1183 88),(R (R Z4107 u12 12) u76 76),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z4992 u12 12) u76 76),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2677,Z5740,Z2677,Z2677⟩⟩,⟨⟨Z406,Z3463,(R Z7257 u104 104),Z406⟩,⟨Z1360,Z4310,Z1360,Z1360⟩,⟨Z2219,Z5083,Z2219,Z2219⟩,⟨Z2818,(R Z6148 u71 71),Z2818,Z2818⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z3665,(R (R Z7705 u44 44) u104 104),(R (R Z748 u16 16) u31 31)⟩,⟨(R u93 Z1487 93),Z4598,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2363 109),Z5300,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z2983,(R Z6504 u104 104),Z2983,Z2983⟩⟩,⟨⟨Z991,Z3858,Z991,Z991⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4923 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z5463,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3086,Z6664,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3315,(R (R Z6994 u44 44) u70 70),(R u1 Z45 1)⟩,⟨(R u88 (R u72 Z1246 72) 88),Z4134,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z1947,(R (R Z5010 u12 12) u76 76),Z1947,Z1947⟩,⟨Z2736,(R Z5843 u106 106),Z2736,Z2736⟩⟩,⟨⟨Z478,Z3512,(R (R Z7382 u44 44) u64 64),Z478⟩,⟨Z1395,Z4362,Z1395,Z1395⟩,⟨Z2276,Z5138,Z2276,Z2276⟩,⟨Z2846,Z6238,Z2846,Z2846⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3724,(R Z7740 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1503 29),(R Z4655 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2421 109),Z5342,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3006,(R Z6542 u44 44),Z3006,Z3006⟩⟩,⟨⟨(R u88 Z1022 88),Z3883,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1761,(R (R Z4940 u12 12) u76 76),Z1761,Z1761⟩,⟨Z2575,Z5502,Z2575,Z2575⟩,⟨Z3102,Z6704,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3339,(R (R Z7100 u44 44) u71 71),(R u65 Z128 65)⟩,⟨Z1307,Z4203,Z1307,Z1307⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R Z5028 u12 12) u76 76),(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R u103 (R Z2027 u71 71) 103) u104 104)⟩,⟨Z2768,(R Z5978 u68 68),Z2768,Z2768⟩⟩,⟨⟨Z530,Z3581,(R (R Z7539 u44 44) u104 104),Z530⟩,⟨Z1420,Z4470,Z1420,Z1420⟩,⟨(R u45 Z2306 45),Z5182,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u88 Z2884 88),Z6358,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z927,Z3769,(R Z7770 u104 104),Z927⟩,⟨Z1552,Z4690,Z1552,Z1552⟩,⟨(R u80 Z2480 80),Z5376,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3034,Z6582,Z3034,Z3034⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4063 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1810 103),(R (R Z4957 u12 12) u76 76),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2613 113),Z5608,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R Z3182 u64 64),(R (R Z6799 u44 44) u68 68),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3244,(R (R Z6847 u64 64) u68 68),(R u1 Z11 1)⟩,⟨Z1160,(R (R (R Z4093 u12 12) u76 76) u106 106),Z1160,Z1160⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z4979 u12 12) u76 76),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2660,Z5708,Z2660,Z2660⟩⟩,⟨⟨Z266,Z3425,(R Z7220 u44 44),Z266⟩,⟨Z1345,Z4254,Z1345,Z1345⟩,⟨(R Z2157 u44 44),(R (R Z5055 u12 12) u76 76),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2789,(R Z6068 u70 70),Z2789,Z2789⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3639,(R Z7608 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1462 u76 76),Z4539,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2331 45),Z5255,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2957,(R Z6424 u44 44),Z2957,Z2957⟩⟩,⟨⟨Z970,Z3830,(R (R Z7831 u44 44) u64 64),Z970⟩,⟨(R u88 Z1643 88),(R (R Z4910 u12 12) u76 76),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2515 113),Z5433,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z6632 u44 44),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3299,(R (R Z6884 u70 70) u71 71),(R u65 Z32 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R (R Z4113 u12 12) u76 76),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1928,(R (R Z4997 u12 12) u76 76),Z1928,Z1928⟩,⟨Z2681,Z5752,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z421 1),Z3489,(R Z7274 u44 44),(R u1 Z421 1)⟩,⟨Z1370,Z4334,Z1370,Z1370⟩,⟨Z2225,Z5092,Z2225,Z2225⟩,⟨(R u103 Z2823 103),Z6172,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z3675,(R Z7715 u44 44),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1491 93),Z4603,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,Z5309,Z2382,Z2382⟩,⟨(R Z2993 u106 106),Z6514,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z998,Z3866,Z998,Z998⟩,⟨Z1723,(R (R Z4927 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u49 Z2532 49),Z5478,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3090,Z6674,Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3319,(R (R Z7017 u44 44) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨(R u29 Z1255 29),Z4155,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,(R (R Z5015 u12 12) u76 76),Z1967,Z1967⟩,⟨Z2745,Z5860,Z2745,Z2745⟩⟩,⟨⟨Z491,Z3531,(R Z7494 u44 44),Z491⟩,⟨Z1406,Z4386,Z1406,Z1406⟩,⟨(R (R Z2291 u76 76) u106 106),Z5146,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6256,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3739,(R Z7746 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1507 29),(R Z4662 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z5354,Z2435,Z2435⟩,⟨Z3016,Z6552,Z3016,Z3016⟩⟩,⟨⟨Z1030,(R (R Z3899 u12 12) u76 76),Z1030,Z1030⟩,⟨(R Z1787 u39 39),(R (R (R Z4945 u12 12) u76 76) u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2579 49),Z5522,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z6741 u44 44) u68 68) u71 71),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z151,Z3353,(R (R (R Z7145 u44 44) u71 71) u104 104),Z151⟩,⟨Z1316,Z4215,Z1316,Z1316⟩,⟨Z2042,(R (R (R Z5039 u12 12) u76 76) u106 106),Z2042,Z2042⟩,⟨Z2772,(R Z5992 u68 68),Z2772,Z2772⟩⟩,⟨⟨(R Z536 u12 12),Z3589,(R Z7543 u104 104),(R Z536 u12 12)⟩,⟨Z1428,Z4491,Z1428,Z1428⟩,⟨(R u109 Z2314 109),Z5187,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u49 Z2902 49),(R Z6372 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z931,Z3794,(R Z7786 u64 64),Z931⟩,⟨(R u93 Z1583 93),Z4702,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2493 49),(R Z5383 u106 106),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3041,Z6596,Z3041,Z3041⟩⟩,⟨⟨Z1095,(R (R Z4069 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1821,(R (R Z4962 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z5616,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3199,(R Z6807 u68 68),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3259,(R (R Z6855 u64 64) u68 68),(R u65 Z19 65)⟩,⟨(R (R Z1169 u24 24) u31 31),(R (R Z4098 u12 12) u76 76),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z1871,(R (R (R Z4984 u12 12) u76 76) u106 106),Z1871,Z1871⟩,⟨Z2668,Z5719,Z2668,Z2668⟩⟩,⟨⟨(R Z270 u8 8),Z3451,Z7239,(R Z270 u8 8)⟩,⟨Z1349,Z4270,Z1349,Z1349⟩,⟨Z2203,Z5059,Z2203,Z2203⟩,⟨Z2796,(R Z6084 u70 70),Z2796,Z2796⟩⟩,⟨⟨Z671,Z3645,(R Z7622 u64 64),Z671⟩,⟨(R u29 Z1470 29),Z4551,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2335 45),Z5263,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2962,Z6432,Z2962,Z2962⟩⟩,⟨⟨Z980,Z3847,(R Z7841 u64 64),Z980⟩,⟨(R u88 Z1650 88),(R (R Z4915 u12 12) u76 76),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2519 113),Z5448,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z6642 u44 44),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3304,(R (R Z6916 u64 64) u70 70),(R u1 Z37 1)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R (R Z4118 u12 12) u76 76),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1936,(R (R Z5001 u12 12) u76 76),Z1936,Z1936⟩,⟨Z2705,Z5788,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z446 65),Z3496,Z7309,(R u65 Z446 65)⟩,⟨Z1380,Z4346,Z1380,Z1380⟩,⟨Z2236,Z5097,Z2236,Z2236⟩,⟨(R u103 Z2830 103),Z6190,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z3708,Z7725,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1495 93),Z4612,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),Z5316,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z2997 u106 106),Z6524,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z1005,Z3875,Z1005,Z1005⟩,⟨Z1736,(R (R Z4932 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u113 Z2552 113),(R Z5492 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3094,Z6682,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3325,(R Z7029 u70 70),(R u1 Z91 1)⟩,⟨Z1278,Z4174,Z1278,Z1278⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R Z5019 u12 12) u76 76),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2750,(R Z5922 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3542,(R Z7514 u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨Z1410,(R Z4442 u106 106),Z1410,Z1410⟩,⟨(R u45 Z2297 45),(R Z5158 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2868,Z6274,Z2868,Z2868⟩⟩,⟨⟨Z900,Z3759,(R Z7752 u44 44),Z900⟩,⟨(R u93 Z1527 93),(R Z4672 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5363,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3023,(R Z6565 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z4054 u12 12) u76 76),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z1796 103),(R (R Z4949 u12 12) u76 76),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2589 49),(R Z5567 u106 106),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6756 u68 68) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3372,(R (R Z7162 u64 64) u71 71),(R Z165 u12 12)⟩,⟨Z1323,(R Z4227 u106 106),Z1323,Z1323⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5043 u12 12) u76 76),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2776,(R (R Z6004 u44 44) u68 68),Z2776,Z2776⟩⟩,⟨⟨Z554,Z3596,(R (R Z7551 u44 44) u64 64),Z554⟩,⟨(R Z1438 u12 12),Z4503,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2318 109),Z5203,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u113 Z2921 113),Z6382,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z936,Z3800,(R (R Z7799 u44 44) u104 104),Z936⟩,⟨(R u93 Z1593 93),Z4714,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2498 49),Z5388,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3045,(R (R Z6602 u44 44) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R Z1117 u24 24),(R (R Z4075 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1828,(R (R Z4966 u12 12) u76 76),Z1828,Z1828⟩,⟨Z2636,Z5645,Z2636,Z2636⟩,⟨Z3205,(R Z6812 u68 68),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3291,(R (R (R Z6862 u64 64) u68 68) u104 104),(R u65 Z23 65)⟩,⟨(R u88 Z1175 88),(R (R Z4103 u12 12) u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z4988 u12 12) u76 76),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2672,Z5724,Z2672,Z2672⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3456,(R Z7247 u64 64),(R (R Z322 u8 8) u39 39)⟩,⟨Z1356,Z4290,Z1356,Z1356⟩,⟨(R Z2211 u44 44),Z5069,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2810 u39 39),(R Z6128 u71 71),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u80 Z710 80),Z3652,(R Z7689 u104 104),(R u80 Z710 80)⟩,⟨(R (R u29 Z1483 29) u31 31),Z4587,(R (R u29 Z1483 29) u31 31),(R (R u29 Z1483 29) u31 31)⟩,⟨(R u45 Z2339 45),Z5273,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z2970,(R Z6446 u64 64),Z2970,Z2970⟩⟩,⟨⟨Z985,Z3854,(R Z7847 u64 64),Z985⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4919 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z5458,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3082,(R (R Z6652 u44 44) u64 64),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3311,(R Z6966 u70 70),(R u1 Z41 1)⟩,⟨(R u88 Z1240 88),Z4123,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1941,(R (R Z5006 u12 12) u76 76),Z1941,Z1941⟩,⟨(R u113 Z2719 113),Z5811,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z465,Z3503,(R Z7331 u64 64),Z465⟩,⟨Z1388,Z4352,Z1388,Z1388⟩,⟨Z2240,Z5114,Z2240,Z2240⟩,⟨Z2835,Z6214,Z2835,Z2835⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z3716,(R Z7732 u64 64),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1499 93),Z4619,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5322,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3002,(R Z6532 u64 64),Z3002,Z3002⟩⟩,⟨⟨(R Z1015 u24 24),Z3879,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1754,(R (R Z4936 u12 12) u76 76),Z1754,Z1754⟩,⟨(R u113 Z2556 113),Z5498,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3098,(R Z6688 u64 64),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3331,(R Z7048 u71 71),(R u1 Z101 1)⟩,⟨(R u93 Z1292 93),Z4187,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2020 103),(R (R Z5024 u12 12) u76 76),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2757,(R (R Z5960 u68 68) u71 71),Z2757,Z2757⟩⟩,⟨⟨Z512,Z3572,(R Z7523 u104 104),Z512⟩,⟨Z1414,Z4447,Z1414,Z1414⟩,⟨(R u45 Z2301 45),Z5164,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u88 Z2875 88),(R Z6291 u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z920,Z3763,Z7761,Z920⟩,⟨(R u93 Z1533 93),Z4683,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2471 80),Z5368,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3030,(R Z6572 u104 104),Z3030,Z3030⟩⟩,⟨⟨Z1065,(R (R Z4058 u12 12) u76 76),Z1065,Z1065⟩,⟨Z1800,(R (R Z4953 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u113 Z2603 113),Z5588,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3176,(R Z6770 u68 68),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3384,(R (R Z7172 u64 64) u71 71),(R u1 Z200 1)⟩,⟨Z1329,Z4234,Z1329,Z1329⟩,⟨(R u45 Z2084 45),(R (R Z5047 u12 12) u76 76),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2780,(R Z6012 u68 68),Z2780,Z2780⟩⟩,⟨⟨Z558,Z3616,(R Z7563 u64 64),Z558⟩,⟨Z1443,Z4518,Z1443,Z1443⟩,⟨(R u109 Z2322 109),Z5207,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u113 Z2934 113),Z6396,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z954,Z3820,(R Z7810 u104 104),Z954⟩,⟨Z1606,Z4726,Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z5406,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3049,(R Z6612 u104 104),Z3049,Z3049⟩⟩,⟨⟨(R u88 Z1122 88),(R (R Z4081 u12 12) u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1837,(R (R Z4970 u12 12) u76 76),Z1837,Z1837⟩,⟨Z2648,Z5668,Z2648,Z2648⟩,⟨Z3209,(R (R Z6832 u44 44) u68 68),Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3234 u31 31) u64 64),(R (R Z6840 u68 68) u104 104),(R u1 Z6 1)⟩,⟨(R u88 Z1136 88),(R (R Z4086 u12 12) u76 76),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1852,(R (R Z4976 u12 12) u76 76),Z1852,Z1852⟩,⟨Z2653,Z5702,Z2653,Z2653⟩⟩,⟨⟨Z256,Z3413,(R Z7214 u64 64),Z256⟩,⟨Z1341,Z4251,Z1341,Z1341⟩,⟨Z2145,(R (R Z5052 u12 12) u76 76),Z2145,Z2145⟩,⟨Z2785,(R Z6052 u70 70),Z2785,Z2785⟩⟩,⟨⟨(R Z563 u76 76),Z3632,Z7583,(R Z563 u76 76)⟩,⟨Z1457,Z4534,Z1457,Z1457⟩,⟨(R u109 Z2328 109),Z5219,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2950,Z6412,Z2950,Z2950⟩⟩,⟨⟨Z962,Z3826,(R (R Z7826 u44 44) u64 64),Z962⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R Z4907 u12 12) u76 76),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2512 113),Z5411,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3056,(R (R Z6627 u64 64) u104 104),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3296,(R Z6876 u68 68),(R u65 Z28 65)⟩,⟨Z1187,(R (R Z4110 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1924,(R (R Z4993 u12 12) u76 76),Z1924,Z1924⟩,⟨Z2678,Z5741,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z408 1),Z3465,(R Z7268 u104 104),(R u1 Z408 1)⟩,⟨Z1362,Z4314,Z1362,Z1362⟩,⟨Z2220,Z5087,Z2220,Z2220⟩,⟨(R u103 Z2819 103),(R Z6150 u71 71),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u80 Z756 80),Z3668,(R (R Z7711 u64 64) u104 104),(R u80 Z756 80)⟩,⟨(R u93 Z1488 93),Z4599,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),Z5301,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z2985,(R Z6508 u44 44),Z2985,Z2985⟩⟩,⟨⟨Z992,Z3860,Z992,Z992⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4924 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),Z5464,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3087,Z6668,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3316,(R (R Z7000 u64 64) u70 70),(R u65 Z69 65)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z4146,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z1949,(R (R Z5011 u12 12) u76 76),Z1949,Z1949⟩,⟨Z2737,(R Z5844 u106 106),Z2737,Z2737⟩⟩,⟨⟨(R Z480 u12 12),Z3517,Z7390,(R Z480 u12 12)⟩,⟨Z1396,Z4366,Z1396,Z1396⟩,⟨Z2285,Z5139,Z2285,Z2285⟩,⟨Z2852,Z6244,Z2852,Z2852⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3733,(R (R Z7741 u44 44) u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1504 29),(R Z4656 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5349,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3009,(R Z6544 u44 44),Z3009,Z3009⟩⟩,⟨⟨Z1024,Z3884,Z1024,Z1024⟩,⟨(R Z1762 u106 106),(R (R Z4941 u12 12) u76 76),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2576 49),Z5504,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3103,(R Z6708 u64 64),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3341,(R (R Z7106 u64 64) u71 71),(R u65 Z129 65)⟩,⟨Z1309,Z4206,Z1309,Z1309⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u104 104),(R (R (R Z5036 u12 12) u76 76) u106 106),(R (R u103 (R Z2028 u71 71) 103) u104 104),(R (R u103 (R Z2028 u71 71) 103) u104 104)⟩,⟨Z2769,(R Z5980 u68 68),Z2769,Z2769⟩⟩,⟨⟨Z531,Z3582,(R Z7540 u104 104),Z531⟩,⟨Z1422,Z4471,Z1422,Z1422⟩,⟨(R u45 Z2307 45),Z5183,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z2887 u104 104),Z6360,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z928,Z3773,(R (R Z7775 u64 64) u104 104),Z928⟩,⟨(R u93 Z1580 93),Z4691,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2482 u104 104),Z5379,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3035,Z6584,Z3035,Z3035⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4065 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1815,(R (R (R Z4959 u12 12) u76 76) u106 106),Z1815,Z1815⟩,⟨(R u113 Z2614 113),Z5611,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3183,(R Z6800 u68 68),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3246,(R (R Z6848 u68 68) u104 104),(R u1 Z15 1)⟩,⟨Z1161,(R (R (R Z4094 u12 12) u76 76) u106 106),Z1161,Z1161⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z4980 u12 12) u76 76),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2662,Z5715,Z2662,Z2662⟩⟩,⟨⟨Z267,Z3427,Z7222,Z267⟩,⟨Z1346,Z4258,Z1346,Z1346⟩,⟨(R Z2158 u44 44),(R (R Z5056 u12 12) u76 76),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2791,(R (R Z6072 u70 70) u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3641,(R (R Z7611 u64 64) u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1463 u76 76),Z4546,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2332 45),Z5258,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2958,Z6426,Z2958,Z2958⟩⟩,⟨⟨Z971,Z3832,(R (R Z7832 u44 44) u64 64),Z971⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z4911 u12 12) u76 76),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2516 113),Z5434,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3074 u64 64),(R Z6634 u44 44),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3301,(R (R Z6896 u70 70) u71 71),(R u65 Z34 65)⟩,⟨(R u88 Z1231 88),(R (R Z4114 u12 12) u76 76),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1930,(R (R Z4998 u12 12) u76 76),Z1930,Z1930⟩,⟨(R u49 Z2682 49),Z5760,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3491,Z7283,(R u65 Z434 65)⟩,⟨Z1374,Z4335,Z1374,Z1374⟩,⟨Z2230,Z5093,Z2230,Z2230⟩,⟨(R u103 Z2827 103),Z6180,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u80 Z806 80),Z3677,(R Z7716 u44 44),(R u80 Z806 80)⟩,⟨(R u93 Z1492 93),Z4604,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z5310,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z2994,Z6516,Z2994,Z2994⟩⟩,⟨⟨Z999,Z3868,Z999,Z999⟩,⟨Z1729,(R (R Z4928 u12 12) u76 76),Z1729,Z1729⟩,⟨(R u113 Z2549 113),Z5479,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3091,Z6676,Z3091,Z3091⟩⟩⟩,⟨⟨⟨Z88,Z3320,(R (R (R Z7021 u44 44) u64 64) u70 70),Z88⟩,⟨(R u29 Z1260 29),Z4156,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z1971 u104 104),(R (R Z5016 u12 12) u76 76),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2747,Z5862,Z2747,Z2747⟩⟩,⟨⟨Z502,Z3536,Z7495,Z502⟩,⟨Z1407,Z4402,Z1407,Z1407⟩,⟨(R (R Z2292 u76 76) u106 106),Z5147,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6260,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3741,(R (R Z7747 u64 64) u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1508 29),(R Z4663 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5357,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3018,Z6556,Z3018,Z3018⟩⟩,⟨⟨(R u88 Z1033 88),(R (R Z4049 u12 12) u76 76),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1788 u39 39),(R (R Z4946 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2586 49),Z5537,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z6747 u64 64) u68 68) u71 71),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3355,(R (R (R Z7151 u64 64) u71 71) u104 104),(R (R Z162 u8 8) u12 12)⟩,⟨Z1317,Z4218,Z1317,Z1317⟩,⟨Z2044,(R (R (R Z5040 u12 12) u76 76) u106 106),Z2044,Z2044⟩,⟨Z2773,(R Z5996 u68 68),Z2773,Z2773⟩⟩,⟨⟨(R Z537 u12 12),Z3591,(R Z7544 u104 104),(R Z537 u12 12)⟩,⟨Z1431,Z4494,Z1431,Z1431⟩,⟨(R u109 Z2315 109),Z5193,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u49 Z2907 49),(R Z6376 u44 44),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z932,Z3795,Z7789,Z932⟩,⟨(R u93 Z1590 93),Z4707,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2494 49),Z5384,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3042,(R Z6598 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z1105,(R (R Z4070 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1822,(R (R Z4963 u12 12) u76 76),Z1822,Z1822⟩,⟨Z2626,(R Z5633 u106 106),Z2626,Z2626⟩,⟨Z3200,(R Z6809 u68 68),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3260,(R (R (R Z6856 u44 44) u68 68) u104 104),(R u65 Z20 65)⟩,⟨(R (R Z1170 u24 24) u31 31),(R (R Z4099 u12 12) u76 76),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R u45 Z1879 45),(R (R Z4985 u12 12) u76 76),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2669,Z5721,Z2669,Z2669⟩⟩,⟨⟨Z314,Z3452,(R Z7240 u104 104),Z314⟩,⟨Z1353,Z4274,Z1353,Z1353⟩,⟨Z2205,Z5060,Z2205,Z2205⟩,⟨Z2802,(R Z6092 u70 70),Z2802,Z2802⟩⟩,⟨⟨(R Z694 u16 16),Z3647,Z7625,(R Z694 u16 16)⟩,⟨(R u29 Z1471 29),Z4552,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2336 45),Z5265,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z2964,Z6436,Z2964,Z2964⟩⟩,⟨⟨Z982,Z3848,(R Z7842 u64 64),Z982⟩,⟨(R u80 Z1651 80),(R (R Z4916 u12 12) u76 76),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2521 113),Z5451,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3079,(R Z6644 u44 44),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3305,(R (R Z6951 u70 70) u104 104),(R u1 Z38 1)⟩,⟨(R u88 (R u72 Z1237 72) 88),(R (R Z4119 u12 12) u76 76),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z1937,(R (R Z5002 u12 12) u76 76),Z1937,Z1937⟩,⟨(R u113 Z2708 113),(R Z5799 u106 106),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3498,(R Z7312 u104 104),(R u65 Z447 65)⟩,⟨(R Z1381 u31 31),Z4347,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2237,Z5099,Z2237,Z2237⟩,⟨Z2831,Z6192,Z2831,Z2831⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z3710,(R Z7726 u64 64),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1496 93),Z4614,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),Z5317,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z2998 u106 106),Z6526,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z1009,Z3876,Z1009,Z1009⟩,⟨Z1737,(R (R Z4933 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u113 Z2553 113),Z5494,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3095,Z6683,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3326,(R (R Z7030 u64 64) u70 70),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),Z4179,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1975 u70 70),(R (R Z5020 u12 12) u76 76),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2753,Z5938,Z2753,Z2753⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3557,Z7516,(R (R Z509 u76 76) u106 106)⟩,⟨Z1411,(R Z4443 u106 106),Z1411,Z1411⟩,⟨(R u45 Z2298 45),Z5160,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u88 Z2870 88),Z6276,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z906,Z3760,(R (R Z7753 u44 44) u64 64),Z906⟩,⟨(R u93 Z1530 93),Z4675,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5364,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3026,(R Z6566 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4055 u12 12) u76 76),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z1797 103),(R (R Z4950 u12 12) u76 76),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2590 49),Z5577,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6760 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3373,(R Z7165 u71 71),(R (R Z166 u8 8) u12 12)⟩,⟨Z1324,(R Z4228 u106 106),Z1324,Z1324⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5044 u12 12) u76 76),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2777,(R Z6006 u68 68),Z2777,Z2777⟩⟩,⟨⟨Z555,Z3613,(R Z7556 u64 64),Z555⟩,⟨(R Z1439 u12 12),Z4506,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2319 109),Z5204,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u113 Z2927 113),Z6384,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z941,Z3801,(R (R Z7801 u44 44) u104 104),Z941⟩,⟨(R u93 Z1594 93),Z4715,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2502 49),Z5389,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3046,(R (R Z6604 u44 44) u104 104),Z3046,Z3046⟩⟩,⟨⟨(R Z1118 u24 24),(R (R Z4077 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1830,(R (R Z4967 u12 12) u76 76),Z1830,Z1830⟩,⟨Z2645,Z5654,Z2645,Z2645⟩,⟨Z3206,(R Z6813 u68 68),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3292,(R (R Z6863 u44 44) u68 68),(R u65 Z24 65)⟩,⟨(R u88 Z1178 88),(R (R Z4104 u12 12) u76 76),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u109 Z1905 109),(R (R Z4989 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2674,(R Z5732 u106 106),Z2674,Z2674⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3458,Z7248,(R (R Z323 u8 8) u39 39)⟩,⟨Z1357,Z4294,Z1357,Z1357⟩,⟨(R Z2212 u44 44),Z5071,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2813 u39 39),(R Z6136 u71 71),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z722 u70 70),Z3654,(R Z7690 u44 44),(R Z722 u70 70)⟩,⟨(R u93 Z1484 93),(R Z4594 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),(R Z5292 u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z2973,(R Z6448 u64 64),Z2973,Z2973⟩⟩,⟨⟨Z986,Z3855,(R Z7848 u64 64),Z986⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4920 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z5459,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3083,Z6654,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3312,(R (R Z6970 u64 64) u70 70),(R u1 Z42 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4126,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1943,(R (R Z5007 u12 12) u76 76),Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z5814,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z466,Z3505,(R Z7346 u44 44),Z466⟩,⟨Z1391,Z4354,Z1391,Z1391⟩,⟨Z2241,Z5127,Z2241,Z2241⟩,⟨Z2840,Z6224,Z2840,Z2840⟩⟩,⟨⟨Z830,Z3718,(R Z7733 u104 104),Z830⟩,⟨Z1500,Z4620,Z1500,Z1500⟩,⟨(R u109 Z2411 109),Z5325,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3003,Z6536,Z3003,Z3003⟩⟩,⟨⟨(R u88 Z1016 88),Z3880,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1757,(R (R Z4937 u12 12) u76 76),Z1757,Z1757⟩,⟨(R u113 Z2557 113),Z5499,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3099,Z6692,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3333,(R (R Z7052 u64 64) u71 71),(R u1 Z102 1)⟩,⟨(R u93 Z1293 93),Z4188,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5025 u12 12) u76 76),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2762,(R Z5968 u68 68),Z2762,Z2762⟩⟩,⟨⟨Z524,Z3574,(R Z7530 u64 64),Z524⟩,⟨Z1415,Z4458,Z1415,Z1415⟩,⟨(R u45 Z2302 45),(R Z5173 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2877,(R Z6292 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z922,Z3764,(R Z7762 u64 64),Z922⟩,⟨(R u93 Z1534 93),Z4685,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2473,Z5371,Z2473,Z2473⟩,⟨Z3031,(R Z6574 u44 44),Z3031,Z3031⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4059 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1801,(R (R Z4954 u12 12) u76 76),Z1801,Z1801⟩,⟨(R u113 Z2604 113),Z5595,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R Z3179 u64 64),(R Z6793 u68 68),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3385,Z7202,(R u1 Z201 1)⟩,⟨Z1330,Z4239,Z1330,Z1330⟩,⟨(R u109 Z2121 109),(R (R Z5048 u12 12) u76 76),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2781,(R Z6016 u68 68),Z2781,Z2781⟩⟩,⟨⟨(R Z559 u76 76),Z3617,Z7579,(R Z559 u76 76)⟩,⟨Z1446,Z4519,Z1446,Z1446⟩,⟨(R u109 Z2323 109),Z5208,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u113 Z2939 113),(R Z6398 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z955,Z3821,(R (R Z7811 u64 64) u104 104),Z955⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z4732,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u113 Z2508 113),Z5407,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3050,(R Z6616 u104 104),Z3050,Z3050⟩⟩,⟨⟨(R u88 Z1125 88),(R (R Z4082 u12 12) u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1839 u44 44),(R (R (R Z4972 u12 12) u76 76) u106 106),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2649,Z5669,Z2649,Z2649⟩,⟨Z3211,(R Z6833 u68 68),Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3235 u31 31) u64 64),(R (R Z6841 u44 44) u68 68),(R u1 Z7 1)⟩,⟨(R Z1146 u70 70),(R (R Z4087 u12 12) u76 76),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1858,(R (R Z4977 u12 12) u76 76),Z1858,Z1858⟩,⟨Z2654,Z5704,Z2654,Z2654⟩⟩,⟨⟨Z264,Z3417,Z7216,Z264⟩,⟨Z1343,Z4252,Z1343,Z1343⟩,⟨Z2146,(R (R Z5053 u12 12) u76 76),Z2146,Z2146⟩,⟨Z2786,(R Z6060 u70 70),Z2786,Z2786⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3633,(R Z7587 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1460 u76 76),Z4535,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2329,Z5220,Z2329,Z2329⟩,⟨Z2952,Z6416,Z2952,Z2952⟩⟩,⟨⟨Z967,Z3827,(R (R Z7829 u44 44) u64 64),Z967⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z4908 u12 12) u76 76),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2513 113),Z5417,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3061,(R (R Z6628 u64 64) u104 104),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3297,(R (R Z6877 u64 64) u68 68),(R u65 Z29 65)⟩,⟨(R Z1200 u71 71),(R (R Z4111 u12 12) u76 76),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z1925,(R (R (R Z4995 u12 12) u76 76) u106 106),Z1925,Z1925⟩,⟨Z2679,Z5742,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z414 1),Z3467,(R Z7272 u44 44),(R u1 Z414 1)⟩,⟨Z1368,Z4318,Z1368,Z1368⟩,⟨Z2223,Z5090,Z2223,Z2223⟩,⟨(R u103 Z2821 103),(R (R Z6167 u64 64) u71 71),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u80 Z757 80),Z3671,(R Z7712 u44 44),(R u80 Z757 80)⟩,⟨(R u93 Z1489 93),Z4600,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2365 109),Z5302,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z2987,Z6510,Z2987,Z2987⟩⟩,⟨⟨Z993,Z3861,Z993,Z993⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4925 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),Z5471,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3088,(R Z6670 u64 64),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3317,(R (R (R Z7009 u44 44) u70 70) u104 104),(R u65 Z70 65)⟩,⟨(R u88 Z1249 88),Z4151,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z1950,(R (R Z5012 u12 12) u76 76),Z1950,Z1950⟩,⟨Z2742,(R Z5846 u106 106),Z2742,Z2742⟩⟩,⟨⟨(R Z481 u12 12),Z3527,Z7490,(R Z481 u12 12)⟩,⟨Z1402,Z4367,Z1402,Z1402⟩,⟨(R Z2289 u106 106),Z5142,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z2861 u64 64),Z6250,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3735,(R Z7742 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),(R Z4659 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5352,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3011,Z6548,Z3011,Z3011⟩⟩,⟨⟨(R u88 Z1026 88),Z3885,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1763 u106 106),(R (R Z4942 u12 12) u76 76),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2577 49),Z5505,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3104,(R Z6712 u64 64),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3351,(R (R Z7127 u64 64) u71 71),(R u65 Z130 65)⟩,⟨Z1310,Z4210,Z1310,Z1310⟩,⟨(R u103 (R Z2029 u71 71) 103),(R (R (R Z5037 u12 12) u76 76) u106 106),(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,⟨Z2770,(R Z5986 u68 68),Z2770,Z2770⟩⟩,⟨⟨(R Z533 u12 12),Z3585,(R Z7541 u104 104),(R Z533 u12 12)⟩,⟨Z1424,(R Z4487 u106 106),Z1424,Z1424⟩,⟨(R u45 Z2312 45),Z5184,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2893,Z6368,Z2893,Z2893⟩⟩,⟨⟨Z929,Z3774,(R Z7776 u44 44),Z929⟩,⟨(R u93 Z1581 93),Z4692,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),Z5380,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3037,Z6588,Z3037,Z3037⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z4066 u12 12) u76 76),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1818,(R (R Z4960 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z5614,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3195,(R Z6801 u68 68),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3247,(R (R Z6849 u44 44) u68 68),(R u1 Z16 1)⟩,⟨Z1164,(R (R (R Z4095 u12 12) u76 76) u106 106),Z1164,Z1164⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z4981 u12 12) u76 76),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2663,Z5716,Z2663,Z2663⟩⟩,⟨⟨(R Z268 u8 8),Z3428,Z7223,(R Z268 u8 8)⟩,⟨Z1347,Z4262,Z1347,Z1347⟩,⟨(R Z2159 u44 44),Z5057,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2792,(R Z6080 u70 70),Z2792,Z2792⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3642,(R Z7612 u44 44),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1464 u76 76),Z4547,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2333 45),Z5259,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2959,Z6428,Z2959,Z2959⟩⟩,⟨⟨Z972,Z3833,Z7835,Z972⟩,⟨(R u88 Z1647 88),(R (R Z4912 u12 12) u76 76),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2517 113),Z5441,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z6636 u44 44),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3302,(R Z6904 u70 70),Z35⟩,⟨(R u88 (R u72 Z1233 72) 88),(R (R Z4115 u12 12) u76 76),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z1931,(R (R Z4999 u12 12) u76 76),Z1931,Z1931⟩,⟨(R u49 Z2687 49),Z5785,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3493,Z7285,(R u65 Z440 65)⟩,⟨Z1375,(R Z4342 u106 106),Z1375,Z1375⟩,⟨Z2231,(R Z5095 u106 106),Z2231,Z2231⟩,⟨Z2828,Z6182,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z807 80),Z3691,(R (R Z7717 u44 44) u64 64),(R u80 Z807 80)⟩,⟨(R u93 Z1493 93),Z4606,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),Z5312,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z2995 u106 106),Z6520,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z1003,Z3873,Z1003,Z1003⟩,⟨Z1730,(R (R (R Z4930 u12 12) u76 76) u106 106),Z1730,Z1730⟩,⟨(R u113 Z2550 113),(R Z5488 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3092,Z6680,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3321,(R (R Z7026 u64 64) u70 70),(R u1 Z89 1)⟩,⟨(R u29 Z1261 29),(R Z4163 u106 106),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z5017 u12 12) u76 76),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2748,Z5865,Z2748,Z2748⟩⟩,⟨⟨(R Z506 u76 76),Z3538,Z7496,(R Z506 u76 76)⟩,⟨Z1408,Z4427,Z1408,Z1408⟩,⟨(R Z2293 u76 76),Z5155,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6268 u44 44),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z883,Z3756,(R Z7748 u44 44),Z883⟩,⟨(R u29 Z1509 29),(R Z4667 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5358,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3020,Z6560,Z3020,Z3020⟩⟩,⟨⟨(R Z1039 u68 68),(R (R Z4050 u12 12) u76 76),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1789,(R (R Z4947 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z5550,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6754 u68 68),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3357,(R (R Z7156 u44 44) u71 71),(R (R Z163 u8 8) u12 12)⟩,⟨Z1321,Z4219,Z1321,Z1321⟩,⟨Z2047,(R (R (R Z5041 u12 12) u76 76) u106 106),Z2047,Z2047⟩,⟨Z2774,(R (R Z6000 u68 68) u104 104),Z2774,Z2774⟩⟩,⟨⟨Z550,Z3594,(R (R Z7545 u64 64) u104 104),Z550⟩,⟨(R Z1434 u12 12),Z4499,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2316 109),Z5196,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u49 Z2908 49),Z6378,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z933,Z3797,(R (R Z7797 u44 44) u104 104),Z933⟩,⟨(R u93 Z1591 93),Z4711,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2496 49),Z5386,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3043,(R Z6599 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z1114,(R (R Z4071 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1824,(R (R Z4964 u12 12) u76 76),Z1824,Z1824⟩,⟨Z2628,Z5641,Z2628,Z2628⟩,⟨Z3201,(R (R Z6810 u68 68) u104 104),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3261,(R (R Z6857 u68 68) u104 104),(R u65 Z21 65)⟩,⟨(R (R Z1172 u24 24) u31 31),(R (R Z4101 u12 12) u76 76),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R u45 Z1880 45),(R (R Z4986 u12 12) u76 76),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2670,Z5722,Z2670,Z2670⟩⟩,⟨⟨Z317,Z3454,Z7242,Z317⟩,⟨Z1354,Z4277,Z1354,Z1354⟩,⟨Z2209,(R Z5066 u106 106),Z2209,Z2209⟩,⟨Z2805,(R (R Z6100 u64 64) u70 70),Z2805,Z2805⟩⟩,⟨⟨(R Z695 u16 16),Z3649,(R Z7626 u64 64),(R Z695 u16 16)⟩,⟨(R u29 Z1472 29),Z4565,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2337 45),Z5266,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2965,Z6440,Z2965,Z2965⟩⟩,⟨⟨Z983,Z3850,Z7844,Z983⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R Z4917 u12 12) u76 76),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨Z2522,Z5452,Z2522,Z2522⟩,⟨Z3080,(R Z6648 u44 44),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3306,(R Z6954 u70 70),(R u1 Z39 1)⟩,⟨(R u88 Z1238 88),(R (R Z4120 u12 12) u76 76),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1939,(R (R Z5003 u12 12) u76 76),Z1939,Z1939⟩,⟨(R u113 Z2713 113),(R Z5800 u106 106),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,Z3500,Z7321,Z455⟩,⟨(R Z1382 u31 31),Z4349,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2238,Z5100,Z2238,Z2238⟩,⟨(R u103 Z2832 103),(R Z6206 u44 44),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z3712,(R Z7729 u64 64),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1497 93),Z4616,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2398 45),Z5318,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z2999,Z6528,Z2999,Z2999⟩⟩,⟨⟨(R Z1011 u24 24),Z3877,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1750,(R (R Z4934 u12 12) u76 76),Z1750,Z1750⟩,⟨(R u113 Z2554 113),Z5496,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3096,Z6684,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3327,(R Z7039 u71 71),(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),Z4184,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z1976 u70 70) u104 104),(R (R (R Z5022 u12 12) u76 76) u106 106),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2754,Z5942,Z2754,Z2754⟩⟩,⟨⟨(R Z510 u106 106),Z3564,Z7517,(R Z510 u106 106)⟩,⟨Z1412,(R Z4444 u106 106),Z1412,Z1412⟩,⟨(R u45 Z2299 45),Z5162,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2871,Z6284,Z2871,Z2871⟩⟩,⟨⟨Z907,Z3761,(R Z7758 u64 64),Z907⟩,⟨(R u93 Z1531 93),Z4679,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5366 u106 106),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3028,(R Z6567 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4056 u12 12) u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z1798 103),(R (R Z4951 u12 12) u76 76),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2591 49),Z5578,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6766 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3375,(R (R Z7166 u64 64) u71 71),(R (R Z167 u8 8) u12 12)⟩,⟨Z1327,Z4230,Z1327,Z1327⟩,⟨(R (R Z2054 u8 8) u39 39),(R (R Z5045 u12 12) u76 76),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2778,(R Z6008 u68 68),Z2778,Z2778⟩⟩,⟨⟨Z556,Z3614,Z7559,Z556⟩,⟨Z1440,Z4510,Z1440,Z1440⟩,⟨(R u109 Z2320 109),Z5205,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u113 Z2928 113),Z6388,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z943,Z3811,(R (R (R Z7802 u44 44) u64 64) u104 104),Z943⟩,⟨(R u93 Z1595 93),Z4719,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2505 49),(R Z5398 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3047,(R Z6608 u104 104),Z3047,Z3047⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z4078 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1831,(R (R Z4968 u12 12) u76 76),Z1831,Z1831⟩,⟨Z2646,Z5661,Z2646,Z2646⟩,⟨Z3207,(R (R Z6817 u64 64) u68 68),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3293,(R (R Z6867 u44 44) u68 68),(R u65 Z25 65)⟩,⟨(R u88 Z1179 88),(R (R Z4105 u12 12) u76 76),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 Z1906 109),(R (R Z4990 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2675,(R Z5736 u106 106),Z2675,Z2675⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3460,(R Z7249 u104 104),(R (R Z324 u8 8) u39 39)⟩,⟨Z1358,Z4298,Z1358,Z1358⟩,⟨Z2217,Z5072,Z2217,Z2217⟩,⟨Z2815,(R (R Z6140 u71 71) u104 104),Z2815,Z2815⟩⟩,⟨⟨Z724,Z3656,(R Z7696 u64 64),Z724⟩,⟨(R u93 Z1485 93),(R Z4595 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),(R Z5293 u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2976,Z6496,Z2976,Z2976⟩⟩,⟨⟨Z988,Z3856,(R Z7852 u64 64),Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4921 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),Z5460,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3084,Z6656,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3313,(R (R Z6985 u44 44) u70 70),(R u1 Z43 1)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z4130,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z1945,(R (R Z5008 u12 12) u76 76),Z1945,Z1945⟩,⟨Z2731,(R Z5839 u106 106),Z2731,Z2731⟩⟩,⟨⟨Z476,Z3506,(R Z7352 u64 64),Z476⟩,⟨Z1393,Z4359,Z1393,Z1393⟩,⟨Z2273,Z5129,Z2273,Z2273⟩,⟨Z2841,Z6228,Z2841,Z2841⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3719,(R Z7734 u44 44),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),(R Z4651 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5326,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3004,(R Z6538 u104 104),Z3004,Z3004⟩⟩,⟨⟨Z1019,Z3881,Z1019,Z1019⟩,⟨(R Z1759 u106 106),(R (R Z4938 u12 12) u76 76),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2558 113),Z5500,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3100,Z6696,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3335,(R (R Z7087 u71 71) u104 104),(R u1 Z103 1)⟩,⟨(R u93 Z1299 93),Z4190,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R Z5026 u12 12) u76 76),(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R u103 (R Z2025 u71 71) 103) u104 104)⟩,⟨Z2763,(R Z5974 u68 68),Z2763,Z2763⟩⟩,⟨⟨Z525,Z3575,(R Z7531 u104 104),Z525⟩,⟨Z1417,Z4459,Z1417,Z1417⟩,⟨(R u45 Z2303 45),(R Z5176 u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u88 Z2879 88),Z6350,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z924,Z3765,(R Z7767 u64 64),Z924⟩,⟨(R u93 Z1535 93),Z4686,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2474 80),Z5372,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3032,(R Z6576 u44 44),Z3032,Z3032⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4061 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1808 103),(R (R Z4955 u12 12) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2605 113),Z5598,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R Z3180 u64 64),(R Z6795 u68 68),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3386,Z7204,(R u1 Z207 1)⟩,⟨Z1333,Z4243,Z1333,Z1333⟩,⟨(R u109 Z2122 109),(R (R Z5049 u12 12) u76 76),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2782,(R Z6020 u68 68),Z2782,Z2782⟩⟩,⟨⟨(R Z560 u76 76),Z3618,(R Z7580 u104 104),(R Z560 u76 76)⟩,⟨Z1448,(R Z4527 u106 106),Z1448,Z1448⟩,⟨(R u109 Z2324 109),Z5212,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2942,(R Z6400 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z957,Z3823,(R (R Z7817 u64 64) u104 104),Z957⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R Z4904 u12 12) u76 76),(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2509 113),Z5408,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3051,(R Z6620 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z1128,(R (R Z4083 u12 12) u76 76),Z1128,Z1128⟩,⟨(R Z1840 u44 44),(R (R Z4973 u12 12) u76 76),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2650,Z5670,Z2650,Z2650⟩,⟨Z3228,(R Z6834 u68 68),Z3228,Z3228⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39173 ok39173)
