import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s39767 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023792239) (lf 6789140487533087719438) (lf 57349)) (node (lf 972878684850667656) (lf 11275624488) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11511056563710617518104) (lf 131951596797976) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 119311307448473) (lf 8855401025763917086774) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 13355901063) (lf 3359007) (lf 11140726822) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 13423108168) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114341567) (lf 116558702215196) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 1071941932593037320) (lf 1876131) (lf 1876131))) (node (node (lf 25840603750411) (lf 3178841) (lf 8560262117887677497380) (lf 25840603750411)) (node (lf 3020201997) (lf 10604380190) (lf 3020201997) (lf 3020201997)) (node (lf 57729796874309) (lf 7822194198753371848744) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474212521) (lf 13288824902) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117110136283269) (lf 131952335257712) (lf 117110136283269) (lf 117110136283269)) (node (lf 93091568025198314593337364) (lf 6346382606463792283672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530437) (lf 123156845821996) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584194665) (lf 1071984265065775208) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 1597575) (lf 17249067249) (lf 9932767252) (lf 1597575)) (node (lf 103914386137229) (lf 954857684640227372) (lf 103914386137229) (lf 103914386137229)) (node (lf 516157) (lf 6641584557038233780252) (lf 516157) (lf 516157)) (node (lf 6510321693) (lf 8855401031261475225664) (lf 6510321693) (lf 6510321693))) (node (node (lf 84122371432581) (lf 3326247) (lf 127556503011396) (lf 84122371432581)) (node (lf 31338833174565) (lf 14362001475) (lf 31338833174565) (lf 31338833174565)) (node (lf 140750441922744) (lf 92369580261406) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693637) (lf 1071941932861472780) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911367) (lf 3211625) (lf 8560181064089500958776) (lf 96217938911367)) (node (lf 3154436111) (lf 819749699845537836) (lf 3154436111) (lf 3154436111)) (node (lf 119310502109321) (lf 7822284270745919422504) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429734148749317144620) (lf 882795697320525860) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 87421443301523) (lf 963877532842246168) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759972) (lf 7895963151853741735960) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254343) (lf 8855337970971087274030) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662547) (lf 108860778528776) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 10066984982) (lf 4630683653)) (node (lf 8191210140077751713934) (lf 13087653934) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1400987) (lf 8855211860285916020764) (lf 1400987) (lf 1400987)) (node (lf 2089183) (lf 139651399532616) (lf 2089183) (lf 2089183))) (node (node (lf 1138699) (lf 3350935) (lf 127557845188696) (lf 1138699)) (node (lf 7046897705) (lf 711652313672171544) (lf 7046897705) (lf 7046897705)) (node (lf 15369576645) (lf 7379508364282998194206) (lf 15369576645) (lf 15369576645)) (node (lf 7449944167) (lf 698140415546802196) (lf 7449944167) (lf 7449944167))) (node (node (lf 10134659219) (lf 3162487) (lf 8707836088069808390212) (lf 10134659219)) (node (lf 3154485289) (lf 1144009972528431150) (lf 3154485289) (lf 3154485289)) (node (lf 16040845511) (lf 139649252048936) (lf 16040845511) (lf 16040845511)) (node (lf 1957999) (lf 1098969578946330662) (lf 1957999) (lf 1957999))) (node (node (lf 7895918115861830975622) (lf 900827138327379996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407855654) (lf 7379508360984463310872) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 7896071253637961613364) (lf 118211661586583) (lf 118211661586583)) (node (lf 1103514964915290292) (lf 8560117987306438590472) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2617319431) (lf 3326223) (lf 9445705825730765193238) (lf 2617319431)) (node (lf 99517413531813) (lf 13087719478) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548461) (lf 9371756723147742019612) (lf 1548461) (lf 1548461)) (node (lf 17181712600) (lf 1269883) (lf 17181712600) (lf 17181712600))) (node (node (lf 9731940491) (lf 3260743) (lf 7305658340891777351716) (lf 9731940491)) (node (lf 8560118005452542083208) (lf 810733704497758236) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15503909063) (lf 9371810767442782191646) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 882790749182656534) (lf 16040911015) (lf 16040911015))) (node (node (lf 83418980840614172431630340) (lf 107212585435160) (lf 1071986461069115472) (lf 83418980840614172431630340)) (node (lf 92487031301390908245950482) (lf 963880281084444744) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430150867) (lf 7896071249239915102252) (lf 14430150867) (lf 14430150867)) (node (lf 17114718443) (lf 1153029267149291588) (lf 17114718443) (lf 17114718443))) (node (node (lf 10330573011789929414664) (lf 1080953531370700830) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076626847213796245654) (lf 105563317338136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 9371909858729212428340) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050111280365782) (lf 90169349013516) (lf 1144050111280365782) (lf 1144050111280365782))))) (node (node (node (node (lf 548871) (lf 141304358953199) (lf 8560027918612425900046) (lf 548871)) (node (lf 253979) (lf 783720904101576748) (lf 253979) (lf 253979)) (node (lf 101717107974297) (lf 6346391615862070296604) (lf 101717107974297) (lf 101717107974297)) (node (lf 977398781112287384) (lf 139650191573046) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 9740061028098481635332) (lf 3522847) (lf 135251071254566) (lf 9740061028098481635332)) (node (lf 100616656707719) (lf 1144024269602144328) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819226783) (lf 9371909845535072895004) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 698136016963354636) (lf 1892515) (lf 1892515))) (node (node (lf 87420906365067) (lf 3359067) (lf 9076843009546522525732) (lf 87420906365067)) (node (lf 130303739125925) (lf 810740301567524904) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 8264925063722461151272) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855486620552901755048) (lf 14496522328) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7822230218758660702340) (lf 1179715) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 8855139800492854706200) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 7379517380278345973806) (lf 134704738771141) (lf 134704738771141)) (node (lf 8657969233) (lf 1108016360619688046) (lf 8657969233) (lf 8657969233)))) (node (node (node (lf 1335443) (lf 17248952545) (lf 135249863294996) (lf 1335443)) (node (lf 846763051944411276) (lf 11544059948) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516123) (lf 7895963154052764991516) (lf 516123) (lf 516123)) (node (lf 8523620447) (lf 9371954901322555981888) (lf 8523620447) (lf 8523620447))) (node (node (lf 110511187370117) (lf 3195187) (lf 13288210502) (lf 110511187370117)) (node (lf 2751782921) (lf 15033172035) (lf 2751782921) (lf 2751782921)) (node (lf 614467) (lf 7822194193255813709854) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 698140415144149006) (lf 6778560549) (lf 6778560549))) (node (node (lf 6420178585566483398790) (lf 3342697) (lf 1107986671322398776) (lf 6420178585566483398790)) (node (lf 96218744414351) (lf 1008900884195442732) (lf 96218744414351) (lf 96218744414351)) (node (lf 972888033719779464) (lf 7822320299542938452008) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941739) (lf 1044925283906158628) (lf 1941739) (lf 1941739))) (node (node (lf 100615985504407) (lf 10939990040) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424645268) (lf 7084324427007554584600) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 8855392014166615818286) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1108019665060905138) (lf 129751499767816) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 11074084997) (lf 3211529) (lf 140747555733526) (lf 11074084997)) (node (lf 417827) (lf 1008905283517022260) (lf 417827) (lf 417827)) (node (lf 4362575901) (lf 7822203199355556839452) (lf 4362575901) (lf 4362575901)) (node (lf 53332690018385) (lf 123159530176596) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5033287691) (lf 3506497) (lf 140751984918616) (lf 5033287691)) (node (lf 92919941079177) (lf 810731505474502680) (lf 92919941079177) (lf 92919941079177)) (node (lf 15369543813) (lf 98966650126366) (lf 15369543813) (lf 15369543813)) (node (lf 7986864231) (lf 828747553519894548) (lf 7986864231) (lf 7986864231))) (node (node (lf 14161207443) (lf 3309943) (lf 1044943972181082182) (lf 14161207443)) (node (lf 7583834159) (lf 1080962876280012852) (lf 7583834159) (lf 7583834159)) (node (lf 15973728454) (lf 95669054717996) (lf 15973728454) (lf 15973728454)) (node (lf 13503521126143666995246) (lf 891813891691561016) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7896026205551422750854) (lf 13087506460) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091751) (lf 98966247473176) (lf 105015777091751) (lf 105015777091751)) (node (lf 8191327264458147414166) (lf 9371810779537410097204) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975031351) (lf 8560172030501967134728) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4764852231) (lf 3277077) (lf 108862657576996) (lf 4764852231)) (node (lf 99517413499013) (lf 954868679756505152) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 9371765730346996776988) (lf 4362592303) (lf 4362592303)) (node (lf 827459) (lf 698140414741495816) (lf 827459) (lf 827459))) (node (node (lf 86321394720901) (lf 3260747) (lf 9445480653445977653284) (lf 86321394720901)) (node (lf 3154485291) (lf 954848892573876252) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 7896161313535881281566) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1044920335768289302) (lf 1908841) (lf 1908841))) (node (node (lf 99516339626131) (lf 94567664214060) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388627) (lf 1144024266179592264) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 7822320301741961707564) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 1044943975603830854) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 119307280507029) (lf 1144003926154002462) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953558581) (lf 109961363914776) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438565960) (lf 139650057355316) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1144050110474928310) (lf 7969732107153134878732) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 1106053) (lf 1153061708849987774) (lf 9445471634152094990350) (lf 1106053)) (node (lf 1269907) (lf 819749693805658147) (lf 1269907) (lf 1269907)) (node (lf 106115288703145) (lf 7379409283991684235292) (lf 106115288703145) (lf 106115288703145)) (node (lf 761939) (lf 109964048269376) (lf 761939) (lf 761939))) (node (node (lf 9740205152083657170950) (lf 3260709) (lf 12348686392) (lf 9740205152083657170950)) (node (lf 127005338427527) (lf 1080980466318344227) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581121) (lf 139648446742556) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 738675560435449868) (lf 1990851) (lf 1990851))) (node (node (lf 96216999387271) (lf 3539291) (lf 7969876236634862157862) (lf 96216999387271)) (node (lf 846771849111306380) (lf 954855489643642920) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57730333745161) (lf 8264952085320225423400) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925227) (lf 16375570548) (lf 1925227) (lf 1925227))) (node (node (lf 17044108140563) (lf 139647641436227) (lf 17044108140563) (lf 17044108140563)) (node (lf 103916265447573) (lf 6715326495137909162008) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098997070630109380) (lf 7379562416274619760686) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141303419347177) (lf 666607517010395144) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 872488965) (lf 3162371) (lf 7969732111551181389844) (lf 872488965)) (node (lf 10551960982613777399830) (lf 819750800632234030) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548467) (lf 9371702679952213475356) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 7896161336625625464904) (lf 8523603999) (lf 8523603999))) (node (node (lf 110512261177481) (lf 3424567) (lf 135253218738246) (lf 110512261177481)) (node (lf 57727112241161) (lf 16107044931) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728707) (lf 7084333437505344225310) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 882790748645785614) (lf 15638241445) (lf 15638241445))) (node (node (lf 79724123619464) (lf 3162479) (lf 891820483728162884) (lf 79724123619464)) (node (lf 131404458746023) (lf 810743600102408238) (lf 131404458746023) (lf 131404458746023)) (node (lf 1044953874296242312) (lf 7896161319033439420456) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507057823917) (lf 1107975678689460260) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118209782161559) (lf 1144003925751349272) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424767508531) (lf 94568200896536) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311441748167) (lf 117659421818926) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724904574675183108148) (lf 7969732104954111623176) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13221601413) (lf 3326217) (lf 7305649325995941199894) (lf 13221601413)) (node (lf 1466531) (lf 13087703092) (lf 1466531) (lf 1466531)) (node (lf 12953559221) (lf 95667980976156) (lf 12953559221) (lf 12953559221)) (node (lf 12987084341976450695256) (lf 139652204838996) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 1155085) (lf 3195205) (lf 135255768875116) (lf 1155085)) (node (lf 128104447402121) (lf 954846693550620696) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027664485213765386246) (lf 8855256897381701435422) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798631) (lf 85222083919892) (lf 7986798631) (lf 7986798631))) (node (node (lf 46731190509587) (lf 3219847) (lf 1044953867785797712) (lf 46731190509587)) (node (lf 7583834153) (lf 954863186225037366) (lf 7583834153) (lf 7583834153)) (node (lf 130856783495310) (lf 7822230229749414133804) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194347) (lf 1071957876786708536) (lf 16175194347) (lf 16175194347))) (node (node (lf 48929945346069) (lf 878296495940796446) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802102669463) (lf 8855256894083166552088) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 109963242962996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113039213249465437307715638) (lf 9445624753240890982408) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 9597689991) (lf 3293463) (lf 129753378816036) (lf 9597689991)) (node (lf 8412490009117514285188) (lf 12885426211) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228309023) (lf 105563585773596) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 747682759421771784) (lf 843843) (lf 843843))) (node (node (lf 10537279629) (lf 3391829) (lf 8707691955289546227748) (lf 10537279629)) (node (lf 11611234443) (lf 756691608480841758) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 8265105202209998159902) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 11007123492) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 99516339658901) (lf 100066498052150) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 1080981567977685078) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 9371846803936382615596) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974385) (lf 1153030366660919366) (lf 1974385) (lf 1974385))) (node (node (lf 101715094446217) (lf 878296496611885096) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558553) (lf 116558433779736) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622509781) (lf 105565330604086) (lf 123709622509781) (lf 123709622509781)) (node (lf 17248985277) (lf 82472901722126) (lf 17248985277) (lf 17248985277))))) (node (node (node (node (lf 1597573) (lf 70927023743073) (lf 91269397528596) (lf 1597573)) (node (lf 10478164980977407000588) (lf 900814488306475052) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864792845495992472) (lf 86871887822876) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826971) (lf 8855392024062220468288) (lf 1826971) (lf 1826971))) (node (node (lf 110510650499207) (lf 3211559) (lf 140749837434936) (lf 110510650499207)) (node (lf 8486322021408760414342) (lf 14228676692) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115624304824) (lf 7084306415907579953182) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852597349) (lf 891797947766325260) (lf 7852597349) (lf 7852597349))) (node (node (lf 11745239183) (lf 3490145) (lf 7305793459875714990136) (lf 11745239183)) (node (lf 8707709974640019669132) (lf 11275468840) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906183) (lf 7896026211044618059816) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943787) (lf 17181139072) (lf 16040943787) (lf 16040943787))) (node (node (lf 30238650327059) (lf 878301993096364056) (lf 30238650327059) (lf 30238650327059)) (node (lf 103915996881045) (lf 8264852997332330070040) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098997070629994644) (lf 105564793733166) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 140753663541480) (lf 90169080578056) (lf 140753663541480) (lf 140753663541480)))) (node (node (node (lf 1409392645) (lf 3227907) (lf 90170020102166) (lf 1409392645)) (node (lf 855771350710796430) (lf 1080959579020197934) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564843) (lf 7084324429206577840156) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 117661166649416) (lf 15101321375) (lf 15101321375))) (node (node (lf 7379454313395251101828) (lf 3359035) (lf 15972810832) (lf 7379454313395251101828)) (node (lf 31338833158153) (lf 17046986878) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953940559313576148996) (lf 95668115193886) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 1044920335231418382) (lf 16443547845) (lf 16443547845))) (node (node (lf 1204243) (lf 3309935) (lf 1044942872669454404) (lf 1204243)) (node (lf 1071952929991475342) (lf 954858788178526254) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1605772) (lf 117659019165736) (lf 1605772) (lf 1605772)) (node (lf 1941733) (lf 91269867634726) (lf 1941733) (lf 1941733))) (node (node (lf 118208171532423) (lf 774708756574732316) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508503) (lf 8855220865286147522584) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415303) (lf 139649654702126) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706483601589) (lf 7231952413996934955016) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 7231862348606289805445) (lf 3162383) (lf 9076536757075279380502) (lf 7231862348606289805445)) (node (lf 88255274414894044227608610) (lf 900819991971561526) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12685058221) (lf 7822230220953321111580) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490649) (lf 139652339056726) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1206980094170578948) (lf 3342661) (lf 135256305746036) (lf 1206980094170578948)) (node (lf 128105521160329) (lf 1143997877900525592) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430052551) (lf 7822284265248361283614) (lf 14430052551) (lf 14430052551)) (node (lf 15638257863) (lf 10403102742) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004465157) (lf 3408255) (lf 1153040260453302352) (lf 29139004465157)) (node (lf 1466419) (lf 1080969473349779520) (lf 1466419) (lf 1466419)) (node (lf 1513271053890756680) (lf 7084369473998944649260) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507192058031) (lf 1044942876092203076) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 31337759285257) (lf 864777994370547742) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968320663) (lf 7822284261949826400280) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603545) (lf 116560312827956) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310323415) (lf 8560262102494514708488) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 10134610055) (lf 3391773) (lf 140748495257636) (lf 10134610055)) (node (lf 30239724216359) (lf 1144019869408149568) (lf 30239724216359) (lf 30239724216359)) (node (lf 8523341855) (lf 9371846795140289593372) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 891787501265010696) (lf 1892581) (lf 1892581))) (node (node (lf 11610988677) (lf 3408215) (lf 8560172045895129923620) (lf 11610988677)) (node (lf 8633859947400709554314) (lf 864777999537930270) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 131951999451166) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789404873) (lf 12349300792) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117110136316053) (lf 109964250185800) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325255864341) (lf 1144046256412147824) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 9371900847131911159852) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211049) (lf 134150821412944) (lf 7584211049) (lf 7584211049))) (node (node (lf 828746454143238280) (lf 900812295390167080) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339638497305) (lf 117657945423896) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709622509721) (lf 7896161326730020814902) (lf 123709622509721) (lf 123709622509721)) (node (lf 17181868220) (lf 118756785979406) (lf 17181868220) (lf 17181868220)))))) (node (node (node (node (node (lf 90117) (lf 115457138711704186634616894) (lf 7231862345302922264590) (lf 90117)) (node (lf 972878684850651272) (lf 11274838056) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11511056563710483300376) (lf 9372026936926361485336) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 123709622395033) (lf 117659958689846) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 13356032135) (lf 3408159) (lf 118758396592166) (lf 13356032135)) (node (lf 100617059377319) (lf 13422362691) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292335) (lf 9371900838335818137628) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1098963530357309448) (lf 1925351) (lf 1925351))) (node (node (lf 9961448981879698046982) (lf 3211609) (lf 8707836070477622345764) (lf 9961448981879698046982)) (node (lf 7315234853) (lf 1144001176435408926) (lf 7315234853) (lf 7315234853)) (node (lf 44535120437257) (lf 94569274638376) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789159081) (lf 13288562758) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 6641530511650192507012) (lf 131954482741360) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593222676) (lf 6641530511643681980440) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307530389) (lf 131952938975276) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584194641) (lf 1099005862830047336) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 1204363) (lf 17249067233) (lf 118757188632596) (lf 1204363)) (node (lf 86321998758028) (lf 963877534184423468) (lf 86321998758028) (lf 86321998758028)) (node (lf 499739) (lf 6715371533333206204444) (lf 499739) (lf 499739)) (node (lf 6241820701) (lf 117660629778496) (lf 6241820701) (lf 6241820701))) (node (node (lf 92918464454789) (lf 3178801) (lf 134153572876356) (lf 92918464454789)) (node (lf 22542605918217) (lf 14362894422) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441906360) (lf 6420241643651337650206) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693605) (lf 1098963530625744908) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671480967) (lf 3228009) (lf 972878680488017976) (lf 10671480967)) (node (lf 7449468967) (lf 864785696119324716) (lf 7449468967) (lf 7449468967)) (node (lf 128106595131529) (lf 7896071247040891846696) (lf 128106595131529) (lf 128106595131529)) (node (lf 1639370194860933164) (lf 891802896575283236) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 100615582834835) (lf 1008895936929988632) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 92369177608216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 109962840309806) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 9127460872) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 118757322850326) (lf 4630814725)) (node (lf 303139) (lf 1144009973803499566) (lf 303139) (lf 303139)) (node (lf 855787295240175770) (lf 94568469331996) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1826975) (lf 8855401042256591503444) (lf 1826975) (lf 1826975))) (node (node (lf 1006739467) (lf 3375425) (lf 129756868477016) (lf 1006739467)) (node (lf 7046766601) (lf 756688309945958424) (lf 7046766601) (lf 7046766601)) (node (lf 13490495621) (lf 7822230222052832739358) (lf 13490495621) (lf 13490495621)) (node (lf 7986815079) (lf 10403086356) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013707411) (lf 3211639) (lf 8781623064364780814404) (lf 12013707411)) (node (lf 4362461229) (lf 819754097892048948) (lf 4362461229) (lf 4362461229)) (node (lf 14966907023) (lf 7084333445201925619756) (lf 14966907023) (lf 14966907023)) (node (lf 69826572574767) (lf 1107976778201088038) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7896026205551489900690) (lf 954870333855924252) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104730989123407855638) (lf 7822230218754297856024) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 8265006135112823734324) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 7305793433487435923464) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764803079) (lf 3490067) (lf 91270471270436) (lf 4764803079)) (node (lf 95119098552453) (lf 1144014371850010678) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548445) (lf 7084369465202851627036) (lf 1548445) (lf 1548445)) (node (lf 843877) (lf 698134917183275016) (lf 843877) (lf 843877))) (node (node (lf 95118293049483) (lf 3293511) (lf 7969741127546529169444) (lf 95118293049483)) (node (lf 1044936279962468488) (lf 819740903752515612) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14430036103) (lf 7822320294045380313118) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 891797948437413910) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321931657363) (lf 107212988088350) (lf 8781713156148537688168) (lf 86321931657363)) (node (lf 12282405043) (lf 1008916277358231624) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 8265006130714777223212) (lf 16309199059) (lf 16309199059)) (node (lf 140203773485231) (lf 1153029265337311300) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10330573028832560988180) (lf 10940039198) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653869361651826838) (lf 9371810764144247308312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332377) (lf 123157382692916) (lf 53332287332377) (lf 53332287332377)) (node (lf 1144050111280365750) (lf 118756651761676) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 155659) (lf 141304358953183) (lf 8781388847497343172622) (lf 155659)) (node (lf 221203) (lf 878297596391964716) (lf 221203) (lf 221203)) (node (lf 106115288719529) (lf 6641539521041959993372) (lf 106115288719529) (lf 106115288719529)) (node (lf 1008925627905540248) (lf 7822320312737077985344) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 9740205143286557491204) (lf 3178789) (lf 140748629475366) (lf 9740205143286557491204)) (node (lf 127005875314855) (lf 963886874261880899) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114325167) (lf 123155772080156) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 698139315498287116) (lf 1990891) (lf 1990891))) (node (node (lf 96216999387275) (lf 3391835) (lf 9445777891021384646692) (lf 96216999387275)) (node (lf 103915460010125) (lf 819747500822282280) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333810761) (lf 95668786282536) (lf 57730333810761) (lf 57730333810761)) (node (lf 1049465172316979368) (lf 15570526312) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7822230220957683957892) (lf 1597584) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702322573477) (lf 85772107743256) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307415701) (lf 7822239238048180518958) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107241) (lf 1153052356893474926) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1597587) (lf 17248952513) (lf 140747421515796) (lf 1597587)) (node (lf 1302559) (lf 11543273516) (lf 1302559) (lf 1302559)) (node (lf 1007679) (lf 8264898035527627112476) (lf 1007679) (lf 1007679)) (node (lf 6510338079) (lf 131954281152576) (lf 6510338079) (lf 6510338079))) (node (node (lf 110512261111941) (lf 3277107) (lf 118760544075846) (lf 110512261111941)) (node (lf 7046766631) (lf 15033983072) (lf 7046766631) (lf 7046766631)) (node (lf 680003) (lf 8855211861385427648542) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 10403037198) (lf 15906709733) (lf 15906709733))) (node (node (lf 79724190736521) (lf 3195245) (lf 8560262128882793775160) (lf 79724190736521)) (node (lf 131403384971431) (lf 1080958478233501740) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044945627757707400) (lf 7896107275837910876200) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726061) (lf 1062939680268189732) (lf 15906726061) (lf 15906726061))) (node (node (lf 118208171548823) (lf 10201096216) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 7379472332187444281368) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 116559910174766) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007157) (lf 130851011411976) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221568645) (lf 3227913) (lf 6125057705276382412822) (lf 13221568645)) (node (lf 1351843) (lf 1080962877555081268) (lf 1351843) (lf 1351843)) (node (lf 4094074925) (lf 7895990175650529263644) (lf 4094074925) (lf 4094074925)) (node (lf 70925010280529) (lf 9371954912317672259668) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 9597722763) (lf 3522881) (lf 130857453863016) (lf 9597722763)) (node (lf 128104447402149) (lf 819738704729260056) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670170696942895236) (lf 9371756724247253647390) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 828743703551475732) (lf 7449927751) (lf 7449927751))) (node (node (lf 7748434236364146507923) (lf 3342711) (lf 1153030364848586822) (lf 7748434236364146507923)) (node (lf 4362444841) (lf 12080775220) (lf 4362444841) (lf 4362444841)) (node (lf 14899789966) (lf 9371729710346070769708) (lf 14899789966) (lf 14899789966)) (node (lf 13503584177088541573166) (lf 101165472284728) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1253401) (lf 1144021518205829148) (lf 1253401) (lf 1253401)) (node (lf 105015777091735) (lf 9371756720948718764056) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 7822320306140008218676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798732086116386390102) (lf 891787498379329544) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 2617434119) (lf 3162391) (lf 11006509092) (lf 2617434119)) (node (lf 125906229502117) (lf 963875879145439267) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 7379562406379015110684) (lf 4362592287) (lf 4362592287)) (node (lf 827427) (lf 10402988040) (lf 827427) (lf 827427))) (node (node (lf 95117487743109) (lf 3178833) (lf 7305739405685070168100) (lf 95117487743109)) (node (lf 3020251147) (lf 1080949682140479516) (lf 3020251147) (lf 3020251147)) (node (lf 44535120453701) (lf 8855392005370522796062) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129453998121) (lf 1071941933532561430) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117108525670547) (lf 107213927612460) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308953267) (lf 1080980468466057300) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 7896107278036934131756) (lf 16309182611) (lf 16309182611)) (node (lf 16040911023) (lf 1071965573368102982) (lf 16040911023) (lf 16040911023))) (node (node (lf 101715094462601) (lf 1144021518340046878) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772813353) (lf 9371846792941266337816) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691760790363645214744) (lf 7822284278442500816950) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1040507) (lf 8560027917512914272268) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1138821) (lf 1153061708313116862) (lf 82473304375316) (lf 1138821)) (node (lf 1269899) (lf 864785690750451747) (lf 1269899) (lf 1269899)) (node (lf 106115288703129) (lf 7822131141761518780444) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007709) (lf 9371846814931498893376) (lf 1007709) (lf 1007709))) (node (node (lf 9740205152083657170948) (lf 3309861) (lf 118759604551736) (lf 9740205152083657170948)) (node (lf 6715398561535624495238) (lf 1080980471888609364) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8657575993) (lf 6346436652957855711262) (lf 8657575993) (lf 8657575993)) (node (lf 1990819) (lf 747682759690207244) (lf 1990819) (lf 1990819))) (node (node (lf 9731956871) (lf 3318163) (lf 972868784883367974) (lf 9731956871)) (node (lf 1062952877763674276) (lf 963862688898400296) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119310502125765) (lf 98967321215016) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449976939) (lf 16509747227) (lf 7449976939) (lf 7449976939))) (node (node (lf 30238650343447) (lf 139651064135806) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973625493) (lf 7379409281792660979736) (lf 101716973625493) (lf 101716973625493)) (node (lf 972894631594852500) (lf 7822284274044454305838) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153054011731837160) (lf 6124994647185017716744) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 8560027921910960783380) (lf 1409359877)) (node (lf 10551960982613777399822) (lf 864786796906020910) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548459) (lf 6420241642551826022428) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 116561655005256) (lf 15101321431) (lf 15101321431))) (node (node (lf 110512261243017) (lf 3178809) (lf 140750776959046) (lf 110512261243017)) (node (lf 3825541157) (lf 16107724912) (lf 3825541157) (lf 3825541157)) (node (lf 1613893) (lf 7822203200455068467230) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 891797947900542990) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731948684) (lf 3211631) (lf 7969885260326791331908) (lf 9731948684)) (node (lf 131403384938639) (lf 819750799357165614) (lf 131403384938639) (lf 131403384938639)) (node (lf 1486246156182241290) (lf 8855392010868080934952) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 1974509) (lf 1153011674963247140) (lf 1974509) (lf 1974509))) (node (node (lf 100615985488019) (lf 1144021517937393688) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638441930791) (lf 7084333434206809341976) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441748119) (lf 9371909855430677545006) (lf 119311441748119) (lf 119311441748119)) (node (lf 1675403389523623988) (lf 7305658325498614562824) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 11074183301) (lf 3178765) (lf 8560027923010472411158) (lf 11074183301)) (node (lf 1351717) (lf 1144013272338382900) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 9371729701549977747484) (lf 12953559213) (lf 12953559213)) (node (lf 12987084341976450695248) (lf 123159664394326) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 24740957888523) (lf 3227973) (lf 140753327095916) (lf 24740957888523)) (node (lf 101716168319113) (lf 963853892805378072) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027736542807803314182) (lf 100066161770526) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 972862741596012564) (lf 6912794663) (lf 6912794663))) (node (node (lf 29139004497941) (lf 3416479) (lf 1062968266563715152) (lf 29139004497941)) (node (lf 1369155862459154472) (lf 1080963975791640630) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 62128917192777) (lf 7896017206044386557996) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 891820488761327684) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 31337759301641) (lf 783715955963707422) (lf 31337759301641) (lf 31337759301641)) (node (lf 100617327796375) (lf 100065759117336) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 9371846808334429126708) (lf 1777753) (lf 1777753)) (node (lf 140204310421719) (lf 972852292208951304) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 10134560903) (lf 3326231) (lf 130852890460196) (lf 10134560903)) (node (lf 8412526037914533249156) (lf 12886237248) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341879) (lf 9371810766343270563868) (lf 8523341879) (lf 8523341879)) (node (lf 843811) (lf 828747552714588168) (lf 843811) (lf 843811))) (node (node (lf 11611021453) (lf 3424597) (lf 9076626836764408348708) (lf 11611021453)) (node (lf 15772000427) (lf 774706006990356510) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852103) (lf 117658348077086) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282128667113555558440) (lf 11006861348) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117108525703317) (lf 107214598701110) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339638579221) (lf 14362476630) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972254741) (lf 7896161321232462676012) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946281) (lf 118757658394704) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119307280490633) (lf 783718705078321192) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772715033) (lf 9371900836136794882072) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311441764553) (lf 9371810780636921724982) (lf 119311441764553) (lf 119311441764553)) (node (lf 17248919741) (lf 6051207674188580175886) (lf 17248919741) (lf 17248919741))))) (node (node (node (node (lf 1138823) (lf 70927023743041) (lf 101165002326036) (lf 1138823)) (node (lf 10478164998020038606868) (lf 900827139401121836) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 833265998702641304) (lf 9371657643955939688476) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1728667) (lf 116561118134336) (lf 1728667) (lf 1728667))) (node (node (lf 92919001325703) (lf 3227943) (lf 108864805060676) (lf 92919001325703)) (node (lf 8486322024707295297670) (lf 1144030862041055299) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231151800) (lf 7379454321087469649950) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 85221547048972) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911371) (lf 3514795) (lf 7969876246530466807864) (lf 96217938911371)) (node (lf 1062952877763625100) (lf 1144006673993547816) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119310502125705) (lf 8264961092519480180776) (lf 119310502125705) (lf 119310502125705)) (node (lf 130857723322538) (lf 17180917883) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 47830836371475) (lf 864780748853870616) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702859460757) (lf 86871619387416) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 9371810776238875213870) (lf 1761367) (lf 1761367)) (node (lf 140753663525096) (lf 91268592222216) (lf 140753663525096) (lf 140753663525096)))) (node (node (node (lf 2483134469) (lf 3260675) (lf 91269531746326) (lf 2483134469)) (node (lf 999886538786652302) (lf 11677319203) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564827) (lf 7379472334386467536924) (lf 1564827) (lf 1564827)) (node (lf 1827031) (lf 9371909869724328706120) (lf 1827031) (lf 1827031))) (node (node (lf 7379454317793297612932) (lf 3391803) (lf 16375513168) (lf 7379454317793297612932)) (node (lf 57728185999397) (lf 17046683715) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115941660810297348) (lf 9371729702649489375262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1071941932995690510) (lf 16443547813) (lf 16443547813))) (node (node (lf 1543675923) (lf 3342703) (lf 1098986069003206724) (lf 1543675923)) (node (lf 1071961176664260750) (lf 963865987433283630) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15839297676) (lf 123156577386536) (lf 15839297676) (lf 15839297676)) (node (lf 15906676909) (lf 972868789379727398) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782210711) (lf 783715955829489692) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424633258007) (lf 95667712540696) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441649815) (lf 100067638165556) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547861) (lf 7305739390291907379208) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1105927) (lf 3211535) (lf 7305658333195195957270) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 1080963973643681827) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685058205) (lf 7896017197248293535772) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668568) (lf 131956428636256) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 1206988890263601156) (lf 3162439) (lf 140753998184566) (lf 1206988890263601156)) (node (lf 828755251310133384) (lf 756690508969213980) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15503794375) (lf 7896071241543333707806) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 10067337238) (lf 15638257831) (lf 15638257831))) (node (node (lf 46731190509573) (lf 3441023) (lf 1062977062656868432) (lf 46731190509573)) (node (lf 3691421747) (lf 12886081600) (lf 3691421747) (lf 3691421747)) (node (lf 1513271053890756680) (lf 100067101294636) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 17114734831) (lf 1071964473856475204) (lf 17114734831) (lf 17114734831))) (node (node (lf 48929945329673) (lf 900809546275553310) (lf 48929945329673) (lf 48929945329673)) (node (lf 7010591510958326464662) (lf 7896071238244798824472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 9371900851529957670964) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310323383) (lf 9445705818034183798792) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11208351879) (lf 3440925) (lf 101166210285606) (lf 11208351879)) (node (lf 88858040197222780681601030) (lf 1144019866924638272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575607) (lf 7896161312436369653788) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 85221278613512) (lf 1925349) (lf 1925349))) (node (node (lf 11611119757) (lf 3424599) (lf 7969885242734605287460) (lf 11611119757)) (node (lf 1417261) (lf 900806796556959774) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 139648580960286) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404841) (lf 12349038648) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 99516339626117) (lf 116561319952468) (lf 99516339626117) (lf 99516339626117)) (node (lf 64324987297813) (lf 17046831230) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 8855401020266358947884) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8657969263) (lf 1044953871208480856) (lf 8657969263) (lf 8657969263))) (node (node (lf 972861642219094152) (lf 954855490918711336) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953443865) (lf 9371909843336049639448) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311441666201) (lf 8855392018564662329398) (lf 119311441666201) (lf 119311441666201)) (node (lf 17181802684) (lf 135249460641806) (lf 17181802684) (lf 17181802684)))))) (node (node (node (node (node (lf 548869) (lf 115457138711704186097745982) (lf 7305649321597894688782) (lf 548869)) (node (lf 1269787) (lf 1144006675268616232) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 139648178307096) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008925627905638600) (lf 123157516910646) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 1122313) (lf 3440927) (lf 127554489745446) (lf 1122313)) (node (lf 96218610196615) (lf 13423370312) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819292319) (lf 8855401011470265925660) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 1107970729612066824) (lf 1990887) (lf 1990887))) (node (node (lf 1215997189164187654) (lf 3277145) (lf 9076770951952484466724) (lf 1215997189164187654)) (node (lf 7315234829) (lf 774711504548495400) (lf 7315234829) (lf 7315234829)) (node (lf 57730333745221) (lf 9371720700947792756776) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992019110461640) (lf 1269840) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7822122132367603810436) (lf 1179683) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973740197) (lf 7822122132363240767512) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470319301) (lf 139649520484396) (lf 134704470319301) (lf 134704470319301)) (node (lf 8657969257) (lf 1153049058358591592) (lf 8657969257) (lf 8657969257)))) (node (node (node (lf 1335435) (lf 17249067201) (lf 129752305074196) (lf 1335435)) (node (lf 103364630364308) (lf 1080958479508570156) (lf 103364630364308) (lf 103364630364308)) (node (lf 1007677) (lf 7084306414808068325404) (lf 1007677) (lf 1007677)) (node (lf 1826911) (lf 9371909865326282195008) (lf 1826911) (lf 1826911))) (node (node (lf 110510650499205) (lf 3211569) (lf 135253084520516) (lf 110510650499205)) (node (lf 57727112241189) (lf 1144031966183538774) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 6641602572536254922782) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1107970729880502284) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745222791) (lf 3260777) (lf 1044936275599687736) (lf 11745222791)) (node (lf 7449468943) (lf 900814493138354220) (lf 7449468943) (lf 7449468943)) (node (lf 128107668906121) (lf 8265006128515753967656) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175177963) (lf 972867689868099620) (lf 16175177963) (lf 16175177963))) (node (node (lf 118207768879251) (lf 1080953530968047640) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 6420241640352802766872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254295) (lf 7896161322331974303790) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 118756383326216) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 129752439291926) (lf 9463472261)) (node (lf 319523) (lf 864790088797028387) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 9371720694350722990108) (lf 4362575925) (lf 4362575925)) (node (lf 17114587295) (lf 117661971955796) (lf 17114587295) (lf 17114587295))) (node (node (lf 5033271307) (lf 3408193) (lf 130856380121176) (lf 5033271307)) (node (lf 57728185999369) (lf 774702708455473176) (lf 57728185999369) (lf 57728185999369)) (node (lf 15369674949) (lf 7896017198347805163550) (lf 15369674949) (lf 15369674949)) (node (lf 7047274567) (lf 738675560972320788) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161191059) (lf 3252619) (lf 9445705851019532632132) (lf 14161191059)) (node (lf 7583686701) (lf 900818891184865332) (lf 7583686701) (lf 7583686701)) (node (lf 16040648847) (lf 7379481350381815316524) (lf 16040648847) (lf 16040648847)) (node (lf 69826438324271) (lf 1153012774474874918) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7896026202252887867526) (lf 10940022812) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730988573316399126) (lf 7896017195049270280216) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116066455) (lf 8855301945472603127860) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975260759) (lf 882780299124572168) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1543626759) (lf 3178773) (lf 101166076067876) (lf 1543626759)) (node (lf 99517145063557) (lf 900825483422752832) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564735) (lf 7896026204447548293148) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 698136016694919176) (lf 876645) (lf 876645))) (node (node (lf 10537246859) (lf 3342663) (lf 8560036937906308562980) (lf 10537246859)) (node (lf 1044936279962452104) (lf 864776900026302492) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15503777927) (lf 7896107270340352737310) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 85222218137622) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516071190675) (lf 107213659177000) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 1080973871396290632) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 105564659515436) (lf 14295916691) (lf 14295916691)) (node (lf 16040943791) (lf 108862053679174) (lf 16040943791) (lf 16040943791))) (node (node (lf 84122774184073) (lf 10603749406) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 7896107267041817853976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972287513) (lf 131953475846196) (lf 48933972287513) (lf 48933972287513)) (node (lf 1144050111280234678) (lf 135249326424076) (lf 1144050111280234678) (lf 1144050111280234678))))) (node (node (node (node (lf 548883) (lf 1153061708850118878) (lf 9002749776382260445198) (lf 548883)) (node (lf 1286299) (lf 810742494416699427) (lf 1286299) (lf 1286299)) (node (lf 106115288719513) (lf 6715326497336932417564) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008925627771322520) (lf 7896107289032050409536) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 9740205152082650513412) (lf 3195173) (lf 107764488110136) (lf 9740205152082650513412)) (node (lf 100617059360903) (lf 963886881576763476) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325151) (lf 131951865233436) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 698140415009931276) (lf 1925315) (lf 1925315))) (node (node (lf 9731956875) (lf 3440987) (lf 828753596270444582) (lf 9731956875)) (node (lf 130304812884133) (lf 864783497096069160) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933703852041) (lf 9371729708147047514152) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992019110232232) (lf 15838961772) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7822230220957885309060) (lf 139647641436195) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702322573461) (lf 9371648634557661675544) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771093) (lf 7896026214343152943150) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363565) (lf 1153056754939986038) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 7158066364012550996100) (lf 17248821441) (lf 6789140490831622602772) (lf 7158066364012550996100)) (node (lf 10551816850382935736334) (lf 13087637548) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 94905178124558540946620442) (lf 8855193845887406506012) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 9372026958916594040896) (lf 8523604055) (lf 8523604055))) (node (node (lf 92919001391241) (lf 3391797) (lf 127556637229126) (lf 92919001391241)) (node (lf 31338833174537) (lf 16107044899) (lf 31338833174537) (lf 31338833174537)) (node (lf 1614019) (lf 94568603549726) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 738675560569667598) (lf 16443580645) (lf 16443580645))) (node (node (lf 79724123619464) (lf 3244397) (lf 8707908139066776682552) (lf 79724123619464)) (node (lf 131403384971407) (lf 11543904300) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262138234951729288) (lf 8265042157312772997160) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726061) (lf 1071946881670430756) (lf 15906726061) (lf 15906726061))) (node (node (lf 100615582834823) (lf 13087473688) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772796967) (lf 7895981166252251250712) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 9371900848231422787630) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1675403390463279156) (lf 135249057988616) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 10000375941) (lf 3260681) (lf 6789140491931134230550) (lf 10000375941)) (node (lf 1368227) (lf 12080930868) (lf 1368227) (lf 1368227)) (node (lf 4094074909) (lf 8264925057125391384604) (lf 4094074909) (lf 4094074909)) (node (lf 106390194929471084095537232) (lf 131955623329876) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 11476787339) (lf 3547567) (lf 135255500439656) (lf 11476787339)) (node (lf 101716168335497) (lf 864774701003046936) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630279) (lf 7379517371482252951582) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 882790749048438804) (lf 7449927719) (lf 7449927719))) (node (node (lf 1220629) (lf 3449251) (lf 8560262136579375169606) (lf 1220629)) (node (lf 7583670313) (lf 1144013271063314484) (lf 7583670313) (lf 7583670313)) (node (lf 15973531790) (lf 7084360466799689891884) (lf 15973531790) (lf 15973531790)) (node (lf 13503584177088541540398) (lf 972878684984377400) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 13745439023113) (lf 756694358199435294) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107859607) (lf 7896026202248525037592) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 7896107282434980642868) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13798732086116386390070) (lf 7969885227341442498568) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 4764917767) (lf 3211543) (lf 118758262374436) (lf 4764917767)) (node (lf 6641602578041397330052) (lf 963875879145463872) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523358271) (lf 7822284264148849655836) (lf 8523358271) (lf 8523358271)) (node (lf 876647) (lf 9127813128) (lf 876647) (lf 876647))) (node (node (lf 9731940485) (lf 3211601) (lf 7969822192339821985828) (lf 9731940485)) (node (lf 7181017131) (lf 10470162460) (lf 7181017131) (lf 7181017131)) (node (lf 48933166964805) (lf 116558836432926) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960349040712) (lf 1098963531296833558) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117110136283283) (lf 95668451541038) (lf 117110136283283) (lf 117110136283283)) (node (lf 16308920467) (lf 14228258900) (lf 16308920467) (lf 16308920467)) (node (lf 8929188018558074372242) (lf 8855337969871575646252) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114718383) (lf 1098987171132375110) (lf 17114718383) (lf 17114718383))) (node (node (lf 119307280507017) (lf 774711497837576227) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339772813337) (lf 7896161310237346398232) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691792317210438467608) (lf 7896071254737473241142) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007731) (lf 8707836057283482812428) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1204357) (lf 1148553160883421374) (lf 6051207677487115059220) (lf 1204357)) (node (lf 1286173) (lf 864785697394393132) (lf 1286173) (lf 1286173)) (node (lf 101716973658265) (lf 7895918118056491204636) (lf 101716973658265) (lf 101716973658265)) (node (lf 104576584825608356753915930) (lf 7896161332227578953792) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 84122371432583) (lf 3326245) (lf 127555697705016) (lf 84122371432583)) (node (lf 8486322024707362447522) (lf 14228414548) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11806492703664705601592) (lf 6420223629252828135454) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8929278100447367282850) (lf 828747552983023628) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938927759) (lf 3375457) (lf 1044926379995037734) (lf 96217938927759)) (node (lf 1062944631225090188) (lf 1008898685172187176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595147973) (lf 9371756729744811786280) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960523) (lf 16510050422) (lf 7449960523) (lf 7449960523))) (node (node (lf 47830836387863) (lf 878288798956634136) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702591025317) (lf 7822131139562495524888) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098997070630109332) (lf 7896071250339426730030) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507124990184) (lf 6789077433839769534472) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 891794095449096212) (lf 2483101701)) (node (lf 10551960982613777367054) (lf 900815593925050414) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1548443) (lf 6641602571436743295004) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 9371900862525073948744) (lf 1843423) (lf 1843423))) (node (node (lf 6198790635083801870468) (lf 3211577) (lf 14496235600) (lf 6198790635083801870468)) (node (lf 2751766537) (lf 1144046255204073507) (lf 2751766537) (lf 2751766537)) (node (lf 11953940565910847266882) (lf 7895990176750040891422) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15906676933) (lf 85221681266702) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731948680) (lf 3244399) (lf 9445624786226239815748) (lf 9731948680)) (node (lf 855780147877691534) (lf 864786795630952494) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15906414733) (lf 116559507521576) (lf 15906414733) (lf 15906414733)) (node (lf 16175177901) (lf 882796796832153638) (lf 16175177901) (lf 16175177901))) (node (node (lf 118208171532435) (lf 878288799225069596) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772698647) (lf 7379481339386699038744) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881991) (lf 123156980039726) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443662549) (lf 747672310303211528) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13221666949) (lf 3195149) (lf 8781388851895389683734) (lf 13221666949)) (node (lf 29140078370853) (lf 864791188308672547) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559197) (lf 6715425576528734748700) (lf 12953559197) (lf 12953559197)) (node (lf 12987084341976450662480) (lf 131955757547606) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 24740957888517) (lf 3260741) (lf 135255903092846) (lf 24740957888517)) (node (lf 128105521160357) (lf 1080947483117223960) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217821732469624815622) (lf 9371765731446508404766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 1044920335634071572) (lf 16040927463) (lf 16040927463))) (node (node (lf 46731190542357) (lf 3359103) (lf 1071975465952673872) (lf 46731190542357)) (node (lf 1369155863667130408) (lf 12214992950) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 184725470322760) (lf 8855247897879028072492) (lf 184725470322760) (lf 184725470322760)) (node (lf 140203907735783) (lf 107762542051396) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 48929945346057) (lf 819744752982736926) (lf 48929945346057) (lf 48929945346057)) (node (lf 135801968418967) (lf 9371765728147973521432) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348821) (lf 7896161325630509187124) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310421687) (lf 1044909887320621064) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11208302727) (lf 3424537) (lf 134151425392676) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 12885450816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 7822320292945868685340) (lf 4228243487) (lf 4228243487)) (node (lf 942187) (lf 882790748243132424) (lf 942187) (lf 942187))) (node (node (lf 95118293049477) (lf 3539285) (lf 7305793448880598712356) (lf 95118293049477)) (node (lf 11745452171) (lf 783713206245113886) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 9371909846634584522782) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960348811304) (lf 11141341222) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 99516071190661) (lf 105564056191040) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638464533) (lf 15033565280) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 8855392013067104190508) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584211053) (lf 127553751547984) (lf 7584211053) (lf 7584211053))) (node (node (lf 119309428007061) (lf 819747502097350696) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953542185) (lf 8265105198911463276568) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441764505) (lf 7896107283534492270646) (lf 119311441764505) (lf 119311441764505)) (node (lf 17181868268) (lf 90169483231246) (lf 17181868268) (lf 17181868268))))) (node (node (node (node (lf 1204359) (lf 70927023611969) (lf 107762072190996) (lf 1204359)) (node (lf 10478164998020038606860) (lf 954857684640038947) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 864792845495894168) (lf 6346436651858344083484) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14899888282) (lf 9371900858127027437632) (lf 14899888282) (lf 14899888282))) (node (node (lf 110511187370119) (lf 3260711) (lf 13153992772) (lf 110511187370119)) (node (lf 1384489) (lf 1080981571400237142) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 7822176178857304195102) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 972862741059141644) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671480971) (lf 3539297) (lf 8560172056890246201400) (lf 10671480971)) (node (lf 1433647) (lf 783720902826508332) (lf 1433647) (lf 1433647)) (node (lf 128106595147913) (lf 8855256902879259574312) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 747687708499165220) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 900809545872900120) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702322458773) (lf 9371657641756916432920) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106587207) (lf 7822320302841473335342) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986913395) (lf 101164197019656) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4630618117) (lf 3326211) (lf 101165136543766) (lf 4630618117)) (node (lf 999903581552459926) (lf 11678277678) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1466539) (lf 7822194192156302082076) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 123158724870216) (lf 17114587351) (lf 17114587351))) (node (node (lf 7379454317793767399558) (lf 3506491) (lf 16509747280) (lf 7379454317793767399558)) (node (lf 57727112224777) (lf 17047249022) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940565910645915652) (lf 6715425577628246376478) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369543845) (lf 1098963530759962638) (lf 15369543845) (lf 15369543845))) (node (node (lf 3422740499) (lf 3195253) (lf 1153029265336959044) (lf 3422740499)) (node (lf 1071961176664227982) (lf 1080959577745129518) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1933452) (lf 9371954888128416448552) (lf 1933452) (lf 1933452)) (node (lf 15906676909) (lf 1044926383417786406) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782145159) (lf 864780749122306076) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424633159703) (lf 9371729699350954491928) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 7379562419573154644020) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443547829) (lf 828737103596027912) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1006706695) (lf 3244303) (lf 7231952421693516349462) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 12215148598) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548469) (lf 8855247889082935050268) (lf 1548469) (lf 1548469)) (node (lf 15101313240) (lf 139653010145376) (lf 15101313240) (lf 15101313240))) (node (node (lf 86321394720907) (lf 3211591) (lf 6789149506826970382372) (lf 86321394720907)) (node (lf 1044936279962468516) (lf 774704907478728732) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13490512007) (lf 8855301933377975222302) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 738675561106538518) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801187861) (lf 3506559) (lf 1071984262045827152) (lf 46732801187861)) (node (lf 3557187603) (lf 1144019868133081152) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 9371765739143089799212) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 1098986071620747332) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 48932092846101) (lf 900827138461597726) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653869361651925158) (lf 8265006119719660945432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348761) (lf 8855401024664405458996) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310192311) (lf 666609716033650700) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13355835527) (lf 3490077) (lf 107763280150566) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 1144021520621748288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575599) (lf 8265096193911231774748) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 972862740790706184) (lf 1990885) (lf 1990885))) (node (node (lf 6346382602072256233604) (lf 3490135) (lf 8560181053094384680996) (lf 6346382602072256233604)) (node (lf 3020251173) (lf 963857191340261406) (lf 3020251173) (lf 3020251173)) (node (lf 57729259986953) (lf 6420241649148895789096) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608430249) (lf 13154607172) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117108525670533) (lf 117660831580246) (lf 117108525670533) (lf 117108525670533)) (node (lf 93089501971846011145191444) (lf 5829873772398985314328) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 117659287601196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211025) (lf 1071975468972752984) (lf 7584211025) (lf 7584211025))) (node (node (lf 972878684850667668) (lf 963862690173468712) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 94298575369917379513745432) (lf 8855446045267516456984) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 123709622493385) (lf 116560447045686) (lf 123709622493385) (lf 123709622493385)) (node (lf 16376496316) (lf 140747018862606) (lf 16376496316) (lf 16376496316)))))) (node (node (node (node (node (lf 90119) (lf 115457101795695841518534718) (lf 7969732108252646506510) (lf 90119)) (node (lf 237595) (lf 783720896249823267) (lf 237595) (lf 237595)) (node (lf 101717107974313) (lf 6198817663272125448220) (lf 101717107974313) (lf 101717107974313)) (node (lf 1008925627905638552) (lf 131953610063926) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 40134926082057) (lf 3490079) (lf 130853024677926) (lf 40134926082057)) (node (lf 127005338443943) (lf 1144024264971190339) (lf 127005338443943) (lf 127005338443943)) (node (lf 17114325175) (lf 117658213859356) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 1153006725885853704) (lf 1892547) (lf 1892547))) (node (node (lf 1215997190170861574) (lf 3342681) (lf 8781695104366632828964) (lf 1215997190170861574)) (node (lf 95119232770189) (lf 783718703803252776) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166948361) (lf 7379481348182792060968) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110461608) (lf 14496784472) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7822230220957885309074) (lf 1335440) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101716973740181) (lf 7895909108658213191704) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 98967723868206) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584161873) (lf 1099009161364930670) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1597579) (lf 141304358772929) (lf 134150351650836) (lf 1597579)) (node (lf 103364630364300) (lf 11543085091) (lf 103364630364300) (lf 103364630364300)) (node (lf 516147) (lf 7822176177757792567324) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 123158187999296) (lf 6510338135) (lf 6510338135))) (node (node (lf 92919001325701) (lf 3244337) (lf 140750642741316) (lf 92919001325701)) (node (lf 3825541159) (lf 15033720928) (lf 3825541159) (lf 3825541159)) (node (lf 581699) (lf 7084324430306089467934) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1153006726154289164) (lf 7852564517) (lf 7852564517))) (node (node (lf 11745353871) (lf 3309929) (lf 1062950674377605176) (lf 11745353871)) (node (lf 61026049777679) (lf 963864887921655852) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874296258756) (lf 105564391079976) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057873069) (lf 972867687720615972) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87421443301511) (lf 1080971123154092056) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857884217955877012) (lf 6641602569237720039448) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 8265096203806836424750) (lf 65426780905495) (lf 65426780905495)) (node (lf 16309182643) (lf 127552476479496) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 10000343173) (lf 3178761) (lf 135249997512726) (lf 10000343173)) (node (lf 352291) (lf 864790095440904244) (lf 352291) (lf 352291)) (node (lf 4362575917) (lf 7084333436405832597532) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 9371909876321398472788) (lf 1843297) (lf 1843297))) (node (node (lf 2885804043) (lf 3440961) (lf 135254426697816) (lf 2885804043)) (node (lf 101716168335525) (lf 783709907710230552) (lf 101716168335525) (lf 101716168335525)) (node (lf 14295801989) (lf 8855247890182446678046) (lf 14295801989) (lf 14295801989)) (node (lf 7047274535) (lf 747682760227078164) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013723795) (lf 3277175) (lf 972886377069412422) (lf 12013723795)) (node (lf 4362461225) (lf 954862086713409588) (lf 4362461225) (lf 4362461225)) (node (lf 16040845455) (lf 7895990184446622285868) (lf 16040845455) (lf 16040845455)) (node (lf 13503584177088541573222) (lf 882806692436803640) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 7896026205551489900678) (lf 10469531676) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107957927) (lf 8855247886883911794712) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 105565196386356) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975162455) (lf 7969876220142187741192) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 2617368583) (lf 3195157) (lf 107763145932836) (lf 2617368583)) (node (lf 125906229469349) (lf 954868679756480547) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592311) (lf 100066027552796) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 698139315229851656) (lf 942181) (lf 942181))) (node (node (lf 11610988683) (lf 3195211) (lf 9076545771971115532324) (lf 11610988683)) (node (lf 1400875) (lf 900805697045331996) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 109961766567966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 972862741730230294) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108257235091) (lf 94568939913260) (lf 117108257235091) (lf 117108257235091)) (node (lf 16308936883) (lf 13422952520) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 9371810775139363586092) (lf 16309215443) (lf 16309215443)) (node (lf 17114718439) (lf 972886381565771846) (lf 17114718439) (lf 17114718439))) (node (node (lf 101715094462613) (lf 13087522846) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515577) (lf 8855337958876459368472) (lf 1515577) (lf 1515577)) (node (lf 53332287234073) (lf 9372026952319524274228) (lf 53332287234073) (lf 53332287234073)) (node (lf 1112522164304265398) (lf 738667310071709708) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153061708850118846) (lf 9076536752677232869390) (lf 77978150488493595035746308)) (node (lf 1302683) (lf 810742501865848876) (lf 1302683) (lf 1302683)) (node (lf 101717107875993) (lf 7084261378811794538524) (lf 101717107875993) (lf 101717107875993)) (node (lf 778333) (lf 8265042170506912530496) (lf 778333) (lf 778333))) (node (node (lf 79791760605869319544422404) (lf 3227941) (lf 108863999754296) (lf 79791760605869319544422404)) (node (lf 127005875364007) (lf 1008922875703066708) (lf 127005875364007) (lf 127005875364007)) (node (lf 9371810785588483047582) (lf 9372026939125384740892) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925283) (lf 10403020812) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365063) (lf 3490139) (lf 8560118003799113007142) (lf 87420906365063)) (node (lf 130303739076749) (lf 900812294115098664) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874249) (lf 7379508369780556333096) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992018976014504) (lf 15973179502) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1237015) (lf 139648916652158) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 6641539518842936737816) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470204565) (lf 100067235512366) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363561) (lf 81372987424776) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 1089541) (lf 1157564758318907584) (lf 7305649324896429572116) (lf 1089541)) (node (lf 10551960965571011592206) (lf 1144008874291871788) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564861) (lf 92369446043676) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 139650862661696) (lf 6376054815) (lf 6376054815))) (node (node (lf 110511187435657) (lf 3424565) (lf 130855172161606) (lf 110511187435657)) (node (lf 57728185999399) (lf 16107462768) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630403) (lf 9371720695450234617886) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 747682759824424974) (lf 15638241477) (lf 15638241477))) (node (node (lf 79724123619464) (lf 3309933) (lf 9445840952411284226104) (lf 79724123619464)) (node (lf 105015105872015) (lf 1144008873016803372) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044953874296258696) (lf 109962437656616) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175177957) (lf 1098968479434702884) (lf 16175177957) (lf 16175177957))) (node (node (lf 118207768879239) (lf 1143997876691820568) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772796951) (lf 8855211858086892765208) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038389123694614) (lf 8855401021365870575662) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1675403390463148084) (lf 140746616209416) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 11074117765) (lf 3293449) (lf 7231862349700968775702) (lf 11074117765)) (node (lf 1400995) (lf 12080144436) (lf 1400995) (lf 1400995)) (node (lf 4094009373) (lf 8855220867485170778140) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 9372026969911710318676) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 765696608578928779) (lf 3178821) (lf 140753058660456) (lf 765696608578928779)) (node (lf 128105521160359) (lf 900803498022076440) (lf 128105521160359) (lf 128105521160359)) (node (lf 12027736550504451858498) (lf 8264961087021922041886) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798663) (lf 891797948303196180) (lf 7986798663) (lf 7986798663))) (node (node (lf 29139004465171) (lf 3187075) (lf 9445705852119044259910) (lf 29139004465171)) (node (lf 7583834157) (lf 900819990696493110) (lf 7583834157) (lf 7583834157)) (node (lf 15973728398) (lf 7379508371979579588652) (lf 15973728398) (lf 15973728398)) (node (lf 140203907735787) (lf 1044936279022436408) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 31337759301653) (lf 774708756708950046) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669479) (lf 8264961083723387158552) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061472918) (lf 8855337974269622157364) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13798700558169410289718) (lf 8560181037701221892104) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4765048839) (lf 3277079) (lf 127554355527716) (lf 4765048839)) (node (lf 8412526040113757855906) (lf 1080969474624847936) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228309039) (lf 7896071240443822080028) (lf 4228309039) (lf 4228309039)) (node (lf 942183) (lf 738675560167014408) (lf 942183) (lf 942183))) (node (node (lf 95118293082253) (lf 3244369) (lf 8560118002699601379364) (lf 95118293082253)) (node (lf 11745468587) (lf 1144000076923781148) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 9371900839435329765406) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040680) (lf 11006148635) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 86321931657349) (lf 107214061830190) (lf 86321931657349) (lf 86321931657349)) (node (lf 8929043885775664726162) (lf 1144030863249358932) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 109962706092076) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017710) (lf 1107994370387132486) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 119309428007063) (lf 774711505823563816) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953558569) (lf 8855392002071987912728) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691792317210304249880) (lf 8855301946572114755638) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17248985325) (lf 6051198666989325418510) (lf 17248985325) (lf 17248985325))))) (node (node (node (node (lf 1335429) (lf 2105473) (lf 90169885884436) (lf 1335429)) (node (lf 10478020865789331144716) (lf 900814494413422636) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288604825) (lf 8855148809891132719132) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827027) (lf 8265096213702441074752) (lf 1827027) (lf 1827027))) (node (node (lf 92918464454791) (lf 3162407) (lf 135252279214136) (lf 92918464454791)) (node (lf 8486285992611741450374) (lf 14227767363) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197744825) (lf 6641584558137745408030) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315726437) (lf 882790748511567884) (lf 7315726437) (lf 7315726437))) (node (node (lf 10671497359) (lf 3408225) (lf 8560262118987189125158) (lf 10671497359)) (node (lf 1062952877763674252) (lf 1080956279210246184) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 110514274869385) (lf 7379517376979811090472) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 16509788278) (lf 16040960235) (lf 16040960235))) (node (node (lf 47832447000599) (lf 756694357796782104) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702591025301) (lf 7895918115857467949080) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098995421161226388) (lf 8855301942174068244526) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140753663541484) (lf 7305586267904576503816) (lf 140753663541484) (lf 140753663541484)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 972858889278717972) (lf 4630585349)) (node (lf 105014031999119) (lf 1008901984982138926) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564851) (lf 6715389547731715719196) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 8855401035659521736776) (lf 17114603743) (lf 17114603743))) (node (node (lf 7379382255801213173892) (lf 3277113) (lf 15570108496) (lf 7379382255801213173892)) (node (lf 7046766629) (lf 1144046259834699888) (lf 7046766629) (lf 7046766629)) (node (lf 11953868501719538221060) (lf 8855220868584682405918) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906676901) (lf 972862741193359374) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731932296) (lf 3285391) (lf 972885277557784644) (lf 9731932296)) (node (lf 1071961176664260774) (lf 900815592649981998) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1933508) (lf 8265105207707556298792) (lf 1933508) (lf 1933508)) (node (lf 16175177901) (lf 891803996086911014) (lf 16175177901) (lf 16175177901))) (node (node (lf 100615985488007) (lf 756694358065217564) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424767508519) (lf 7895990173451506008088) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881943) (lf 131953073193006) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662517) (lf 7969741112153366380552) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 13221798021) (lf 3244301) (lf 9002749780780306956310) (lf 13221798021)) (node (lf 88253503491431971867082756) (lf 864791194952532022) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581245) (lf 7084360458003596869660) (lf 1581245) (lf 1581245)) (node (lf 12987084341976316444752) (lf 9372026971011221946454) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 9887652997285959254020) (lf 3293509) (lf 140753461313646) (lf 9887652997285959254020)) (node (lf 128104447385737) (lf 10201727000) (lf 128104447385737) (lf 128104447385737)) (node (lf 12027736550504384708614) (lf 7379562407478526738462) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 1071941933398343700) (lf 16577798375) (lf 16577798375))) (node (node (lf 46732801155093) (lf 3383707) (lf 1108004263508508752) (lf 46732801155093)) (node (lf 1369155863667114024) (lf 1144014370574942262) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 184725470445649) (lf 98967589650476) (lf 184725470445649) (lf 184725470445649)) (node (lf 16175194343) (lf 972885282054144068) (lf 16175194343) (lf 16175194343))) (node (node (lf 48932092846103) (lf 864780749256523806) (lf 48932092846103) (lf 48932092846103)) (node (lf 105015642742935) (lf 7379562404179991855128) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603593) (lf 8855392017465150701620) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805995245751) (lf 1152996279988125704) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13355786375) (lf 3375389) (lf 135250937036836) (lf 13355786375)) (node (lf 1368103) (lf 13087801408) (lf 1368103) (lf 1368103)) (node (lf 8523341871) (lf 109961632350236) (lf 8523341871) (lf 8523341871)) (node (lf 942147) (lf 891797947497889800) (lf 942147) (lf 942147))) (node (node (lf 10537246853) (lf 3359063) (lf 7969876235535350530084) (lf 10537246853)) (node (lf 15772016811) (lf 819742003264143390) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 123155906297886) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960214593576) (lf 11141079078) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 117108257235077) (lf 107215269789760) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325255864357) (lf 16107307120) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 116559775957036) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 130852286480464) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119309428007049) (lf 864783498371137576) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953542169) (lf 8855401009271242670104) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622509769) (lf 109963377180726) (lf 123709622509769) (lf 123709622509769)) (node (lf 140753864851644) (lf 101164599672846) (lf 140753864851644) (lf 140753864851644))))) (node (node (node (node (lf 1335431) (lf 70926084087873) (lf 108861583835156) (lf 1335431)) (node (lf 85837127663780156267462668) (lf 954857689941966892) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 864792845361676440) (lf 6420223628153316507676) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510321749) (lf 8265105220901695832128) (lf 6510321749) (lf 6510321749))) (node (node (lf 110512261111943) (lf 3309863) (lf 118760409858116) (lf 110512261111943)) (node (lf 2751782949) (lf 14362632278) (lf 2751782949) (lf 2751782949)) (node (lf 140750441922748) (lf 8855193846986918133790) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 1044920335097200652) (lf 7852630117) (lf 7852630117))) (node (node (lf 11745222795) (lf 3178857) (lf 8707746009480191049784) (lf 11745222795)) (node (lf 3154468879) (lf 810742500590780460) (lf 3154468879) (lf 3154468879)) (node (lf 128107668906181) (lf 100066832859176) (lf 128107668906181) (lf 128107668906181)) (node (lf 1639371844329750628) (lf 828752501791981604) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 84023517546404981246148614) (lf 954870333587488792) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 7379454317788934766616) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106587159) (lf 7896107279136445759534) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577896691) (lf 107761266884616) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 108861718052886) (lf 2483200005)) (node (lf 999903581552459918) (lf 11677491246) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1466523) (lf 7895981168451274506268) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 131954818023496) (lf 14967038111) (lf 14967038111))) (node (node (lf 7379454317793767399556) (lf 3522875) (lf 17180917840) (lf 7379454317793767399556)) (node (lf 3825541129) (lf 702645114417414168) (lf 3825541129) (lf 3825541129)) (node (lf 14295834821) (lf 7084360459103108497438) (lf 14295834821) (lf 14295834821)) (node (lf 1892455) (lf 1107970730014720014) (lf 1892455) (lf 1892455))) (node (node (lf 82814444134824463330082835) (lf 3277173) (lf 8560262135479863541828) (lf 82814444134824463330082835)) (node (lf 8781505959233624260750) (lf 11678122030) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15839297676) (lf 131952670539816) (lf 15839297676) (lf 15839297676)) (node (lf 1941677) (lf 1071947981182058534) (lf 1941677) (lf 1941677))) (node (node (lf 6715326495144419672198) (lf 864776894858919964) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93694038668630720082395158) (lf 7084360455804573614104) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164807) (lf 7822284277342989189172) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443416757) (lf 7969822176946659196936) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1543577607) (lf 3293455) (lf 1107967979624726550) (lf 1543577607)) (node (lf 88255274414894044026257412) (lf 12214362166) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12684992669) (lf 98966515908636) (lf 12684992669) (lf 12684992669)) (node (lf 17181712606) (lf 139654083887216) (lf 17181712606) (lf 17181712606))) (node (node (lf 95117487743115) (lf 3227975) (lf 7231871364596804927524) (lf 95117487743115)) (node (lf 1044928033423917192) (lf 783712106733486108) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 127008023060679) (lf 105563719991326) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 747682760361295894) (lf 16040911047) (lf 16040911047))) (node (node (lf 83418980732527781374738436) (lf 3539327) (lf 1099005860212703312) (lf 83418980732527781374738436)) (node (lf 7717953587) (lf 954873081829687368) (lf 7717953587) (lf 7717953587)) (node (lf 5839167571) (lf 7822284272944942678060) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 1107993270875504708) (lf 16175194287) (lf 16175194287))) (node (node (lf 48932092846089) (lf 963877533244899358) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653869361651925142) (lf 8855301930079440338968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106505241) (lf 117659824472116) (lf 48934106505241) (lf 48934106505241)) (node (lf 135805189939383) (lf 6051207673089068548108) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11208417415) (lf 3522845) (lf 108862791794726) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 1080973874818842696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575583) (lf 8855392004271011168284) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 1044920334828765192) (lf 1876163) (lf 1876163))) (node (node (lf 1171471) (lf 3539287) (lf 8707755005684329529380) (lf 1171471)) (node (lf 3020251149) (lf 1080950781652107294) (lf 3020251149) (lf 3020251149)) (node (lf 48933703852101) (lf 7084324435803647606824) (lf 48933703852101) (lf 48933703852101)) (node (lf 132506789388457) (lf 13154345028) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 117110136348821) (lf 131951059927075) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593337380) (lf 6198808653873847435288) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726246480931749908) (lf 9371909854331165917228) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129722695761) (lf 1153040260453589080) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7969822186296669536392) (lf 1080956280485314600) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11511025036863824265240) (lf 123155503644696) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622493337) (lf 8265105215404137693238) (lf 123709622493337) (lf 123709622493337)) (node (lf 2089087) (lf 6125057700878335901710) (lf 2089087) (lf 2089087)))))))
set_option maxRecDepth 524288 in
private def p39767 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x185c2e752f78bea4bd62b085caa5e71e7c35c8694a5e315cc25d52e9894a01b427785a725ce4ba40cf52ef8c1a136430352ed8d7216249265187895a461a975c3bd25a124a646089290ddd3f9e01a80311fcd4ba643788e0a5cf1b3c2d384d4a5cb4ad4031892725c7023c427c913109d4b860f6807301750f8e371807709cd0f861f0843707c54b7e356870aa457090c91552d1848a4b4296ec245076e0abc13f925d0de94b6e44d885d928a217296cc5bb09cd4b5e00a8011037d4b5600881c0a5a70914156827d24e6023a968c6c700d609fa967c19f113a21be49b886ea59b0b6429280bc875309940c083a5875210c41d252cb84121fac3148479100645e411852c98c7613642e346338c6619728ddc08323754b1e31a865ea39319043ad880c838f122c8e441c3838e00740e152c587ea4afa961d2c3258a41bc15c9094a58b0af41629064a5873e9c7ce82bb1f314b06125804f04d94afe5e483fb1b8d4af695e90232126073c82152bda57a406c0eb9012a57b07740e8903ca57705040c152b98bfa19728c6c02301ca463295bc8290cbd4ad636286f2a5671af413a52b18b0e1872957c0cb01f908fe21a842f0c7208fa956c11d00594aae3a0854885371214244829aa553120c1ed52a78d2600b2952c14103814a8e33c92a18cf61dba94fc8c112514a76363806f0de620cc48f529b819604a23f4c63b0c391f963f286850fd1466610791990c394a660b5916aa52f0934372829aa52b11f48e748bf92be10b446688bea5270f0c948c95b11632534458528f8dba20243f151cb8912472a113c20d044d4a3631c865ca517158c3d4493d92a224f2178c24f05e200b292bc06324ad4a268bb841703054a1e1db827ea50b11f424c48339066236c2695283803e1a52940c6d309a7129c269527f894e01bc26a527d912224fe49b893ea4f70d8c221527980aa061293bc24d0dc21a5293ac27f24e7232c42352718a461c12937c6350a9549b616686e100ea0a5a935c071244549a62c0924ca4cf0234446c88d24cb254442452639246229e4a288a6a4c31bc492fc27d24bb232c48f525b929e228a92cd24111d5495e25384d324ab0234929c8db129e211a928c2ef066923ce4a688f2a49f1db4094854aa49b12b4290924b8096132a924c6950f461872923c51f0e09491636a870684bf090c8db825ea487112424a44b9894a12e2267c4a7099d49064a788daa47f48fc842829f20dd48fe15b82ab20c548f600380da84b7090c12d523b80e602da91cc071246f01dc2a54ad395a62b2c0ce8ac0a46b1b543825233894a1a6c28084b8a463215c447522f8c6a1972916c7a10c3948ae1ba869d007e0972914c69b0a0a1bca913c24500d60ed413e922587fe225c4a788b2a4470bbc0668128a4431efc3fc521f8282061290ec645091a204a8c4c4852311486e25f8538a43318f43ee8810a42f08242388193046148563dd87b50d29484e48c891b119108f6107823ca4231204409520f8b5a48364208884894719043b0881308721c6a0c6c7f90ff61e7c3598694830f061c00a818c8943092c02486bb072a0b4c13940bf894610bc25040bd817e004405e4837909220d600788371069482e32988052413255448a4875929a21d2903c48b1029481612683cd059e0a62901c7790d821bd2900c487101d47fe2c68606a3fb16e427351fb8b0a18728fcc0cd065204a28e9c0090002474a8fbc36b088547d61b183dca3e701540c451f1a3c622d28f7c94f123d47b60a081c4916f24dc45b51eb80c642a28f4c4ad0496015c01651e78ac218728f2d1e50de5219e4a888669263253c4984ebb9d7618728f2d1e31241235e48988d6a3c7254444651e18f3e1f9a8efc37108312256029839d031120fe41f8894819f084c06751d38d361bcc8d884ba920b24dc4824881a3a622028eec7410675476e3728298a3b3093414d51d7828e06fa8eac141037d474e4ab8914a3a305f40b5802c82ef059c0bb802ca39f0bbc19d51cd8a8a42a28e5c643041e049c11f51c98c821db440951c7849a1b9c14d51c591a6215e4a28856a387115c24f51c1980a105c6a051b9841a46e2434c93710d124b64a2892ca37f209439f8d62a37b254446851bb8dce0a6247bc95711ed23f643c891691f7246c47e4841908223ea8d7c20d235d46e622a8226a36f235c4898892a36b114c8cf51b3915e253443d51b191a2254449051af88c6089a8d6c2ef066d1c3e36b87048e1b1c3433c870ea35706042638598a353114c24c51a7882e12628d2c41322e90cfe1f2843d067d468e07b8226a343093c1288442a33f0bbc18b519d88c21cfc3fe519b918a21e64a98878a333052411e48ad92a622b28cbc4b10c3946562af85ac863303e41348318a3270d8c8c8c2ef08b2110a8c7c45b02e245aa8c6c2270446116c0c4518b82f2080a8c4c20f035208f28c3c6b90995461644588cb929e225a422c8451195460e0a0802ca303083c11f517f8ac216528bec8c322f7255c440517992ba221e48d888692ab255c4aa5177882245d62288498a2e71164189517192aa255c461516f841a03ec43ec45f044d210e421887ca2db1a2c33d846322d608943fe81710f8108961068173044945ae1068224a2d3081c31084490435459e104862b08d608c232bc0b30405195632b860f0ca9459638d84410c39) (ReplayFast.packedGroup 6 0x129c26a427d848a09f2403c7eb100d200e3f5880289af129c26b48058fd62012466c50525e12226466888890ff233443f48bb923622ea09fc91b027d230648d8918907b230441e486191822182428c8c110a1238e48988e290e3244c438485f9226217a457c94d115d22ae4a988aa90c7254c43148bd92ae22f241dc937107523be49b894691d3251447748a992a222a21b0c95106c121564a888549063253c418461592221852473c90d0c2922f648486149177243c30a48ab92161852299c8e90a6522a64738532885b22f42164863917610b21b0c8a906c120ee4558360827f218c09f400f9076003a41cc839001d20c6418800e907b20f4007533d80d24cf2319c5f10c654b360fb92cca63301bc98c43e3895e0f8a14dc24d05354ace12592b2a4db0934936528180de4a02915c2bb245546a623e91a8a3f301ec8fc487d841a21f20a5c21102950be612782f8852f093414b4295849a0a52111c20d044508a6106822884eb092c13a4273849609ca137c24b04dd09c612582708527093414944e7895e139a1b7c25106dd15b6258856c84db092c136423b841e08ea120c20f048108e61078238a3b701fc8ed538d8c824e329c1c6e32705481603f9204a433121c90c51c78106471a9ecc06900de3ffa9ebc43d08720f729eac24d0386045414953d3834200b29e8c10900594ede28293b6863719943a4427f8d8e09149da827e862b0c54219831aa79f1ae48fd85cea79b1d7c3ca53cb829a07f29e4c7490cca1bba978c04125e149861559260a78f046409953c58d864ed497551ef8a3612bc2dc83e2912f1b1444b91ef25694cd699a88e2a32718e430543318906464a14cc2cd00ea093493686e106560cc414c53c386e206229e0c075059a4caa450c8c111414e2e40487e491b70b049c54897848a129c44b88db04fe13541d5859b03894efe078853c85330a6492fc3c70885480e155824524060c8c92f53bd8c76152a9cec6dd2739498612283230ef249829ddd25d0de14ee6025852125c14ba609d92e8a76f010491491b125e148961579224a6731f3c439d33910e54ed692e86f2a3b709341ec91daa76718ec2e553b1849a0f3c3728294a75f190c2a4532b849a4caa9d6c5792757245c478c95311e14ea61b88160a5e3129434d92f0a72b129c9ca53a78dca0f3c8f053a5a45a18740a4856ca7474c043f044bb894a12ea9d0c6990de54e7e122827ea73b20243f0539b8d8a134a8ddc24d23754e6601981db011d4e5e08f802ca72b168c26a52fb848a4bea8ddc3cd23754e4e3639314a7231a6c36087790de14a1e3cf86b9250d4cae372932aa53f214494f86f0a71f4a7c428538d8eda481a9c5c7810de14e2609d81d1033d4df60f8937ca70f49cc044533f8b864cfa96cc08125b1160e2c1861ca70b150c30e5383895e02042e284e68017002c08246758e9219d43e7520b8c52482a9c0c5e117e124d619086d3048a129c9c089351276251446088df1136218426b8281033a041a9c0c7130eea1d22495c951125521664a78858a693251449a525b860a1a849a44391a4b60d4a0f7c1ef07214b3e1de85a7259e4c629bdc6d300de0914191937aa6ff07cc9bec04701754dee389827d0e922284460893aa62f1abc98b5379818204129bbc2f506694dd631b865ea6e7046405e53178b164c5a45cc957117210b2996c6d926594dc609d81d10ae601040b05315848a0aa498a536f8c6a196a9b6c79f0fc14c162d19304a6d7198c269536990a2230447284d1894e1342982c4a726094d9e22e839ea60b0ab43699305076a4c62480c8db129e24042f5536587564c46037931126314d8e12691baa6c3079405d535f86f22b229a5c06f26954c4698888a0920f04ec2b9819f0bd621cc4608906a6bb1ab43c79244a6b71b5c8f044cb895a132a982d30509a94d662699357820a217446f53558dae1c1a92dd25b112d492e369806f24954d4e58c80af17454d4636d82d1265f148c997534f808215cc09d84bb033e233c435c94f10d54d361dc87ce8cd719ac33183b504fd0e462de83d103850e1e1c8838708854d2e987930501254c4e989808e8127091404953498e261c829a3c397030d4d163d287e2a5b31b64257851925b14d0e343868900594d0625383bd25ce4c64982d30511c54cb6357932ca67f16fc30e51fd895e1b5c28c91fca67b1b2c269533b8cc6495a99cc8c112954cde36784a725ce169c47187d1266b244c4a45333849a0a624a0c94f12814cc636c8515265f1abc38552878b1e0e5c3e040938da24a1a048c0910002024a996c5150e094cae1e78298a653129401b84baa3db079c8f65317895a4c5a993c6d324ad4c9608c8134a64721e4441532185ee110a932c5450269234693288d0a63f08840c5531d806e4be298dc2450da20ef413f531780aa4c5a98cc2450da609fa902c6db24094c5e28f84caa4eb09140e983b524ea024298ac32104f94c4e428931191822394940530f894e1b3c2d084d4a61b1234322823c8f3b169c3ce87cea617249c379492992522282912c3b506f248949685309a37a2372925d24b11414c1e2c6839703114c16489889e906720cc46753038dba202494793018d161dba2d9c5b70b66187297fc6f325fb490448f52fb864609f297cc4a50d4a15c425d524b9182239426945cf895e145c92545cd8b9a)) (q (ReplayFast.packedGroup 6 0x4b7416c86af099643762a693f30daa4b7c2ca43b78e1241ac03b83e3259e4b4c1db81f328090ede0e5940503ee4bb491283b6a02b4f5487782ab21b90ede1d283e1209a412c80a83b71b752bde57b8538a827504ca14d06909d6419a827d05109d6413aa09c077259e504a41cc85d10713f7e2b98b5e90673f7c8299051209e1b14034803d106648ca82bc8e911a52bde57b8ff495fb3fcc1f1900f0b4a38e257bcafd28562bdc57e940b28512bde57e942b15ed405680a904d06f2415aa15c1f303ee4bb4099942aa44b41bc80b906520ea4894831542b874a2d14832901706f241d237bc91f0deb1bdc33186f49c6f168c6958e0d06a238da57bcaf715fa50a60998709284f2d84a0fd06920da168c81c536b8d6a14f2879c58f230d2bde57e870900ee0f8c96994210a9e1904321936b03ee43cc57b536b8e122bf403b83e325a6508427386890cf2012c265936b026602e4831840f283d2bde1f08af716c22d3c5b4819d0f924162a0fd03920ee0ef46fb536b809612b40fe8167005a033c17a936b21e702b4879540b80ee4b3a57ed40b00ee026c57e94198a9a503e36a932ea8172bf496786af0a9a1b54382878b0a792bf68358afd00ee4fb257ed06b15fa4fb29facf230c392bf657e870920d60f8c96990f303ee501219fc483067d4f6621e83e4a1e70f848329063076e347c157906e9fd7190c11d4afda0d64fb414e84e725a61afc16e81f71fd52bde1f08afd15ee2c0c3e490f3076e439a9b5c3e120ca418c1db8b33064e41ca1dbc3b5076e41629a7d36b09711c2638493f4a32701cc9734709a32601cc9a792cf0e12011c02593d8a32701cc9a792cf0e12012c00a906b274607b40e081c5090a464c8c05409a1c20a9c87553fba00a13ac80153f580e61c2400a92e6a7cf4f9c87553e9a1fa0aac87053d983da02845b093f3245e164c5b18b5f0baa41b29a7c709002a01cc9738073269e07ac0f693e920c94d3e0398709002a029c9735307a362508a87fd25d284543d687e900521c24d3c36394251196247c37894230d2e43d429a90fe8e131c24039940b00e64c1c967870920d60a7416882d921ba4004875806727c613cc87681ed0a964e4e31a860a9fd74fec9fa8067064209f444d885d020a030c7f5850b1fd14c1e384807320d650240f692e1283e506498382cd200243bc9c990eaa60f0a74835860b0c8e4c1c80490051ffe1e1ca079280a60f4c1c2ac88eb119649049ec90fd250243929ecd42521c24f649cd542580ce0c84363827ca60f4d3c3c390e50da64b6c9839310a8471a6c37854218dbe139aa0fc073281207b4a0c941da7da41aaa0dd00909ea4012a0cc4e70dbe505e30594158c6a153aa09d06f0a02419aa06d0090a02400aa04c70900e65024a06940aa8231b143c384d3281f49642ac540da0d64b7414e9065059a4ffaa05c0bb03d64192a04c07320d6139c96986df280a3fd4837906320e6501e0338950a80b41bc285906ca7f7401c2859008a7eb438c28590e4a5b7019c190827d25b6041a99bd2db04f540be17f837310c5383e87d81dd205d1c261f3807320d64cdc05d92e103ca41b49f492cf0a9a4fac9f9922f0daa4fd4384878f20f202fc32584931c1d4fd680b906d07ce1abc35690670b260e9483a857306f2372a9f4d06d20d641bc28593e920d24fd48ed82c127f54fd62859063055e34ba9f4d06f0a164fa299bc073053a4cdc9fa82d1259e4ffa1cdc39b0b21500e9ec900727c6438aa00c573096d4ffe7fa906920c64fe603493e2a7b74f6c94053f5a66e41ac9fc81ed27ea4ff67fa906f20d24e4e03486c50f0e4e4a9fcd33700e64fdc9fc53fb8d8a1e1c37a891f2482134c2678069200e168480753f9a0da4b9c0a0901703ba2fa29fbc0ad16cd4fd603993e989ce4e0c96986df1fea4bc6837906320ee4bc4839533780e64fa40f6933727e30504973533780e64fc49f481ed266d4fce30b854aa66f4b3c2a686d5262a4b9c0a49336a7e341ac03983e705ba4fbe96993eda0de13d483453e987ce01cc83593e9259e4fae83684f320d14fa616e92d325b94f9e16090fca7cb037401653e3a5021b4c19093daa7c318e48c052dda5ba43ec27a9100a7bf12b4070802ca7bb4a043698321054e4f6e47288a104f94f5616082a721c94e963708296a7474e8c87d84eb21ed4e8e27f84f321e94e4e26988df11d21564323860aa69f1e1c87e53418f060de45e353378e0a182448486ad0b2d4c563c792c70c154c1e11593058756070a979c643091a4602978c06724b71ddc92d52e78382071424292e58c86460296ec50b09e643f2969c6e709cd4b3e36c84e6a58b07449a75275a32e4e92483c1d1120d498603f93d4926b019c49a525b8d8e4b72923c06125a5480e27e92e4a37f0ab493a4957904646fa4a9c6c724c1236e34b88da92a31b1c901494f8dba4e8a4a6c06f259d251e0369336928b01bc982493783ea4c1a48dc05d272524663ba925a9227018498a466b80d619aa488c4ad25e5243e0379340921b129c973490b89224b12484c6af248d086e103821a845b08241164233841208ca12cc24304b1095e121825684bb090c12e421d840e087210fc207043d085e10382168433081c10c44b5894a12d225bc4a5096d12f625284bc84630824118422f841208ba140c245050109ee122827a89ab) (q (ReplayFast.packedGroup 6 0xef4325907720f24e2c2a646498d2e1dfc37644b7872e16420afc3b703d607c48378067048a072c25284e920d612dc06890391de63bbc80b8041119a15cc09d88cf11aa20c443489050192057a25bc4e920723f8425b90168b3f0edc28b9066896f010406184b682bf4dc40af85ef0bd61134310821d0c92167c45e8876896f129409d85731062233c25b45e9876e13a414e80ab016202cc04f85e90a4a147438185230dfa0b64835883321c2438c5bb8ad716e61e242ec85a10a9a4fcc8748b6d21ce24d42c8483392a24004803900510663fcc0eb85a317f120ce803934b201e4d948019007038a1f9c0a0879f10663fba4a8c32127f2262c56b8987167e43ac87d8e0f03ae41440a092a5038a00b42429376906716642b981dd17e117a61db906b0bd213a414e900921ca4fe487e851b22020c8403380b3016220cc82989510d9a1b448839109173e442c3c4864b0ab223ac42c88cb020e09ec11583ab03262b4a5cfc06727160eac56b8b73032a4cda4a8c29d25b62b5c0ca8b7290674394804832105ba027c05980b10a36145c88090f910661afc36686d1220e44241e891ed27164784819910b0b3215cc3c48b6b0ebe2ce2419d00921ca0c8479482dd053a4b6c11581c1038605241e58b3f067a150430e45e9876e41ac5cf829d09d217a46fa80650dee43d487045e9853a13a428d851710663ffc803900300d61b1c4a8869b2452402c9e2827f124a1b7c80783ab120a47849c5900d202215c432585ef032e17a25cfc3b7173e41aa672d4250f0e43fa5cfc2dd053a13a45cf8ce51beb3ffc80287870e121bd2672c6f721c21e1c03486c520612e7e04f80b301560a74274851b0a2e2e7c7f98fff200e400c363869b276e3fbc0a091ed0756101c13f81890ade474a5cfc29d1067418c37bd4250f0e232c37b4709923e155e920928087c71b14269869b25fd0ede7fa855700ea0edc826855700ea0edc825906b0e120edc1f18557106601d496982cd173e41a2666c16d02952e7e8358b9f27fa41940eb906c973f2f942d193fd20d92bde01e9232926b1e7c9ce483380ea4b4c49a80bb00960114419493580ea4b4c8288069053a43da2abcff520c6155c1db870907c640e494088e511421b4c03489351fd62bdc1d58b9e99371a9425d493597ca24d40ce8b9f86420a022abc557281641a257bcaf719ca064c6fa4af7832e0654666494d91964e7a2abc5571fe924262c584ca8aaf1c241f1855726220edc4a6923f121125362ab83e3053a4ffa49acfeb1725242648492f112532e7c6958195193524265cf8d2b032e345a2abc70907c601dca1092dc89af0c8413e43e3876e41ac49a83e31ffe01d496993fb2836012c16880ba87c71c2449a8ff315ee0edc835806b07c6502c80293fb0da61abc4848afd0c161c3480786470ee2169c26b92590aad242638489351fe641ac1db8af707c6502c9fd93171fde04ec802829d05b240040e7894d201e1b5c2a6931512110f8ea0d9009281a01dc1f194210d8e012c976900f201602ec80683bd0eee0a7434c892925a124d61db89351c6e01d4826c2d1209702ec0228133017938de49a807527de41aa41cc839020924d61db90ed209a38dc57b870920d6182c323934109d6412c49a941921bd24d605e813320d650a499785350daa41c449a9072a09701a43868771209e412c357932f0da62bf436a905920aa155c19388eb11964904498828109ae1f243a653419c6e41a2876d04d05b2419483587091c6e413416c83b715ee43b4099903928524bb498b85350a9a4c5483a83a5202e41c40e79340a66f4cdc08350eda0720b64a1492ed262e0e94832901720ea073c9af504da0d64fb471bc07728422bdc1db941695fb1b5c3854af7a0d64fac03b92cf28090ede7fa8e3703ee2bf41db8af7008a1c249ea904d015a0254876906520c60a9c9ff504d83ee2dc4834904d20ca418c153925aa09b07dc8269068a7ab41a4034906b20de1b143c384d311be4ba64748554a1bb11548b54e379fea38dc57e83b70e12509c056809521ba43b636d8297244a153286ec709076e2bf4a1380ad1c6e43b40f89069207241b42d1854d21ba1b5471892df202e15d483a50eda0d24ba487690e3054e500a974d069209a168c6959063220b0a9c832504d80d241349ee904aa1ef414c87ac6c50f0e40c626992fd0de938de87a8709076e2bf403a9427015a2bdc9ea93c103e2093402281cb0a9a4fcc370926d26661d7c1d583c7081a40e40a593df20d238dc8189101220a4ba487b53d5a0ca40e4834906d0b4634ac160906ea1eb3fd457e83b715ee1c248359427015a4f5487a5311a622412a9ead06326224f5488082ab28054f562d1923f1a5543d69f490f4a623019c828905305564f8a978c4850471496e1da931095fb0edc384906b00ee0f8c96792d328422bf40fb92f11fe6400480790091ffe402c035925aa5e34bc48324afd8e120edc57e807728424b4c96792dda5ba0194837906312a241ca96ed0532096501c82a4afd95fa401a912c75f0e190ede83583b7282543be3c78704876f0edc7fa4b7185a201d405c4b3196a606745b843b7a0d60edc59881f327d52cc691290ef0d5e4d440fb92ed074a0edc2a686d5265e1c14056875f202e4194831907506f20c845985225876e5072877c3b715ee0114384906b03fa) (ReplayFast.packedGroup 6 0x511631f9180a88700441395441859609caa1fc49308054c7e026931ea87b1af402b91c4a8770a5c1989332a87301fc1e693328733014c1cc826d08be4aeaa1bc0530d760e7413949098a262422a1ac69d26ed50ce0469305909e4c12a18c6c509fa00d434e929ea85f1c6417c542d8d1619ec3e0542b8d3a1b043bc930726ed50a6018942780ba0232a0fc14107260622a0ec2c72375506e2dd851325a5506602b84caa53f4a7c04654178b6a16c430e50eba1d60972985c84f2615504e0ef8090a81b1af41ce80f304e9502635492dca80f015c8e950f380aa43caa01c6a726ed474e16591d2a5f71b3497d54018602036a9ffc2d50d624ff61c98272a7f70ddc9fd474d8d5a1c123a5c74b0cda1d329fdc6a704b94fc635484b8a7df1b2c9f6c03124ad4fae1b183dea3e347c41ff50eba1d6058244ec86911394fa635793e78a3e1c2a9f1c08d24e609f29efc6d927bb146438553d58db61c2a9e8c07f23a54f16373829686170e3c18553c380ea02ea9d2c78709ea1bc29cac85301b54e2e0f6923aa71321ac445537780760c0412d537180824d961ba825ca5c3149402482d725c14d7e03583b5273d4d6e35d8272a1ef43dc490535386c6120c1ef526386a6498c37a534f8cf209c29a5c6b10a3a4d0636c870aa66f03cc29d517f82f245fa997c1a502954c5603981eb01754c4616b804900ea474a984c6b104e1497615584d724ba48a2983d1e312421bc2982c9270de91fa62b087e8a5ff010c35492dd06ea4b9646c883f04b94b762b984baa5a3155c4455259856e14148f0430b861609b28f6c5a309e61352877c6d521dd47961808b2ca3c31aa412d91b70975474e36d86b1238b4ccc14b8273066209c28d8c6bd04e506460c8883096c32d84567819515f5442e1a18ac4a213114c24c8439062d441e35e8270a20b40242d18900a1ff01cc0f580b4a1fb012413650fba4561a748f250f98c76153a87bd1e304b943d603b851d017143b6321823ca1d721a444850e78096148c05c50e587ce0f841da8d18a1c3116c8b550df80861a7483ac6f11242419e8de84b8a0b3010c25d825d0ade4f0a672c6c719c940361e691c7201a4d8a82ac6c7056209f2829c647105d4146369806f06464f6a827c6e702320a5a826cb7316ea412e2ea8b6ca0731cdc3ca5033866640c637091d8a02305049e892a4a01f0ccc9d2500d8506049c0e1500ba60e2bda804c06d2729401e1608ba09feb103424c4107820e3fd2802c47b0935400e01e8ffea003194445589169fff155447688eb237a49049a74fef80d24cf419293569fc30b0437a4eef86c60e7a5cfc5dd16e5248e1b5928a8f9f0bdc34a43b7867610f417a802d0296057e30b854e827346c437a4107827201a48358107076e057c3e793c109d241b483b85250a421b3c837906709a61a6c920891f0f0e1bb2477c6190a952386984933c8f9f057c09c8069076e13a4832906d0a4a1484837906705820f8a0afc139099a041c03a83b709d2174c0af8923173e12cc29386db052e4ccc18e83ab11c24f043e7907691c30edc0838139099a057c49185d3173e12cc293906500ea1b6c99983ab052e0c742e984cd09d21f3c83b91db283e40e45b981d7015e2fe23e7c0690d9e4c3c2d088dd11be23848de885d11de04143e780030cce12e25cfc15f076e419c291906e92470b44837415f827201a483583b709d21b1426988df248223a448f815f020e4f0483583b709d21b1432484cd0bda1564325907120ee41e42d08e550f1a15322f6c78720d517a6266854c82bf01a436284d32482247c3c386f50582419209cc1391fc241a209cc1390bda41a209cd06920d61e1c08383b709d2145c2f481390ab223a449186f50582419c34d86ed0d8641949e090768273145c373807502be4d8c14b8483075612bc3c3824d20ce04e43af8e3682731a6c18e84e9173e41cc19d80450d820bd4376802d1242247c09c91bd10b221ac466901727e240e40328105000612ec2f18eee82bf13a414e878702be1bd22f4c10700ea1b9c1db906b01660a5c05787870bd21d7c5bb4fe1876e146c8364eef8baa067a5cfc4e920d2145c83990671fc21ddc7778af68bdb0edc28e906e8bd313a4834851720e6419c360869b0dda057e9748922820f3fd48318b9f02be0edc27485e90a4a148c833906d00d24a0447288a10da60c8414083ab11be21740838105000623748de92f920720ef47f741078bda041a7f9c6a1018600f418280db238a12e271bcc010bba39525cfd063076e2e7c2f446f788fe4b922f4c3b709d241ac91f85e88bdb08ac98282808bd31bdc837459f8daa1aac3c5870682bf418c0af83b709d24a0447089050b3e07dc0f581f10bd2148c83684e920ce40e42d18e37202d17a60fb84cd076e13a483585ed2001167e1db84e902be133488293fe82bf0edc274906b20c6057c292851b03ee4f9c7f9415f876e17a47ff8b9f076e13a4835900102be4fa47f9415f82be167a800d10105561bda7ffc1cb1ffe1474a0493529fff40540e593529fe71bdc87e4fefa0ee4d6c83a4eefa0ae155271bc57303a217aa707c8dd237a37d60209400973f14748344951890e110a49ac87922d1235621982268bdb0edc0f581f10bd920ce34c86ec8bdb072c03385d309d241ac8349017283e40e494088e110de24149c485ed0756)))) (q (q (ReplayFast.packedGroup 6 0xc04a1a92631126235c29646f3807a1a6c108820d0de64edc4908e67237a478c25d92f928f215bc7418e6f072e014c0c54f8d8d36084410682c11f1a1bcc9db8921124e46f48f1884f2826398c733803d28f212ec97c8e6f0ade3a0c029839d03153e361608f8d10922484a0995db8dea4c763c38e7a9f1b1b1c36282c10422084c8de91e3119a14b437a8927109e504c7318e771ce2399ca3c824d1cde014c3c2c4af005914b636386c30d821ba43c387850a5a39ec98e8f792bb61fbc7c655db8d661e7c3f78f8b1e8a576638b92768a5b174c54284ad095e14b225bc211041a186c0c284b70305575e108820f0b760702aeac6c30de54a9e10882130d224a9aae8c06305725742ae9c2ad2ba3077c04753438422084c9a155cf8c321b5436c8548ab9b1aacae5c78b0e095726357851f27a91dce3b986eeab8f0b0cac655c580be073404455c38186036aae0c50f0a8a3da2adfc4b911a20232adec92f11ae12e2addd1e3114956e6adc8057009639baadcce7500923c82adbc3cd25ad56d67ad85031eed48f691e8088ab67084410781cb03b2073478f8edd2b630f340df55af8c56554aad6c0551d8956ae9c7808cab530c941a955a78db60a5aad2c50f1ea9568ead1832506423cfaad1c6190c363abc1918ebaab433cd41908eb0ab3f12bc2a555998422084cacc559d81621c0c295559ba4e60232accc271049619fc016559788d61252acad5910a46564eac9829f056a39c2ac9cf1d055239baac8d591056e0aac78e55919e520a7c79e558fa37a326aac6c6c524ad282e108821314162824016558b832a08ba910c45d244124062d08901261d56263738083287909be1ca826eab0f0a0c20782e2ab0b17845b348c79162231aac1c24f049a0cd2ac0c621292955fe8d7804d2a3106e60da81b9005955f6399957b897e14daabcc6290fd6081c31088aaaaef17342e885610c1955d61ce9534aae70bd419d5571895a14daab7c72f0e4a1a52ab6c7b70f7a1a52ab5c4850c7e06ec11e55698d0a19e43e05567890a06a411c55658c7e06ac11d55638c7e06ac11e5561890a06dc11c555faaae14daaaec8fd0ca1556e4408654aab31be426f8526aaaf1ae487984cb2aab03dc1145553846655464408650aa9f25548bd84792a0a08cc3a080ff0aa1553631d8550aa97158431d84d90be64b242e492cb8f86063c96555498c5218ac670554788fe1234417554585060ce2aa1c1132a655506141841eaa7f025c09a553da82e152aa9dc4630ff154e62af85d90af954de0568136aa6b1aec13a55338c76138c2a8433d8eda0ce619e8439067154c60b98222aa5f1ccc29b552da45a15b2a8fc75d2a3d541e3ee9506aa5705cc2c955298506549e9eb8336aa4b205c9635523835e0802a90c6b104e9547e2458812aa3b03c48d7551b8c6e208c32f551988c645aaa8bc0f1044554563728294aa2711f48d3551189c6152aa87c4570ff5127622884130939543603d8292aa174d8c2a655098e865412a83c1b107bd541623c86311009540e2408825093954062069284a9ff11f48d254fd905a1fea980c685260153ee142828d083553e63d1856ca9ef0bf41be54f5879a01fc8ea54f3905a4b1a9bac82726e9477607f91dca9e3190490854ef8d6e09baa76c455093953ae41580bea9d309bca73c6bb0d6e1ff2a72c0f12371538e23187faa9c3118c11244e589ca1532a6fc829258d537614692a88e631f543ed87278e621c9c34a54db88da200aa6cc27729ad3fd623d8ff4a9af046419a54d591f616b2a69c40b0931529623094a481bf03ac06f54d185de04643b6848b0675533e3a1880481bf037c01654cd821a033aa65c3630745532607994c78e7e14f2a62c6b50995530e3e1818f07c1530614483daa5234a44401487d81e604da071c87d22d601340718163005952fe4588884a97b1b8414a54bb80f60ceaa5cc9551009052e2b2814a91eb21fc47a54a590525292a5bc8290cc152d613094b30fde0c4aa59c261074152c6229948ea95f15842e440ef81de46baa56c437074552ae2fc922ea95305e41d154a780f600b2a52c7350ff5528e39b94a181e60c5aa4fc457291d521e2449486a93b11e4401949ba2f208caa4cd22d0f81525e3e48e54a92b054c10d549382fe45aaa48c8bb12b9523e23e849ea91b11f419d548b8f92200aa44c15d043d521e08a93e0a90b105c05f5483822a0ceaa40c6db052923ee47d895ca8ff1aec137547d88f610148ba4383a3660e0a82dc18f0f860f7a7d9c28306693e5e23d840d09393e4e82d8f9700de01b47c94f97a0b63ecc0358f96a0b7017c030806320b551ee03084fb0da6023c92984d4a8f31aa49bb547783ca4a92a33c2b328cd51d63589473809209c2a38c2b326ed51bea05851d036202eaa05c51d281551b69fd837723e151ae02e8088a8d307649b8888d0121519e02193fb236e4be28c1c07923055196369827ca8c7499c9bb54618cc609f2a2fc84f0121517613a80fb030d516ea178442a8b301ec8195457806a499ca1a54558d8e1a743c386f0a8a71ac43835451809e04da64dc5771935403e03d900ea89f1b1c379531f809a4c7c0c591a127c94b76019850725b951360278270a897143c37a544986ea095aa0cc6bd2831156e325855aa88f0ad4353837b0112223412e53ff80a64ffa82cc6a920b1) (q (ReplayFast.packedGroup 6 0x47a421a843f0a1a1d1c8e393c5059e0e7c41e8f251da63d3418081d906ea2e9c0d881fe907b10ec21f91fd25b20f7a3a3c213042247a408c874723ca3cb23a3c31d0a2a084c10884af049a00b402a91e90d5600bc373820d0c3210ec3be8b2d06023c9476291fd25b220547988edd00be04ec3a388011e661e44382474793221d2c577898d1276034c41e435784260844257824d005a01548f484b3005e398c73d8e812b721df418093311cce10d421f829d059e39cc1cf944906ea223c6aa88a70f220d5c2498e868637084410987471cc639ec738894d28563a0419186cd0efa14e48f48e6f00760c041a988a51146478c498831b04b550aeaf385389efb48a429c494d8422084c4a647478422084c3a3894dabba564a3a3c539129a1d1c74980610422084c8f495e71cca3a844b4c08d24e64bea4a6c7471d263a6c4b482110426140c2868e971d3a47a4af3931725b239947508e8b1d1a07349c3474792d21b6429e8211042600c43a384e90a7247a44a68f391e3a143479d931725b23b1c76f805f039a511c7a087330e9925363a389690a72579c018806128563ddc2868f7d2bca47f496c80891f123bac42386d1077a2532af3c969245214f2af2cf7d262e4b6476b81cd1dd550ae22082130c3210ec1078741066e50ac2a755e39e72140c79a538780c24e1c97d47478e8e14e2aedd1b727e11d1e4b486d90a7a110410884350c3210ec10991e90a2a0c44914874700c2017c79c8f3f1e3a3b7c3be8301270635b440a8f430f2235c44008f448e8f084c10891e900621aac0468847109624c445388e92bb63ce479f8f1d0efa0c04a31855906ae35b433286630f221d1c40e8f44abb700c4046884b11d2211c46592fb0e0a1dc42aa8f76a4531e2c996496983221104108843504263a7c73f8f751e7a0aa4aed8f8112d23d648f483111e520b7c1809229160925a6aed8f8100c20aa40188503011a212442391bd119612e4331891312d1576e03082a900620844109877d06464bec44d889f114e213c1a9808d0602140c79491e91eb104b60968b06ab8f08441068053072607d40c14f4f857e3d3aad8ce931e7e3cdc7f78eaeab5700c401b8e96a4631b6c91849018ae62402ad4cefd09e23c02ad2c6190aa155d6aba95a516460d145ac55a586860d245955575963a2cf41a78b34a86b1b2c92b53a7856a0afc78f5231859e1c1a7f3d23101b5399601a80311d2125ee15a947892d3151475c452d80a655d2121c97d0baa25ea0c8d3a70a5a08441098e7523d206447318e6f1cf60c0401d82b7286a13d44478e7710ae1514ae18e64832310d42208213042214b473a91e906224e9c274820f0a220b0c28784fd1ee63a6c7f3906b1eca090c18094350a8a5084445889302623ad42dd884f12d22bcc061805d1dca0644a3553a78a5a084410993a723d239d673a85092b4939d673d85011ce94e9e2968213041e4e9c7318e811cde1de418082b7286a223c45395a906a6399418e942b826e04a29d3c2110426144416185090a1e13f47aa8f731d363f9c7bb906b1eca12b43bc8301286a223c44988a7109e0d4c1918f39049a506c0168ee500aa571476850339efa4e447ab452d9cd60b0c296853d20663a7474d8787274e56ac74880352b624ba4425503384260844aee9032a76f575c77050339cd614b49db90331de2571caed503385861ba430c861b27ea515ca15806100ba017c7b58f371d663b8c80790332bc30f3417255df8422084caeed1e90a71576e1619457285601747be85451d6d57560698830ab8f0b0ca1a94572856224c02e805f109e02440e595d71dd6151475455b1812202340e5805f2b6156ae16193a7095e0844109824b0d6e47a40168e97005e014c74595ab012257140e595b1abae3a32ad5c849109e46f44938c9b2722508c7518ea10d861b1c38b8ea51d261e7c93b53a78422084c74c93a70d8a018c8f48e97006e50c6ad59422a76f00c4ae353a79d223a649acc06328614d1e04680631e014c7640a882ea5f318642a452bb80de254a7f7c0c31fdd48a62a281309f1b01a49ac4785856e50d22f6c5b9274d14b610882130a5a17b47318e7523d239bc15b943523c62484109821123d239bc15b95da8bdb3bf41618211041a084c8f485ed1d221a7401a87851242249c8f1884f04ba02441b881cb03aa076c7468e8b00aa4aea3c2c6f50f0e3a6a2f6c785042608448f482c31dda213c49385ed0de93bb60188211041e024404681cb03be07540308f1f1dba56c478e478580620b0c180943528ae223c003885701b514b6296853c8de7018c26a452d8de60b0c3c28849109e46f449386f50a5a48a23c2c6f305863e3434d8785237a248437a93912452575495a87870d8e3d2c7768e991ed63dbc79b9429079e51647594eed9d363ddca1485451d691e1616180370d3612cc46684bb25f215bc77c8091011a072c3c28061041a3d049a38ec68f0b0234031809103aa072c1088213049a4c741638eed1d9e01643c24eed841a083c776531d841a083c048808d03960754031931d1ddb53d40c383971dd94c7676791bb1d81498e108820d00a60612379cf8d0d36398c739803d0de60a7415b82ab1cde39c493188cd25f2399ca1b8e82a4c74cac74286c3237a248498e86ec8de71bcc35f86c30d8e3a1473883cf26564764163831d1cde) (ReplayFast.packedGroup 6 0x282a200c85f0802255a507c85f0802255c4ddcef506463c3a4abc5451e01217e20084350882577c1888f05032214f421d8335141e217cad189bb19fa00ec1808d690f0a223c449885711ae255c57b95a092af570c759804b2686287c28b8a170e66255a6b4ceb906423cf24abc7170ede28943c387890692154c4ab8f8499fb3c741908eac937718643c58539265a152a42fca0f0876110419a8401086a577c188853d041a186467e8a0913760c040698f231e3a3ab403385390a9e041442f889f24523c74ac894251e5133f60c88bab943e14e2592cb1d014633f250fc211042612b4025802c941f10040c8821104263a642578a0f005a012c29c4a0f8876110419a8e931d120c84099896c880325ec26684350882577c1888f05032214f450f92f9164a14e4ac882110426012c0168a0f17563bc418084010162259a5d5ca17164f0c047784a0f886a10fc27484f509e653147948f7b0b12162c1808f831daa0e9c1bd8a0e964b14f40c886ab2b9e1e2c9388538943f133430c8e931d2214e450f8e9f0a46288c2a44a1f853e13d44f8c70928a925ee256853891db092c024802c8e8f110421d8213041e04a42a283368803084410989ef13e200b2102c4cd25f106464bd8e7b040a3d940318a1f1d3606443a386190a92152c5928afd1e72403c476829d080241aa592c20503221d1c29e84e914452bf61549326943f08441098e6523d256aa4bdc211042625ec50f95dd1cdd23b6165900e800f13ac01e8555200623b4003885501b5287e4bd8e63040a39dc0c88747088210d430c861b04a60c041888a1f053a0accac98e730db60a5c902932b1cd2174474285a7164e04640984a1f886a1104129831112f6398c180853d032208143a386ab042208341098a1f1cce4be43c586d50a722bf425680550e0a00b490d89ef030a062c20a82da943f081430c8549086a110412983111cc60c0429e8191040a1d1c355821104261e2c36a8539095a1c1490d851f098639f40168a25143e1e242ba8e870fde3a0a511c6ab164925ee29e8191040a1d1c355897b09d213dc5118f6b164b1e2c91a4a238c324aaa4bdc53d032208143a386ab0422084c4bd8e9900c6288c14e82a9056a3a4c74891e9131a56ac74b87711ffd288e03182110426288c74891e92b563a5c0468849237a4cec25c4a2380c614f43558035011a2124423884b237a490447493f11d2e2ed4750878b15fa4a04749497b8a7225ec51184ad086a110412983110422084c592802d026e259a592c4350882094c18882b50062081410680550986131c61d8d69164a3b3c0aa815d0122223412b4b25856a00c40318400944725ec0188191040a1d1c29e8441042210d430c861b0426577c18893f500c62eac14e82bf2b264e9c592824d240a4cac4728edd0ba23cc442885a70116288cad9802d2b5a14e25d5c06300621aac9f7808d1e5a211c3c5924117553b1614e86191783167c2a4498d8db61c1a4bdc191040a1d1c180897b108e49044c695df16492ed63be8554964b186430d93f51e3e018c59282cf240a4cac76e890d1e6126364bd884724820c0429e8191040a1d1c35582bf131a4fbcaef8f2d0f162eae29c8afd164b4a0478e4afd895a1b541088213049a00b42618704931b0c0410882132bba3c8a4bdc30105f60644102874712f6018c030805f1e6e3c8c77182cb2b3248140298f491d9e0afc0ec809092f70c040188191040a1d1c046808b05520afc4bd8f371e463d2490293ff1dc60734767497b869a0afc1548301032208143a3853d0422084c2aa88eb2482134c365853923d23c74796831b1e3d22967968f5127fe3b5a3a3ce9f1cfe3dd47b4821104261d1caee8f288e8f018c27b8031056a100699d9462840b06441028f0a86af140caed897a840b14f47be820486370b3c2cf4205840a14e211ac2351eae140c7b942358a0e14347aa42058a7a1aac1098211095e0c6c126802d088210d430c843f23d2145402a831125a6153c1ab8747114a26349d3839f040a4e0c0ff8235164a0c048358f251dda3cb4425877d25d108169d38afd086a10fc1cf92d30c3210ec30d88150b96063c10291c7075606c411a8b2506023c947768ec51e3e2134ad988b7176a0d0c2004b25841a30ec6a78bab02a60bf676981df1d9108d621a843f073e3a447458e9503b20dd45e04205841e03fc102820d02320a0c57d8ae7164a2d145b48b4f089a0d6c3f584790c620bf411a4afda78a264608c8b0e931b186430d82cf2376253657e85ca914b084c10884af049a00b402a851523d21b9c30c843b23fa205445282cf27cd229610780ff0dce081421a820d087e0e7c41e91d902322bec5738b25168a2da45a7844d06b61fac23c863104660bf6441886305fa0bfc74847478a7a0c6c21a8441042608448f4831106ae1454969859b095e09340168055005e1b9c3a38e9b1d223a2c28682b51d3a47f496c8ea51d1a017c09d81cd2b8a511c4238ea310d64b7c0cf82cf07723a523a3c6190a2a153c9698213042212bc126802d00aa47a40178435087e1d1c8358ed1060225347b981db114a48141cf8f4b06ea2c7c5d381190362471a452c2b51dca571442491e328922294998494d856a1b9c96c8ee500be0734ae2944710923de48f192df289222961678f4a8e8f14549698213042212bc126802d00aa))) (q (ReplayFast.packedGroup 6 0x1e402d86c71cfa56ac01880331d323a347478ea11d164aec8df86991d2a4a1c7514e7d8322016c25b808d108e232c82a8323096e1b1c92b8f6a92d3064402d8e9f1e7a3e04018896892ff0644734807b02063b144bf8f691d3e3cf40188afc92ff12dc0818e691cfa3b144bf8f0d0e2e064403c807b003e008421a8e870d8a495c0188e8f0dba3ab2743c4b70206064402d8f650f0e3af24bfc19100f201ec02d831d022225fc7b48f371d0e41524bfc19100b6129c4bf8e9f1e7a00c436993e292ff064402d8085041a3b2474390551d263b7ca2b878700623c7458b897f15d62d9404682e30a5e211c42595c7114e3b1c1a9813b2ba93a1e0c8805b113e213c743808c9d933a6c79c80312b364152762d1e51eea13f47b24e8f9d3e3a347498ea509fa243a73ece7d1d0f00c47474e7d896e064402d81031cd201ec3b88ebd1d0e39f457e8f3c9d7b3da474c8f650062143ca194eb99d123ab673f818c9d13186421d843f0c361ea43f788109d0f1b1427e84b724ad3a1634d84b89d031b4c4894e7f8e2e20243c6876e9ce739cc27e8e7d89ee3dd2739cf690a1e3d92737cead267a3cb2734c8ef0207064404284b7010601f408182df02622c62096cf3d1e7e4e4479a4103810a0644041812d05c601f4040805b002239a40818eb90a1e3ad2081c4e9010a12dc7868e6f0a1e39d42888ee51d363ce4a628f730062030c190858b02063b4442395c49cdf3a7c7748f3d1ad23dd401880c30a1a040c7bd88472b8e571476a4e6980fa0204041805b096e39a474f8ee91d723cf46b493e69cd312dc02d8083010201f45e086191cd2153a5e0ceb51dca3a6c79c8bc10062030c19093c49cd3007c78687170d6e008436f869500fa0204041805b096e1e1c7348eaf1d523a243638031011a211c42788cb124e4bac3788ebf0d321e7c75e4e69810612dc5e088471196509477a4bc1a8523a3a096c19100fa020c04284b7025a35a45e0807d09ba04c45874bc18a1e282e79c83211d6904b621d819100fa11040418335010a04b225bcf0d053a12dc5e08ec9141620040c8808312af0a7425b8bc1141620040c88ec900f6255a505c2c3056a3ca24abcbc10c32154438b84b7053a10fc30d8ec910be0b0c15a8f691d723ca403186b71002064474f8021002200c4061927704e609c41ca82fb0f524ec418e810510b62154ae1485f85863d3a25bd5cf096e0a74400819100224c2435587370e0d2006027885e896f1aac25b829d0c3210ecac986db1cfe39bc1598e73240a255c743859f1d02282c409880127be1522400ce851cd2186430d85cb100239f273fc4b72b260a7415a93a70db6255c79992051dba1aac30c843b0c36167c5058f2d10263cc497c93df0b96200479249578d56255a505c44108764ec4a5d932a900316944008e588017002c0cf494d9416253473f4e71809a04ba5e0c4b71cd5282e5058f3d05463ca2505c2b1057a3c724a6ce71054a39ba483c1b103f924060f280b490bf1adc1878270896f240477a8075096e0a740c88a0b10bd240625b82a71df112de14e86190c3612dc0e581f103ee07aca1c894d049a4cac50f85cb1782241c9698bab1db23c047838ec31dfa3c540368900920f093450f81eb03ee07c4108821309d202a49a1802d266612bc1d58ed91e023b0c0368efd1e0e168c4834bc183ee18640f5861b2656172ca058bc0929b12dc0f581f7053a186430d8ec51da61aac28e894d28153b167628ed2a8f304ac0c85439853a01c403a80771da61864aca44b7853a186425b943900e201d403b80731dbe0aacacc5439896e0a74108820f0322011405d9343141650e476c81c1037e0f44a3c5439853a5644a1c8edd056e3ba2505c30f1415566677495958b3e1542a3cc6190c36147429285c6896f12dc0259431808a14e2731c2110426398a25bd239096d50ae03888ee896f51e4a18818f053a186430d80bb016a064409595952b22147429285c9096e50ac14f8106ab2b084430c8213049a1002a3cd431053a48e405d8a1f049a565291cc619247150c614e86190d6e09c41879239032150ae30d85930c32063c2e48f3b1e6e3cd476385a30ae607445f6541191a24e62875c6a706f643aa9f3c0312852030c9e2c103108d4e3e154832103a60ed4a35927304f54e0e2c487c0a6770844109824d010600b2933d26704b54c1e106821301fa014429b52ab806e2bf2938c2c503a6024291bc2a3011923b6108821311d9040e1228859119609f413d81030ce2066441852358c6208ca8f2c4f72b8146ee34b82b10de13e1673a94311ea93e0e5ba8b7b103a2d6a7becf7725f63ce27bcd17d09293d2604193c49dcf177c0ca8ee69e4713d4a084eed8c3248da769cf0b05563bd2764c2a905863cf2759c6190a9d3a5e1908b069d231e14741d5bb06a5236e9c788da9cef124c753439186460e4497d494589f62512733c1d50b4651ea593c0430d522c9ca3c4bab9cce2eac27785051ecd399e7a98f5909f23d5a5d5cbab1ed1398e33f868100592eae2768f7a964f46dc25c4b258f0a1a749834a1789ea14047a94401ab3e00b20c8c191080209345d54a0f895e1522505c0492b31255e3c8870690bf3bc41598ef88803064429e8441086a10ecaef8311141e100419b92f910be0a74ac886ab2b9e1474385485f90be2c9c747485f964a) (q (ReplayFast.packedGroup 6 0x229403184b7011a212c4748849237a1db492b86630d9e14d425c8f551ebe155473f87891ec122967868717099a18643b781190a9519ce10682130e7e03f21fec02125050c6e2668f0d02061aac0c88021003e0ff438b878b0daa1a5418d865b8e2e10d4744880903190ff603184b7011a213445b88472482232c4248191094e04b478681030d56110430c843b0c36196c19d883d0db601fc92b86630ce61b2c7508ebb1dd6518c0618e6f106a0b2ca20813b052a0dc445283ab03a60ff424987070f223e2a41ec4cd2b62568ca32465b80c6023442388cb032201ec78792fb1de90c6e30c831b0edd17b625c91b704b50d5630c8e7f063704942a54235907a07649718892825b04b497c8103046a1b6c0968f0d0c320d54199854a846b08d409680110322013c028802f096e3cd478e8f3700c613c41e7423580c204b40178f0d020612dc11a92f90daa0d5418e831b07b23dbc36893e287b31b4c9ed431b9e1a12dc0968103046a4be436a80170d56006438b8695002206440268051005e1e7c030808d15fa21247a98ecf2b1e3db211ac01103220144ad4412d8022064402881031e1a110421d86d9025a09dc11a91fd25b21464ae6833706363c142818efc863710fc21d827707ca26ec78a8ed9077a362211ac6d9009e0134028802f002e004400c8f0d0d5608d418d43cf811a21248de93f0846b014411a8061005e12dc0468849108e46f446592fb0972013c25b8f0d0cc61aa413e8f2d063a0d5600b80190d5610d438b878b0d2a3ae43b7431b846a018425b8f0d1d9a3c847ab835527324e1ca2388471eb63d7446587170d2a1e7c7af86d112261514758412d9e1a040c008819101a20134027812d1dea0f3c028802f096e17b418d88cd03b60244424884d237a478c45b83d91e8e502478f43d9896e00440c88051009a013c1ec861b0b2600bc786891b1e4215cc64d8f2f0fde10d430c843b0936196c79984930c96385a48dc4b71e1a0dd441e93fb1eba1fbca1f8f60919b3d5c7928f4d107f1aa4a34483d8d524dc2361c6c31592055457046c382ba055c55f431b8c3600440c88051009a164c25b8f0d0882083421d82cf06364d8c7a4833b209e2c4456d815502ba2b0c2048b088bdb00440c8804d1d850f667aa8ed120d63d2c97f8f72879f1b6400886ab086a186421d843f23fa1464ae683cf102a153c1cf883d01fe471c08c820f041a2da45738afb168a18c423c844d0466220c43c821d042e1884311815316c62d7c2ff8ace825b00440c88051025a578c08180110322013c0268051005e3c3435584b70a0608d4768906b25b20f3c3548ee51e9657144469370879f0b3c9ef412d8022064402680511d9a3cd4096835583b60d547ab412d8022064402780511e420134766810309d200bc25b8235259e166c36c91fd25b23d7c770805f2b8a04eca2388471eba21ac96f819f059e0ee47a34103810a3c34081812d0a6a39d47854355839607349db42fd8496013c016412d9e16040c786812d05fa00dc4bf42fd825a39a408182fd06aa1b0c25783ce86ab040c734812d05fa12bc1aa83cfa67601447aa43559cd204b41ec84b70422084c1aa91e920d63ddc79c869d079d0f6625b805b010601f42f68f3885fb0bf40968e6907b21b0e79c8061096e15142f6ceb52b36246a1ecc2fd096604b425b8354879f01844a94355810a3ddc36087791e7201847c242fd896e39a4081812d1e1a0bf442491bd1cf90bf6257933b009a013c34d82fd011a0d542a293911eed0d5602e8eb4825b39a408184b71d0e25a40088051009a013c096878707b21514749869b05fa4e44a118f2d1dae1b0ca348f891ea20f3c94b831d0bda234c46c88a710a220fc1aa809104ba12440e591de8bdb4e4464d88cd1f0e17b481942fd8022083c4908927237a478c42784bb011a024402f81cb1d463b04adb95d705f93a8e74f95b29d27083c7908ecd0d3a3d6c36086f11242249c8f1884f24560244ae28f47039656dc77043d98f0e0144027804d095e12dc78683d91e423b34758869d00ba0234424884f23c6249c12e86f106f61b0c3608f5d1ebe3a4c7ad43d98f0e12dc919820f11b246f44288921011a0244a11805d00be072c3618ea91d7e0f6496b4e9f82ae0972749c7170f3e1acc93b412d820625a402680111d0e39a425b812d011a0244030805f03963b1c76f95d703b63cea096c10312d2013c0268051002e3a1c73484b7109e249c7498e9f109e249c42491bd095e12dc7868f35025a3b1c3c387170dbe326ca118f410d861acc7a1879f0d293a7e25b884f124e5152749cf211e3a1a6c3c386c70de125a67438e69095e040c25b8f0d0422084c99d85351d263a7c0468849108e46f446592331e423cd4125891b005a01f44b44e9f8422084c02d8061005a092c78e4e9382063a1c73484af267612dc7498f0d0a6a12dc424884f237a249c91994551e693a4e0468e8f80c23bd2743ce69095e040c0428f0d005e00dc01a8033267614d47908ecd0d6e2004187827507260b8a734c1031e1a39a4739c0370a6a3bf2734ce731cd23d9273ece8512fd39ce25b8e7310924d1a739d1bd1ce648cc77e4e738a6a3c32734c4b72b1925fe29a8f5492d314d47584103896e06440818e6900f625fc73989691d263cdc9f78f3e92d312dc0c88e6900f625fc0818e7312d2) (ReplayFast.packedGroup 6 0x25a63ad921c92cb10f42188261062524a619b833b0196529a476c8ed0a9d246e02a92b12989244e39f87fa91db4a6c03e8548919b122c3ae880e907b013c18782748e8f1accaec473d80c24152186c6b7061a09c2367d1bd23c64162339d40b0c761abc8f385ce8ccb1abc28a808309961fa4967464b80e605040f281c48bdf01d4372943c8bdb06540cb8cd285fb084410982fc89af0dec12e4401877a297213fd3bb04f904b61da827e8207040c0968e6a840b105c16d412d825a08141e7c07128f1081678683cf040a3bb436782110c32084c0c885350cba1004257933b005a153c7828efd0876110419a850109fe3dec75b8f3b0f160c8451b85531471100677e8f0709da3c02102c12d0d9e0f3c25b82110c32084c10284d708023aac21d824d2b0628d41908ef489af1b3c1088619042602c4200843b049a560c4f98ef506423aaa102c4410c3210ec30d820f00ee026403a8073012e025419a85c91a0e24a4466412d8d9e12dc78682110426135c0c88535025a093401684af0c960b444b2412d8d9e084c10684d7032203f417d8f0d0a6a19cc10284e9096e083c096929b0e8e0c742f6855b0bdd04b626b81910d9e3c3433982130882084421d8335025a33f44b6896f005904b625b820509d23c3436784d7032214d4109820d01fa0bec09682110cca156c257851d1eb23d5401687871301135e10283cf096e186430d807700ea027c04e807100e6172421d8441066a083c5838ac315e22c4c0ca88cc840b12dc1e784d7032210ec03a844100e20cd439e820500ee186430d80730b92083c6b4883d119a2c3c04d8b60919b3b7c1908ea8907b282c27a850b1ecd1cf603b86190c3601cc2e4820f166e2c1c59d8af501363b9c563420589ae06447868a2300ee081226bc6cf079e3c3430c861b0ce614d426b934300ee01d403880730b92041c3328bab0daa5692332c213041a03f417d84b70ab6199226bcf0d0d9e14d433983cf09ae48e405c80b70c9612bc99d874705ba07ac7858ef51d563b647838efd0d8e01ac92e464b9e1a084c10680fd05f619cc09683cf096e2eac3258f291eb2156e354855a89af1b3c7868213041a03f439e883c88071aa402184d6879f3c3420184af079e1b3c03b851b2676398c9a1819111da233409687051149233625b83cf080601dc28d84af0d9e4cec1098211005a23b40c88f0d0a6a4d0c27385bb23de10fc21d83e5119a1864095854f14463c2a466c1910d9e1ba4452812b1dfa3c1410788cd015a14044ed8a59133a064c76c48cd8876110419a89f913e6140450548a5816e02e40fb82dc907b04b43824403820639ac2018f0d0d9e50ac0c88535114a20f40c884b71e1a18642a4854b02321d7c339864a914b083c30c82130a9651e4094483d942e3d942778f548807100c78546cf802201140c84673841a084c18780fc8ccb3d4c79a93f91d61192e106821301fa0bec108864b005a19cc34d855b0cca41aa339cf550ccb1e1c4c1464b841e0934477929b063a17b434e855b0bdf3d4c1ec8f348bdb186430d93f51e3a0f6603783d88ab7010c2f644d799360dec97244038206100c2928e6a88073c3451192f8879f040c735435580861aa412d42058c3201c42a8412d841a084c39b80fc82073c34081820509d2288c97c81031e1a1864096819100fa156c2a7431b80fa1d1a096c2051e1a14d4257812d26761104108843b04260c6c03e85452bc656d40168337064628f218dc20509d23c3408186d90d56572c759420586360814780431b863604b425b8f0d095e4cec29a85ef08063a3c77e84af2676084c108802d04960f3c01b808d108e232c97d854506a9100e257812d2676100c030805d1d5d100e21d84af025a4cec2208335042608442f7802d04964a9c18d81031e1a14d425b84030f16192c7588f351e423d541908035146a28e404684d90f12211c7b088cb273a135c3688f5e8c97092c7868535095e04b499d84b7006e02344248847237a232c1e793f1097233f4a3045ef8636040c7868535095e04b499d84b700b6020403e855b2b46100c40082d50c9600dc0468849108e46f4465893109723df42f786630fde09f47a28f3f0cca1e243a4464b9dc23cd47ad8f470d9a46fa2f7c0370972198c352827d1e81156e36c86ab0f161374382440386aa100c7aa8f7d006e566a1aacf2d06aa3d6a201c77d079e4bec974889a879f3c7479a8355806a0f3a18dc205025a12dc0c8831b00b600847b2933b010201f45e0431b8a720644010812d1e1a040c042844108760d5418d933b00fa0cd40988b372452568a18dc19100b6081408184b71e1a3a645118031011a212c474831a86ab14e40c8805b040a040c25b8f0d0a2a147c74c8f6700620234423884b119623a418d86d511de01ec03c8f371dc6100c7b8835526363dba201c7890ab50c6e5da8f6a840b04b408184b71e1a084410684cd00c60814018803306360644ad58e651d163a6c98b93ff1d3a3a540ef8091108e212c426924111d222dc9878ea50dae17bc0c58371176a3a841aa8e77080517be081831b040a00c40198e8b2b564c5c74e8063096e39949ff8e9503be02444239241261e3a9436b884d120a232c7868e9b032213342b785eb0bde168c3258e8d1d4e01e403f835510790c6e7868e73040b0814096831b1e1a040c3c586d50ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x3ecaa31c39f0d760e8aa30c081038950ce2a7875128653bb61b18eeca8bb221c2164f5b87421adc7ad54578e661ff2a2ac95516c5512603c81bea88f14f429b8051255d50a6a148e26a883208482d543d9e9215328c4c643231150e637287e29087210c4ae4837906e023a79ccf39088550ce2a787570d2a55bca15c6b90a6d443e98d910f1f3950a692c8e5ca84b19148cb5423a3361252a0dc55f146b18bc51a53d18ec24f429f8c62327e15036a8c83970ff950260d38feaa7eb188c22493f182aa086a9f7c2a520f54f9e3b5933306694e960d694dc871710f41c58312a37711648dd438588b20e149d253e382aa54e29edc6e10edd4f4e320881310221d843ea53d18ece55b2805c7c3031e402a9e2c82b20b5443e16182a9221d4eee7ba8feaa76f136c2a647278e4e1c6c34a500388f218c480195048f471db49c686e50f454e9e1b183daa74b0c24221539d847a01e48c05397808a02d29c7cf7504714e1e37d8694a447488c94d8316a6e313649ac536b808a02da9acc63b0a910a5e03d8296a68f004c094533d877a41ea99dc62f08f22cec0ce9002a6574cac15c82ad20c54cae7cd82a11f314c6e98d82af055a3e9a98dd085058a3e6a987c8f52a7125b60d4930f12d947be321823d23de4602987c3df0dca0a5c03d8238a60f01cc0e248078f86201a97cd1f908854bc6a5e9515101d4bae19d83350dc24ba603a9332a06301d481852e58c5a3aba971ce3d0bca392294bc63b090e1f7494b52d38c62485a95dd4bd238e5434aa652b3a7e61722956d515238e0a4c03f85cca507053494152a78fba205294bc75b10294a1e7ba9180a0ab1d0482a528381a2085a92ec82f2131472641791c8a4b3206c72d5239902e244a914c63b1a0d483e0bc83a4a4171f0c3a08806a3fb098418a51ef83423dd28f6c737062913963b5802d1ede13928f3c2f70e3547963b0871aa3c3136429451df88ba52d28eed1972ad916fe320876d0b7d3cde3df8f36a393116448951bf88b20bbc39a91bb86260e543fe51b78f8647227b9c75b1ee5468e41081c6a32b19042a7519182ea0e7a8c6c81722f3117482d51078eb61904409842f20b71ccc3fd50598f7e1ff282ac0ff0a9d413e038807903f53c96792895ea06713642a6500b96c6400e8bc82309f672d8c82d82309f17190c3af8f8a845b220c1164f8b824e153a7c4c2511ead3e1e3ae921c9f0b54148ee92349f030bcc2214f7d834e4f4a7bdc07101713dde0d0814a9eeb048c9564f738c82204a7b8c35911713dbe09293969edb08441b291909ed717ec10041218ba6080208dc121023505ee0bd95549ed334ec1f78e049ecf01fc14b4f6582d205ec01645bf8b7e1522771c7031dc53d8670283f117fd3d7e25f853a97eb10f421984410f9d2e665fa819d1731046e08d802c9bff05940164ccf847a46640e24bcf979e37fc0ca8cce9ebb0d9c3d44f5b87420e8c7acc05304e13d5e1b2802c9eab20041d347d58fb61f527a9c16900591e8e19b8f4b067516fe903861d0dc61e8c2df87e69ea34c1c29e47cfa3421f3c2214f4f809e4c227a6c07b26553d2e03d93328e631d6c32084870e6220527a3c36708853d1633e86790fcd3d0e22191a105e61a5279ac4591e693d067bc92169e7f461412e4f3d80ea0a4a79dc817038d3ce606682f89e6f12fc30085989e6b0c4c799c38508853cc6068853c9e5f1914246881482ff05fc1144f2d8ed21a523eac7d50d293ca62b185909e4b211424a4f218c0254aa78fc45f01f60c5a78ec7630e353bb624284429dd70bcc38d4ee988b6524a773c19d0c5e08c2772c7510eae1a52771c0b31dc309841724edf85de0c4a76ec7530eb21a5276bc04d28b93b5601f94469da313ac8014ecf8fd6482a2f7c2c90bdd3b3615493869d9301849c74ec78d8e46ea762c20d0c393b0603095d29d7f13ecae84ebd856e515a75dc04324b13ae636293a49d6f0b2c9e84eb58a02402a672c50119c90f8e27783e29d6701848df4eb180264632757c477299d2676313899c8ccb399433244d78d4e135a1abc03506ad3ab624395069d530444a9f4ea78c5e562a752c0332b893a8e318949c9d431134a4a4e9d88b252ca74dc03f28913a66026940c9d2b01b48f64e93857a4d62747c03b27e1082e02191e0827f082c09f483b849220ea1b0c24906c122a625488a88a6712a42994b638c622d8a59dc47316753a3602193f09cff1b7473f4e8b8102575a137c6bb04dd3a1e22b95029937010464d4e7d83ce53d273bc07328ed242602a89088617013c1854e758102506a739c2ab28492436036890c9cdf1dd436583250e261d22734c20d2345089622a82248483190c120483d8d6e20f2732c4af2675398e02b91069b13115ca7e4d6985ae51d2683c08325a533f602b92b29783083423187fd0e721ca430e85670d292ed623f9562975745ac11380cb23a12d8e23c880296c311740bc87bf07452d1614192a8967718b4a454b378c6245ec4aa82310772200a120c489024e0902589c6e30b7e139a57dc81d0c521942573d36b0a71038e22f80e295c303c4a984a598c4e18843284a3783764bc251ad20f0461288e22d8224942f18bc0ca82309417177432a49f99056470a4f9c64313b7045c8c049bb8ca24824401499d8baa46524bfc4831f6525be322848d102125b60d4848507b5) (q (ReplayFast.packedGroup 6 0x3ec68808fb1054a0af47db4fb19f620ac48715101a2023f641519116acb7596c5fc85d517e15a0621e8433074d59feb308e22acfb139c342856cacf705940ba8f6eacf3178c2f38e32acef01e403d93a6acab46f49944b0dacaa2c327abd1a11eae110ab3ac3250642421ab39cb2309b233feac28b6c9647191c8264b0d966a2c8c5868cfeace301e403881feacdf2e6c2f18cecacdb33cc2ea8cecacd703c41134af595e60d0c57a48818ca6220411956699c361784708566787de334ab32cbe10bc6386ab31cf7904652c361a08b0cacc3175470d565fa1063e9484f906d216a0aa4281855a992b554c5804c93acbe32541a18c92acbf0d1c1a58ca2aaa718ac235955296170fec1f88b0aacbb2fe42ed8be8acb717742f18e44acab595458e834b160d596631385a8acaf1774711565586860d1c5824b2386822c8ab29d5d126463b9ab28c1172ac9593e00e80110315593608b9566ac1b58342a7564b815a04d2251c64109461fd43fd9215085e1d9c4095649890a27cab23c11725e5578e103815d2bc65742b22c475142d590e90a87f8ac830a3c3b58338ac7f115c7cb54bf82ba52fcae8437d86b611340a992d32b8e0df2950d2450daa4a824edc64308fe276aa2dc35b250d2f3e0d6828d07c10f561ea8bce846b00dc11a5449811e223412d43fdac3e0ff434a534780e24d1c05b4cf199fa09d435b8536973358eca2443d599e22e62011c02306d2516a07ac0f502de08a20a3c3d5028d4d6e9ad82730d6e1fdab1ec049016958ee011801d025149268cb924887fb0ff40138128a38712048e14147828e0dbab1cc41504ca029c16d436f8f4a0dba1e1c35b08e20f0aa44c44d2911349612a8d24a913188ca44562982de58a2af2c1a32bc958de0ce9292ac6b0fd4713563380fe475ab18c47f21d931f60a98c7ca5eb18fc97a55d38906574ab17d4ef258233f429f562da0f251fea3f94ef0fed58061ad9600ac5711141c0562981ee088aa9ac2872a6950267ba940900591b8e3719248ac4f105ca75528785d2112c4314f1f8e6e3c7a805c3ed07012d16a8c957f03110f76241828308f218c45a2900b07b9231e321820d234239a48cc928687830d6c23395cf118e0f02b0bc2632c2d58962308442ac47052430e56218d721f029c3c6ff270d580622696012ba1587e012801f0251587624386412c321d8440a561b8e561cec3ea491388a6209448956198c821a543ea87671029585e07c83108f4f1e9c2b4836eac2b118439f95c1233957de71395f71c09566623c9598ac270dac1ee56118506120c8d64f2588da3c923d4c56b0f5156deadb8e049f0b45ec4aa8f84ac1f10fc945560dab5252eab05c7351056543aa69c47b29a548e62309238ac131364297560788c2244a63ec15718f958161fb94231d41580e125824d05b958060ae91b2abff098c07c8314abfb061c0aa901aa34f11fc8d355fb832e4a4aafcc7330fe957de1f48de2abeb1f749c655f389f61b4c923553585ba54d417152a7890e4a9a24dc47b0816126a1bfc7ab06fd57c6399944692d320844b455ef902e1fd2af6c42f230157ae141833eaa4f11e4318847d0506102caf59527110e205c4ae849b086210cc1ee920b066d549e2418283081657ac443895d16c654143e187412a4d57ae20584790c6248d411880ff031e57a64bf843d1689579e3af954483c7078c43d55e586d22d12066c32d0199578e43b887b117222bca7b5535809254d2949c4730f924a4c59d55d58d6e5752aefc28d066957761b48442abb7013caebc6b104e557560248272aba745ec4aa8fb3087a3e121bfc25306fd4bde0d8863b25ed5746226862302ba086aae7c46709293e1623c8f849dcf11c477355cb90f2086a8d8c057236152fe43d88af06f90f0e0ce862f078652fc11855c7915e221217cc01b05f15716068853aa36746cc1c055c1862e0c4caddc04f26b54fbe9f79094ab73013c026839e9f0f20847c355b78f92394aadac45d28815156a2a88c2ab6714a429884db0e0d45d623e89f88f6711f48ba47af8f66199c3d74f2d8ec63cb2ad8c70305c956b622e8f5b0ff956ae90f94f4ab53158c30e512f8fca44baad2c027003203f28c8c2652321568e31884790461416622e9058966f11e459b523588f248d2ad0c6f909b614aaacfd4f500920e7aacdc4e91d194b8e9718bfe9ec33d84713523ba5ae48eaaccc49522fa4b4aacac75f0a9d564632281272b1f1db42a7558d85ea0394067558b89b24ace31d92b299e3065c0c98cf0aa171d0407f83388fcf542c19c46838d161a0c3f355318be61584a95c4bf0b253c967928804aa0f0bd40675503849e093419b54dd851a537403c8338a9fb52fc1df549baa0a11e4318949aa9eb0e7ca318270a99f0a1c19c54bb8eca1dac34a45918ac217cc25f8590845b218c11654b392aa52cca5ac7412a0952ce3f58471041245ec4aa9235077603fc45c82e70675529e0db81b300594f9e093824127ce01fc19a43bb88e618c45b183bb04614f9e9f3833a9f333e9c7cd82a51f3150be399853c819b0334a17549d8e82153a0bdc45b02f552563818798a92715a430e52878c86465c943548b8d6e0e82a3cc88503c721d40f15477aad6181a7a9cee908b608348c78e691d623d4c8705475a8c651341cf546981fe51963a090f89f6718c423c917b12aa) (ReplayFast.packedGroup 6 0x50ae7e385011fb147765d885dd1af93b4e0df9576952b113c10e40cd952a1e3482c80cd0f1e37fc2a2852f2855273643c96b0891f210c8b440cd952a1d443ab878f0f1a033420a969928750a5e1d1842f07bd033654a8dff0a8e0e2c0868113022e1d443ab878d052e104c0fa8409026e11740668af3237610f4220830723ba0e9a066c78d20b211743af8821091e403c3a887570f1e205c06696a50a6e515ca1584ad0bf655b47ab8ed313990a5e1c594c9152a37fc807878f221e0e2c08b87510eae1e34410881708ba416429b9457285612b4b5287b70bf655b43f08297139950ee29b84ad2d453a6607684ca9bff04d41c54a9588ba0e2c9528137026a032c089943b06c61024b478203040256e40d887330a6e515c3ca84ad0d5e132c74c8dff09d214541268a952ccd50ee1c581350226046408b80ff104220ac8c78137254a205c399853701e603b43ca90590d5e132c381851526e25434731968b07ce50ec97c555fa8460872a1dd67f2d5259b423c923522f6230c24a84492d120d1c617532f82ca4cba952d69f24871ccc29b853d0f2a490c35796b2a4871e548c5c51f0a6d3eee314862b0c4e33d274bc5130c090e2e74b838b0c8e462c7dd8ee925de4ef4303518ba31e3eee7dd878d0ea21d5c22e90590a6e50ac25684c30a7a5a8c0128af301f94486314862b160540e62358a169ff301fc9524fbf88d6490a7ddcfbb2d3926ee315847913753eee74b838b0c8e5b4496c85191f7e3eec0fc817921f218127dfce9707165b4428c86d90f225b647ddce9707165b4428c87910c8e41643064e979f7644841c58ff90f1e1d7c3ab8ee11f7e462c1008e9719fe59cc2974e979e0e3a5c03f943a9f7f3eec8908ff90f1e3b84b5a8fbf16313fe6890838b207211643c896d52da13eee1c5955f1ff25b4c7dd555f871615347fcd6db1ff23eee3c68fbb22413fe6b6d91210f1a1d443ab96d72abe14c274bcff921065aac74b56dbadae40e489056d9882a4b7cb6056d7a24211643c896d595e61e3c36c8791095e3bacb5156d38a5e5b463c7854cad9f18ec2e456cd8c2e1542b65c08109cd5b2600d801101f95b1e2f38e40ad7b43e427356bb9622178c5615121a2425a7e3999058a24344843c7969f0a5e1e34a15569fa24215043a887570f1a50ac22e84d91ea2515c30e96bb0f6e5af2890c38b0a9a1ccc89087950a6e14f4028969ea2431e5428a85369f773ec4a154fb99f7213bc7dd511da23a13c489047278d2a0bcc39356abad563f641558fb6ad8b19e427356c3889e086ab60c45d0ff95afe3148afb08da52e6a5c8914ad771174b5d542b88ba1d443ab94570a6e50acb5284caad7b00a42b656bba3ba1ff2b0fc145030954b614f82b51f690e2e1c5952d0f1a116457985470ea21d5c3af961f0f7a1edc8ee820f07f9587e22c945695e7092c579555f88b212b4a2b839515e655b2a96c38b0f1a4164b5d838b0a8e1d443ab85450ebe1e3c3c696bf2c76587ca23845d1d8a54b4aaf85672d795afe22e80cd0a8e3bb4a2c82e3221e511c22e8ec52a3255fc46384b1028a08dc50093baad7b14ac25684c10d295a8676284b12d415aee1c5878d08ba5034af856b988da3b3a1c5c38b1f620e2c77495f0ad6f18ec507417f88b605fab5acb9f2c125a56b4a8b66999b1594666528b86ce4a2a776c20f1dd93ec639a90589d8f3ec476356af9eca45aa1c5d6af08b20e2c39a94570a6e14f43de96b380a2132ab58c44904392bce127831295e32bcc5784ec7a16a3e94860850f1d8d5abe1c5955ead5b1c74081532f8ad24cba9d3c1b1274d3efe7df82bf05823f627dfcfbf058644aaaafc45d2be2515c399955ead570aa41619116ad4f5614b4a8b5ead3f1e4429b86af09954be685a8fa5215613dcb3343c588e60f12948c7c91c450f1694883c49e9711242238c429b5b178c6d64f439e862f642ee8e149e87178c2ea8bda925724ac38f4ec7a1823e94861908320da1a5c763803521ed2a7e5978b4106862d721c5c38b0e065a721c5ca9f2d3e1cd43ca84590e6a1ff43db87bd0df20e2c29b8459095a152430c8f4308720c4c1258726871711641c54a9fad4e2a7c957942e852f0d8ca7a81e907be0f842418296953f5a7c3238a9f0a5e463c9b88606953f5a9cb4f84e90c8e1e4437c9309231e15249b886430c0e596c54f947d1e96599a54fd0e108b608343fe9667071a2c3419792f8952b2a542ea8a9ead5339642ea8e50ad4f5a7cb5384c30a555a9eb4f87910df25a9c8f396a4ad4f4ebc00956a5802e0064b51c45d2d4355b43fe49fd96fe178c6134997932e178c4fd49f58c5226ea4e6ca0513fa273499d89f4ad3f5a743c893310a6d5a763998794aa5b0834762952d0ff95a6e0c79100ad33092c12682e0ad2f10dc1d3568584965a12b4ac5e715ad5a4e4e6955313ed5a46076802c999b0d94666568f8812462ab46c6b728e54cbe1b2932e95e72bcc1a58af8a5171ee4945565dacba17742f38e388027004c0088128973f2e7c56b4f4388b23d0ab45c203040205940e456899a1636641a58d48ad0f430484182af212537fe0268dfead0b093416d5683a28e454427e8fd2accf4314841906d21560a7c828565f99be599c6505551acbe430c181906ca20318acaa882309e671f5440a438f871e3cca4a8c36312a1438e0ba81651ee9))) (q (ReplayFast.packedGroup 6 0x448c16b93a3053a13a434386912dc2222c46592fb2632024c8aa83ab22ae44c43ad87e2a247446c2759122adc30c0c1aa5147a28e5b848605147adde12b48a346978d821a5ab77c4af21555bb625790ab09d21a1c33f870b2dd94e8e25784ad274641aab76c4ad226d451e277909e9fdb0c047f65137a28e44dc2779150a28f13d4275913ea28745542759142a26724fc3d64a7d903e29f27e3c63d0c393f0e7e18fc684bf010c12f4a7d903229f27e3c4af095a44cc7e38fcd09d63f4a899c4af095a451c27b85032265451e25784ad226e13c48a3525ba4b6425ab75c4892301283e31a8a0eadd318d430e56e789de42dab72c4af095a5b9484d84f521415b96275850121595b8e0aa9022adc313a4898c6870cfe1c127e1d131095e12b4b708fc309e63f12b70c4ff09da3f2a898c50722614e9e20493a6adbf091c1248862adbb02bc294559d895e12b4ace56d9895e190cb6c56db90f623cc2bd56d9822e152ab6bc451093d267e4cf8650951b11b424a49df81621c1a4cfc6270c56189425789df0a96045c4be4243933e2a342f182431341267e2ea85dd133e090e0578242a4bf1d6c2a45131895e12b428684fb22610ff69d783fc916b1a8c45a43c98792497a9bec07526f95a8602e850f0119428e02f90a2a4cf018c01a9266a9531a7437850a3806a074c15c808ea07f018493e88d10b45409e3df94a88b471a84b5045a18b4240fc2d290b08b43168c2d09046a03b428c80e8571204d428e2ba857321455ace35196b2adab03cc73156d38dd633e2b65c45709315af61599124ad6b1a7415b8eb89d671b4c27b8eb2ad670c0c159825aab13015c7329588ab7b018415495bcad574ff42ca56a583ee02ea324c69f237a2484324490180e6240239ec3230e7949861e69260ad4701a49cd56a1807a12e28a7c921123e46f4920914ead3f075c882569d80c600cc0ec808ea7fb014c9fe569991420a02982d30501215a4e9b4808ead1f1b943f0541f80a6507ab39c8e327354ca634d8509265156f63ba83908dc712bc37147738062023234bc6970ee556ee6c18db7068638aa34fc69f0ae212d2a24c4572ce54d86181825a84ff019c155832104fd3fa61818fe8a6bf01d402482c9017149fe40e94daa2b31a6c27792b4a29f13ac35084d3000212e28a5cb2b162e0d2c5ac427f8d8e09fa8a2cf99057a0ac48314e71808e39c289ac81d15f6484cae74fdb82aa078c9f84f338e863b3a5fec4831e65240e0c9921707da51e212fc6a904bd22d618182b528911ec61ca95ba8cdf44142d1866f0bd61ec449e8902916701cc023936087ff0ed41ff88b3116a232c33548b5916a22cc49e88cb17f93f5e33787b09fa33f447eb914f09ee45627ebc4fb0a1a452a7e8cfdb1fae13cc7e8507ba0f6452c89a84ff229d41ee83d914509d6456283dc4cd09e641ea497c0f10a7512f625e892ea4fb00c4154808ca46f00d491b513d8da649fa48cc03d2b7a246283dd13d09da452a5fec7b10cde4d7a5f3d06520f60a8c7ce48d797de2ff42f08be6897b235c25e425f84be12f23d7d27d0f5d5a2e47e864ead13064c2389100ace720b43fc5667a64608c2afdcea12646285aaf2c35b2bf552a61b18409295156063108aecaabf191410784a3243a25bc39c87290ece4922aa8d2130ca9553e10787e8a78b115c9e2553d8916203aa83c25520d5540e37d8794a8871ca438d540d8e721eec3fe53c9904a486245fc7eb05d222fc75752f9889a086a962c07b2b4d4a96b5e854c8a8f11dc4fa4295852a0a4c33c9442819b033422d8547254a1e44a0652a5819a116c2a3969d0f1a503279bc1791e6d496640e92589e4701a47914ebf806a3afa672c2ab19c93ac61068eb0a487103caf24f7782ce3dda78ec2f71e39135e01f84d6a3cf1ab491847a9889a560208fc11f2a0d0db61b687a8a22b1d948f343178882040c38e8435062d439601a906a876f560c1db489780de225a494d5031251404631d953c9fff18c4aa74ec789d63ffa74cc18f21c937fe03c901097af1b049e4487d894a4b1232dc6850cb50e2e977852b0c1903361c5887d019927f64fe8e0b0bc62f5a4fec5e70bc22f62066c38b13f603324dbc4492abd03364db838b019a20ac09a811901fe151c1f388171d32101c39990592cca59bc315846b046645ec46184950892111c4fe8347186526de1c580cd105604d408981190a8e205c74c84070e6641646ff89b70f1e569c92192f9266255424dbcdff20b2101c07f86470ee20dc43ca87570ea21514807923f1d8e183429584ad2d4626dc31096929bff11746ff4e99905603341c581370a8e107488a87910e061bfc82c8e98a22b20ac1c580cd026a151c20e845d0e661e54a2c82df1bff0e54a2b438f856e0a7c88a4307860e0e3a4fdc1170269151e2a3887d0715265e25684af0a51151e066838b1042205c95287410f1a1e3c3ab875108ba41646ff820d026a151cb50824d2d0a46848878465140a27ec4cb94758c3e52e26ffd2a50f1a416422e87510eae03341c58dff0226043409b853701da12b4b518f8900525a140c29474a97318a4a5c8650aa1b16ecb654e999d3214da952c38b254a04dc399879520b214dc07686af0a2a132a952d2a5019a0e2c39981370a9a044c08c87952d824164356853701da1524265863b0e06596cad3827125f1) (q (ReplayFast.packedGroup 6 0x2aac01384af0056008425687ff1e5e121c40a863d2dc207049f5897b132642348478f9d207a424c48689470c0e2374333856f2ca9264e1fe89ad14ee0fdc528497b805600840e0897b208d149e1fe8977155625f40f78027005600844c990db1f5a425c293882f1e5e06fc823899703a626844cc89948a4f13a434380212b3a4ccc2934a0f87fa2aac4be80270d0e19fc25784ad105e1c1c86b90a721663ebc14e9072932f12bc258937a92fb25f4b7b4993804e12bc2a493710c8229fa11ac2b9046907be1fe802703de107c4c98997141e03345554997804e4dc41fe81ef083e12b42578529004e283c9108606932707bc343867f132507beb6c89972b3a0a7433f84af0056008425681ef0b6e2aac2fb852b03823e4a2dbc4e907fa009c25784ad2dee435c85390b320e63eba0f7c9972b3a0ff4013802b004241f40f781bf03820f2c2fb85b726393e4e9188f931f5541f683e82cf2dd941f62578f932dda3eae14e84e9004e12bc25682d51f5641f47cd907f210e41ce01b94349f57009c2579073215e3e848288faaa15f009c2578035246e211c465932725f642ba839c027095e41cc828906887fb262c93f83fca42311e48d6ca170bba556a799c8191e65272e23d89caa26310148fa51238c523aba799c4771e65405623e91ac9d4f03fc01384af0a992ade01384af275d2a960a6821a953b209490849eb889e4fc24e5c40527d526d631d85d0936711e450b497b935a279c0ca8aa2917f405415993ee8d1b11dc45f43fda78a2a744bd83fd015e12b425785290d0e19fc2958707290a17ec27480210d22115c41295131fea1f8453f91d90a4f12bc2568fad21624294955908887fb25ec54e80270d1a1a1c33f84af0d2212b49e295a508aa45ac29381f30a561c1ca8983fc92f728b44bd93c5156525ee552897b153a56940688027095e12b44d98a930a5126ce4bb8aab004e12bc2e9854926e24ebc2a686410c4a03fc4d98621139126ce4d98a95139626d440c89ea936721dc43c917b122e26cc40c899e87fb0ff42a64aa5aac6262a54eca85278a44c4b454a9382561532544c2b31f792466350891893d71944ad7891508f245ec4d9c9b313d63a9c5524a7f94c22af43e48aa294fb54b4835497da4be25f250dc115146d277e20691a893bb2074b5c49d18ba6450cb7049c1882602fa4beca77103a2af22adc3030ab525ce34d8043056e41d2121c1152dd5009e8a08026824f034409940278486049c4be89dd004e2aac2e984ad138214e406880f312e6274440b91c32ded25ceab8871d0c4a25ca4e8c621095e194448a891722f621e410e8421089e274411980ff0c82152a4eec1270c8248244e449c1a84a049a4d3d53b0b1a54624c9c7072dd925e64bc810292fb546c09349798f023c2a093c127156525de31a96f92ae125ce0819196824f1a1c346876f04861d04093496b903225aa093c98b024e174c25784ad0232152c29c863501e22aac55e89e71392206423c8621297125ae23c94b892c75a644724961889e0c1410e4527895e12b4b7a4127895e190c093854a848748bc555868d0d0e5bec3b785270486205c23196fd156e523c53e42438e825bec34686870ede149c88991cb245e2aac25784ad22de14a429c80f12412118c31d912312c6264c4ae8887095a12c423c8961153a285c4d38f210486187c549496192ba221c23c897d12d64cec50b834f12e625847fa89768a4f1a3434396fb0ede472c9178aab01261d042568527151229fc4ee89c1103211e4a8286211d9e25644bc88790a7249fc0688a951435149e343867f095e12b4294852713be12b4ad2873f0a6d569625695a50a715bf640c8ab28487090ca5c4027a84a009ab7dc4ad0c8214dcb7cd6ad232d5bd6b7a8528adef29dc40f8ab2adeb1a1c33f84af095a149c0598706addb12bc256852aadcf045497956e58c425bb28bed03922fa565ab45d6e5095e12b484e96e721514d562248fdaa49f4d5491f4999833a26624e1d68b2ba1260e310861f1385009e32084af0042009c927854892f3260c2a98978ade70954083552f891654bab78d213092950961079424addf21e49f856bd856e5af2481c15712055bb632788fd0f5157ee23a95faa4bf12bc320925eadc326b42ee8aa2adbb0b5c385511d88c6416a7e0d5d111ea15f27dccfb9223a3f02ab1c4ad01e214e20bfc0f102fd54be3ae833a9dbf1cd476f5445905648829d1c411017d08a60788228a00b1014802537b8c7a17428abc45122ad4d862469562a66f02bc295511988ba0e8a7dccfb909fa142488c532b89e23e9a93fc4ad0e7e4cda928c0af04054826106919692cb259474e519ba336086a8abc363080a0e8a1edc363080a11ec1ed515588ee52e25f3d32b17cd454e240849ca28f18a493f464da41219328a1c4af095a5b728a0c4ad2a5d44de16b8272a247258ca828992a227024c5424fc388fe511249dc47d24a1218649d88610209124e35193608127024c24984af09da13fc8544493895e12b4049909d09e6426a049cfc3095e12b4b76829d2dde44dc16882d92246024c8889147228241ec2499112a2831dc489b878f0f22450c9bd9140a22729dcb768fc3095a5bbc89b82d9017d024e25696ef226e13a4343867f0e0a5bbc27580930e66454a049d6ef1f865bb4256913705a213ac889806f05b2) (ReplayFast.packedGroup 6 0xc0483843c387d20f0a38dc7250ff610cc38d52018faa4802a19c7d925a950961f49600a8271d7440a517f8f7e45faa08c28323e9502619d8e1f06694fbe2388e08a7cb18ec26c854a9ef33de411853d385ee510a9e8c1950bba44029ddc1171fd54ed6244811504714eae3a0854ca73f1224955538fa56615340c78741200545de23e9176a70f1774328537ba3322042993c64323024e745d5531f8c4e45f298ec7d90fa61a5298dc5dd14b14c2ea06820f0c8618742b1854f0a964c2c1d785850ff905f6231817d2aa94c2e2a7854b075e14da463c47f118d4c1640e8666a4cf54e49338a16a4ef207493b51cf89b25b3a2bed3ab0af90ff617791cf066a467c1fe831090c321843a4519b8892466c01052dda2f6459a96ac63d10194aae31c93e1003208f293fc46b102751e411846378c6e20448cc8812a4ef11b44fa4fc18c4605747e0526791e6221292fc7670ec21a5291bc5030ee50276054809d005948c615492fa8ddb1b1434d84ef0dd9485601e84baa42700dc28180612b7d4826065804d003147be2839412a3ab46042178226a3a318e4231916b044e55fc9f0823d019600628ccc6dd0ff61c5c0c649e7839a279a8cbce7324e651aa1d7c7170dbe1a521b0c05d0062022209ec13d075e0d84436819ea30714ec67e906aa2fb187c3285143898603dc29c51418e3a14f289bc1a3035a251a89ac81f2201444e32087610a9d43de27b8090803300648c14bfd80322ff2871c0192abd42be00c96ae8e4f00643934f8980323e22849c01921c5423600c967a9eaf00647ab50878032590a7b2c0191ec941f600c960c8947006425150738032586a7ebc019294d3eae00c94089efb00647be4f9d803258627cdc0192c393e4e00c93ba9eeb0064a5d4f2d80323cb27b7c01927a13d4e00c94329e8700647a94ee580323b9276ec019271d3b1e00c91ee9d4f00649e94e9180323dba738c0191ee9139600c84e48237006408d47cf80321f3a5fac01917e91f5600c87d48e6300643984bab80322eaa494c0191251387e00c95d88e8f00643a340e38032038a5e0c0191781385e00c8edc8cb7006432d41b9803206e20bbc01902ed37fe00c956e97bb0064ab64abd8032474255bc019263d037e00c80de876f00641db4ab3803237fa178c01905e12aae00c92769547006490a418d8032063234ac0190d2900b600c802c9533140c7464a8d80be074c0444a858d8e018434e82b9006a2a149cf8a8d011e0fb487b944e951b1a749854a858d8e1a7415c93b494ff01dc28b84e70fd2173a53bc6991fae4e82530c58b0c11294602991d2846f01fc11b83d723a929063c39304945b012489b4a0fa8224b724f3c03500be023a4e8c14103ca011c36749c987d2573a4dac1df2be526b600c9685270d26861f89598933f01d4168937e8ee73a3c46887729333018491b4997859a5a924cac4f724cd1f8636b87e0932705148cc842f22d5262e1fb917c9307055410c491b8a7a246c29c497d8032120c177836306623db410983172b7200b4b3b95de92f71384aa64977856e0c04748494780320384b48490d803203a49f24777803239c401680dd030512c65d18d1307ee349a257c5352c421ff2015cf4300550ff600c86b72bb10bf600c82fd0321000e7c6800324ad024e00a92d48057385c70f85d917b9009e0138fa705524212013c2c305563e6a00cc3fd0032497c559802706922902013c01924be2acc1fe834f145a53444c54019805600642e991128033009c48684b1231e0062013c9470eee024c1fe8abd12ee2aac40e8027095e260caa980ff2a99251e049802b128e0062486c77707fa2af44bb8aab103a2432258c0930056006425889478bea444a258c7c309622af44bb8aab07fa298454c8a510c3e11141f491348963024c00c84af096206c44da493588124d4a049cab70126279a486cea71d45024e551802b12ee2aac1fe8abd103a006454280930bb618144c58ea72aa6188457089c88057262c25780270a9a03fc9b883fd157a25dc555881d0032450c4e886010056554c3bb485f822a559a405c3631f651dde55b89e68de71cfc82c4691905e581a00cc01913151a1e3108afb242600821fec3fd14ed19fe49a89168ccf11141fb84948c9b1224a4145b7aaa6149e19294b8895b18a42a9864d1d5d07be31f82428057558c4c1401980322a1400c89770126182c01396b680431124546401992ee0ff400c91412df620ba00ccaab00420ff44be8019004e4dc44e887990a4a4322010c3fd155625f400c80b1004e1a1c33f870721ae433c5598777217d00661fe8977155625f40f7802b095a497c0109099003216da010c80b00423be48cb402187fa29dc555880b241226b41fe897d07e2272453086210fba5b844cf8aa3122a45ec81c942513cd0066343867f0042006414e870726364b0c8e2885f1cd512b601583fd12ee2aac4be81ef09d21a1c34887e10cce166c4c9890d07fa009c25784ad21ae429c8598faf0d9600dc03186f311ca2144045808d07f629da015c3fd12ee2aac4be84af095a251c85390b31f5e25ec0f7897709d2149c01584e9095e12b4507852a92f700dc03187711d8e42fa4a3c1ef12ee13a4293802b0cce264c1fe8aab121b0334417466787fa2aac4be84af095a42348478f9d213200dc031882f0ee23b1c848402b8756)))) (q (q (ReplayFast.packedGroup 6 0x2d3a94fd1bd1d1949ce96c81e5218e453e97f902883d701dc12982771e2a19cc28b90cd017202dc34e895305ba07ac035904693332664806d273246116ee3bc86c1049a143ca1a929f0de242c402f8927208e213c90480912052072c0ed900d0b76431a376d14f0dd91dce81489d1124108d63b982351fca4824814557183b607548149209208d55b628f8525214a3eb4350803700c656fa941c61724364a0ca95556388c61ff2a92c6ad0d561fd2a50c13b0772073c0cf53c380924f0aa3cc4a105a65aaa592c2b716490c5e2419583062d507e3d488fd263546c68d8853aa8275af483543fd9fae090219ac48308620da41b580df07f90c5e24182ef066a0a34230831701be0844aee431788c2120c177831723ee0ff29f3c449118623148bd887922ce074410d492f8e6624ba1e0c445078104b6035812ca73b55b4081517f8bea45fa4c5c4451315260e31189828d3f13fc34f527d80c249f29bec3ed2bc9448e40c9122a4630184918471b90421c6a480c04712014746a3c91d0a6f7122ca09513188f644c24cfc525133d409e22e9026a5b70b349be52a983ce507a775c4f52d452fd621c8bf4945b1ac4516472d8e5a3baa857c44f2bc5333e9ce8cce8047084401143c187d20f02096c2af02591e8e24587a29d3309dc74c4f9d88b642ba393cee50e4d0df61f6837c907f121c7ce468989124f9a272c68909c90ae615c883ea32310548c84ea7890e3a9a32dc6930cb523be3f488ef042608442718947005a47b62638538a38718f490393d3263945163108c2f08c659ac58c49f988f627e281dcd3f103235027f3c63d153b115c2408a9c9e3f15842f991ce953b20949bd8a9c983f08343f449ff8c7656524fbd5d3118527be9c6876d27a61f524dcd5d3183d26c61778f1e8da35bc4328468f86d2068c9544637904618da21dc4610e7e5282128c0f323d9093e51491451452093c39a801e849f1c74081824f04a25892200ca4d07ee26a2116d03b2b2d08ae91a83252a09081601d8fe704b506fe22384491371022631c81bf0cb9007e0448af3130e1a3c344801f091a28943b78117282a20ba0dfc6890d02093412580ad0c0626c200fcaf3003e5344102401f837e470c5798aaf130e093400f89d7146627dc53c84830232295c19c87412006064cb25899a803f06fc04491c308762bcc4c3824d003e5344116822b02320ce409a882f016248bc31a90112842152a115c9ff069e27ba0dfcaf3091653441164089a3862bcc5578987037e0224b03822c837f093484586890d2608ac2468485022e1f8c7fe90db0da24b6a044caaf049a422c0448689003e00a4349848b09061f8c0df90db08024122044c987155e470c0e586890d020934125908b20f2280405682df1f5e1c140308035011213a4766884721ae155c93290b2a387092c126829d2ac648fa579c45702521cfc5794ab98d121a04b01968501621c12557caaf2a4a55bc40b881914e6470c55c556f955e207ca92d525154d5556b358986aaa30fa41ad962a945f09341278a2e9dbf118476f536784a2092c9b3536f8bee48ba49bc93726dd4e0e22e9382948711b42348a42aa5b120c1f2550b94ae11bc51954d783d607dc2e554238e86400a517c48b145d50462ed8a5894bb26a41f88a5ca5cf157c7e05287880e50424b3c24d049e08b4a6b8966a077230c8bd8955147128c608b92e693ab119c23489d5144a28c27f8c5532aa13aee1808eba94df207455c4a638c56485a529c44928464fd251cd2352a1654124eac46b08ce2752517c75d066d2896126824f09125552504c629100928162f1917c93631c1416f4981903e2aba4b3c97512ce0d3c4c0422d840a2824519834f147108161028a1506922892102c343068a29ba094d52d040a11f40948411045904a6a96847d025208b6ace8a3c82535a14102956f2a5a10bc128824b074211f4240847f0d1e1a24340801f004a53ac3b787052ae21474094854c840b54b4102847f13c50816a96847d09024a1c5178a43045a0d045028205131d08b6a96848108fa290c51782e914a6112c23d8a6306b6082423f8465003e00a40df89b103263fc407f8edb04593fc6240847d148611ec53189b1032600a400f847f037e093481d83211fe14a1ea96928708fa28f2943d5992a5a11ec9438a5c840b02b41025287aa5a11945268209250d5666126952d0c62256423288830466566440b847b14ba4b4c4d494852b3b28a41a08a00ab33119440287412ce94a1e3f5835b250e28a2ac9c5810c3955be2089602aa5b005c127801f04a2115c22181032a5a1c743fe93c52ade55c4ac984992b32104420980baab33007c0c8812b02061c7429b851711dd564e126824b2b260b7c50055718d121a04383874d082202c4b42556f849e094422b8443278a040c38e87fd0d121a0434987c12ade55ec3a6556f849e094422b8443278a55bc4bc8a24aadf040c125956d86063bc2ab1c6890d021c1aaafc303202d556e1818a28aaab045419a4205849a092c102552d802e007c012820d01fa0642a68c73f228b118457950858bc65b8a7ccd1451f324214151906ea97702b4b4254a788ce11a451849e988d611b44f4527f8c5e065493f548f8aba15eaa41d0c70b4e410a915c44d2c0947c61ba922b03ba47c2a3cc20d049e09442318442a88720bc3fd5071860a) (q (ReplayFast.packedGroup 6 0xadc12b8fe50a6a43443c0849306063a0a149c69721a9095e15b869d1131000e02d90cd2052000c000803900663f947d682570d7a015c07f8f15059201d4ac48801238a42c486886e121aa39bc1b0893909d259ca001c6bd00ae03fc02d90cd1e2a000c7d68293059201d4ac491c521621b8403490d506c213a49cd8fef11be3f949a488011cde43421b0c2c926be5b54099429380063eb402d90cd04af42241908e731136227c465934911c6247c12b805b219a422415586bd1e2a29fc36f90d50ef22f5a001c05b219a40a4161827d03b2073484b904700064224739889f109e5a8485e4003879a0b1ca0e807f05264ccc858831d0d7e13f4001427d858609f42748a41217909f6161946b108e49048cb90891e2a506406b8257a1623bac85e40d78fd2341a02dd0291e2a016c7fd85e9216214543398fad0066035c8448067055241dc02b88a7283202042b79047039a04ec7648ea5212e212416a88672752575a06bcf150ce63eb4019805d01061994453805120ee3f9415a83010186035c082831d1e920b3c84b827d1d362234a3540d7818600cc42d885d10aa478c42580d704ae054c1b045e9a17a016c7fd80690d5e40a42f486d5113a1d3432b908900ce5b7483b46578d5e195a3a6d02900b63fec034889d0bd21b547d68135006613dc57e9089111622dc84b82bf04fa5a741c88acf1092198c0fc91e30e9922de16793e88e9b3c543a6488b80b604d47d690291e2a431c0ed888b159e41dc0fd80571d6d22762668f1509d2148c28f8fad218e00cc57e81db2112022c424884723c6490426984d10cc616843a6c07f240a501c84b907705664d922f4c05b0bd1195e16893d4872313dc92b405ba0520e4403c807100fa01ec8238fad216242240339077006604ec0e6805b00220aa473390c70a3e50642b78657212e0b549f495d70daa0dc486a8161113a4bea32bceb321790e4635790291e2a195c83b94072112229c858874d218e147ca0c858921b20e4414e82d705aa3eb484b803304fa0de485e90f71d9a213486a88b7287e43bc86d43918cae41dc02b874d218e147c78a9407114e42c49848b4f217a42244ca90d505f60e424cac2a7055226521c8c77d00de0e425a7c6d527d126567d68977ad4a425a3a6cf150cae41dc453874d2161229e28a92cf0fd250623a6c65720ee1d347d68f15280e4224154902903b600cc03084fb26251d3678a94072112015c16b8d690ce6148c5168f7b2162506422c90bd09e61d3498a8ccd0e1a0bc4a51474d9e2a19cc8589097054e4144a0790d48caf42f48148067211200fc357874d0cae431c28f93511f5a0ad4ae482cf212e09f41ba88a70b12132c0288fe50602095c447889310ae213c91e48a7a052425c1ba8fad04a643641d28ed51592018c0fc92d92161195e814806721121d3432b888b1f5a0b4402580b89117174c04282b50a1a076c5878acf059e080a32bc5d320521d3401f84e90a4614547d690b1056a076c03190f7286a22d442490d521a2478c80783330f160b3c32b9097158e2b541a28e9a8e9b4d447d68137056a014429a866521a242c4351830313290dee2ab90b084fb077c0ec90c7262e40a20f5d2692709019e78a837b216209f47d68067214a19cc86690bd0f0e1d347fd854521aa0c8c0f5812b12ee3f920f5c067214a09f47d6837b21621d347fd854521aa42f478a8673219a012c28b807704a609dc45281eb0a16431a3a6c27d1f5a0dec8588f1500ce429433990cd217a1e1c14f83211ce625dc44d8fe5114e14d41a986cd86064342033d0bd00ce3fec1bd90b106aa019c7fd827d1f5a0dec858829f0d9a1df43a68b271fca011409590df219a14745a7474d80ce3fec1bd90b104fa3eb478a850109fe4334863940b0b624e121aac54521a9019e13e8fad229e3f94022806706420dec8588077053e42f467290cd0db21474909925b06aa222c4478859114e04141a980c10ee21e0c868824f0d561d341d7836d0059496e1bd90b104fa3eb428e86d906065734868521386f642c413e8fad0a3a01dc36c80ff2549453e354829f11330c04061820484fb09f485286a9053e484c85e427d80c20dec858829f04fa433444c92fb1ce64354873c5451ff5226601a889923c626663c2849312133f9429a90d084fb00d4030829f121226647fd8321284e212442391e31196124c13e90d10cc614d49bb8fe493330dec858854513324352484c909218e143485e490986f642c428a86af0db200d414f89092a1a40a48238ea5039a212476691e321aa4cb4249878b21a127c628190bc86f727c41bd8fad09ee42f21bdc9f106f61ebe85284d789d642f21bdc9f109d2439c14f804b0d5e132c2b790bd09e6431c976931721b240a426b837b0f5d27c68a78fad13e242f28a7c03515f9439e86690e7219a13d485e50e78d3a0a7c94e49f1853e439c4f890cc8e131c2475c50e7853e4fe47fd8071229e3f942ab812b1116233c74690a50a4614d487390d105b21a8c2498303212e00fc12c902906ee43cc86c514f853e414486a8b27214a148c968803b0daa124ca0190d121b21e2c3a64b258f0e2c925a7c29f169e496c039938b017202dc86382d903ca453c84b525ba1620a7c92d82d9259a431c2e685a11a55496e823829f24b52d3e14f827700ee43d405b82d9212e49cc82383e1076a) (ReplayFast.packedGroup 6 0x249c9d090d8838b0b1c9fe405b807642f402d8513218e1b9c27482c314820934001805503be075484b9047028239f41e6802d0536476408d957280b70b0c01d90bd0a26431c37384e90006016c84b8a4103aa411c73e83cd0a820a6ca2c918080b700ec85e8513218e13a40ef8a408077000c02a90f321b20a940e2803b1f5a016c83b803527f6478c4908253298a434414986f50efe42f2129c05b20ee071400190f321b20a9401d8fad006a4fec8f18921112224fc1bb856f0b1629dc28890c680b700ec7d68253049a000c87990d9038a0a9434c80551e2a50642b7858b01ae431c858851103be1b14882920317d2411c018816702f201fc7f2802d01ce33f201dc2530006015403a803b20ee1af4a0c82c904e605e405d403b8bd6431c0e282a5000643cc86c869906ee195c2b7803b1122478c49f892100b629da01dc00321e643641bb93fb04b200ec7f285350d99195e00190f321b207141bb82a50d320154a6290d10cae0c0c12c465780060154a6290d10bd6431c44788e9217a1e0428585548bd7000c87990d9038a0a9434c80550b165064a62907721a21e04181837704b2223c8f1892d12421c8433686ee84a7422400182530b16506415ec06720ed094e863805b038a1ba400190f321121b1c86c82a50d32015478a93a1025a2a0448f9047119605041298fad00e6079401688970cae42c42c38e73270a3fea129c3e71a5e021417141c5854a000c87990d90d32425c0e2907704965064191856f0b160b4c16390c71f5a42242888061289e254c48f8925124e43544658905109e39cc93e8ffb1fca151490495710b4217aa0e2d097054a000c87990d90d32015415e825300ce42241668fad006a07142c594c521a2124c3c08303111e478c49689210e4219b437841c5857a0b347d6803504a6000c78a90c7038a411c02f81d51d7a22d448441c5849a01540a08e7d03ce01fc1e681c5005a18fc958865780aa15d6758921e84a70af415d82cd04a50af615e8fad05260a9469742bd80064b6c15dc06721110a96001829d0576425c1919077057a0a947d692db21110c8e35e93fc85770a740018055058a0aec1578fad20ee42249e186bd283205e41394257872242f2129c2931f5907ae7758ffa80b7142c85e400380b64334129907704ae07ac85886c50646166c00190c709f242f43c384cf11c6249c41990d909423f8484b40038646166c0f590b100063fec12b807104a641dc35e805700b6433429092ed249a17d42c290d901761a6416490bd211213d475c92fd22790c8e0f590b100b6433485e878709ea016c866825320ee015c12b80031ff601c419185210b0a4bb486c869903d642c436285750de1161614e82c112ed15d612990770d7a095c191924d0ade14840018ffb00e2015c8148921123e219c2ba8273017602e49dc8371039604ac8238fe5027600e40b0457584ae094c83b81eb0b0a42c2191c1eb2162095c129907700ae000c7fd805b219a431c27c8323217a1e1c32b8575053a1bd42c2891e8aeb43343c390b1218e13e436290290aea411c2d08e9503a2238c493883321b2128484b81fd200d15d6866857521fe425c1608b188aeb431c0578575212e0b040ee8ba28aeb02bc250926121b242242ba82ab1a69195e25f83228bd34a0484445858592155c844432383d642c402d90cd218e13e412b825320ee1af481494190b0a51e4191458584a641dca0c856f03d642c402d90cd218e13e40018ffb04ae01c435e80572052161486c86990bd20b4c98a82730176411c1b881cb0cdd17a686690c70647425c16081dd1a5e4fdc5f441eb84ae094c83b86bd00ae092c0018ffb00b6433478a85450a2e173c53f90d50dce422419190bd03d6431c28593850aca3a446d141eb8d7a3c540f5425784a641dc0018ffb00b643348148f151f5a00cc12b85e92162195c27485112832431c2c093848caf3eb48448061219a0b0c046884711961cf41aa45e99f5a095c844805b219a40a401984fd15f9095e129907700063fec02d90cd2052095c86a900f058e425c0ec8325858642f42878a4084af016c86682c30ef2095c4278927289642f212bc05b219a094c83b9029217a0b0c019850f286a3a9404890b1208e0764a0e909684a7000c7fd805b219a40a401f825704a64344192892123c61e1429a8fe4864b433419290b12d6a42f2192cfad219a0adc14985450649094e7d680672112433415b803f04a61e04249889323c6213c49082932952279c360904721aa403caf094588527143c85e4257a19a0adc12b91e3124217a4868878105261d348584293a1a243342a282928bd3019c84482b70d3a3c5435a90bd1d7242c43738a7e84af0adc4cc400380b6433400190770d3a0adc12b85e91f5a145c85890bd1dd64bf475c45e984ae13a4001907700b6433402e8ebd0cae2422192d0d50d821de4a544257800641dc033908900b6433415b9029007e095c18e832521aa17a486887810926478c49086970cae3eb234bd029007e016c8668f1524da40c484b83ab0e9a42c49148697279e411c86c81cf28d91d3634e86c50ddd1a5e84b805b219a40a473a91f1218d195e02d90cd000641dc15b9029007e124c449884f0f02019c84494271d4a3a4c2889047216239d486345e9800641dc02d90cd056e1a7429a88991fc90d863c390bc84af))) (q (ReplayFast.packedGroup 6 0x429478a931120ee1aa403a95a70db64ba424183ab003240a4022803b201e0ca4095892921ea2dc405a90b109d214940d190c7208e01b4096403b9ff6011403a95a70db64ba42418019217a016c01d90b10a3a48941db403ba08e019400190a51e2a4c4483b86a90db64ba41d58075003240a426684eb025a431c2928997007602ea096c5a110f900ee78a931120ee006481486db212e07f401d852525be436202dc0450006429478a931120ee1b6c9748075003240a4902909728de42c4275812d03da016a096c0450006429405d852500b7431c15992fe8077000c85284eb0566100a00cc6db049a000c78a80190b3600ec7d6899f00ea4ba4023940b218e569c24185a1028207944808e7707a600b4559918105ea185c22180cf04421ddc1cd921e807742f400190a5006e140c01d904700be016c83b93ff286e425c86c81d30d4a04b4045405b856a42f401d904700be000c85286a90a0600dcadf403ba17a1b6c1268003214a3c540a0920500fe3d9c84b8a51063a0afc83b803b21624b6486381df00b63fec90483571fc9016e00190a50a0600dc02e9237011e3f94423804d10b24de4016403b9e2a01fc5289077240a425c15f81410006429485e8503006e021412684cd00c648dc11a8fe51ff6013402d808d0a5221240f486ce8033000c852801927fe41dc9029047027e3eb496d84e90a3a42c4036803a827f42f400190a500324ffc83b86a900864814823805f0a060ad4adf412da0ce212202dd0bd01fe000c8528503010a04fa00cc003214a425c00c8fad00b604b485e8503057e04fe09a8b0e825b016c00c8fad212e4b1415f90bd01b7000c85285031321016e00c8fad212e3c5402d90b10a32020c8638a51057e41dc00190a51f5a42f48f78849237a2a6202dd09700323eb415f84e91f5a018c00190a5006e4da40464019849a01d402395a7063a00644598141120213a428e802d021642c40608ffb00d24d5c268401980ea569c36d92e909063c549889077208e4d4c1ef801909d21474858806d0006429401dc4d1253e237200cc047049a01d436d92e906d200b421e95a709063c549889077133e431c00190a516e202ec0858335003242c4a0592f7156e533200cc4cd09da17346958dcd04aa35aa001c0191f5a00ec866800326a24222001c05b000600ec8669317218e00647d6852301b622cc2d085cd208e019c83b93ff212e0a9c74c40db8076433400c8fad01b30b5c15e403b80b642c485e80d920ee00ec47189272d6900ee06d80d920ee00647d6803b217a148486384e900b642c4362800320123bac8238ffb120204ac09640db81b241dc00c8fad007642f429090c709d2016c85886c50006036c48f924120123bac8238ffb00ce42241269209025b2c947f240db853a036483b869d007613a402d92b52161036601d80191f5a000c06c90d90b1e14b41ce943722de02cc0c340d9807613a402d90b10d8a00647d68521218e0364823900911c6249c85e87871065036635e80191f5a00ec274805b21621b1400180551e2a050403981e523d2030406c9089059209c4139839905e20e2422183d7046e3cf47fd831d1f19036600c8fad0076000c0a081e501b2436434c807309d2016c8588897053a0abc191909681b3163c44a405b80323eb478a86730a2e00ec86640199e2a016c866812d20ee071482380192162020445340198006016c866812d20ee4ffc84b8f1500aa07148238eb721120ab40308245262e431c0ef824b029a3c4c78b84a709f6094c7fd920900323f940608031012220dc4da947b1092211c2ce885511964c641d983ad027e036406d844f05d210b2129c12d20ee016c8668f15000601540e290471d6e422498b90c709f64ffc84b82ad03be3a04a2f889e838b000c02d90cd262e431c096907727fe425c0ef8085031e08040e290b10b9a16844a2908905960afc5d041c58006016c8669317025a41dc9ff8085031e0804863909703be1abc02a8f150a2a229c33290f30996007484490d90ade0ab41ff837119fa45bc0c1412d8006015402d90cd025a42c433282ba825b0ad4001805b219a4c5c86384fb00c6133401a812d208e16840ea9692825b019c844824d0006016c8669317218e13ec031803500aa0504902807f212e00b475f80c11092211c425885523c6216447490bd025a3fec1c881050aaa198c1a2825a825b093490494011fc9016e096908900b642c401d84e90006130485e825320ee0a4c0e2807b00fe425c7fd90471dd6494c9384253825a422402d90b10f0e3a4a096c03b025a212c47484e9217a1e1c2aa412d857a04b4158803b09d2000c35e839324fa3f9425f8ed703960242096c03b09d2425c16286e9010a000c0968fe504ae422417186c7150a49f483b884f286e094a12bc031007613a402d90b100c63af483b829300f601fc7fd904703a609f2096c03b09d2000c096825700b7020c02d412d8dd2021484b908905c62a1483b824b286e200486c90d10d321e04096827f208e48247fd4257a162425c12b829300fe0a6a12bd0b1212e1b141629077006a095a149c2c300b642c4362824d007613a400186bd038a425c14993ed1fc90a4e85882930537411c0e982c30d8a00ec2748535217a434446d90f68527000c02a8141005a0a4c863858b03d215d2149c08500761ba42e9852e84a7) (q (ReplayFast.packedGroup 6 0xc3418482c10dce425c858838507923fbc79e832f1ff5071600382ab2199036614e8007219a3c5416182ab056e0b047d6908920ee425c024830d0531016e14e8007219a000c85282c305560adc16087811f5a422483b909700b63f947f989191ff6403c86a405b8942436401d8007219a000c8528f1506160a6486a86c100b642c428d80d92179016e85e8007219a1b0400186ed214900ee02d8fad007604fe00382c3219900ee00390cd027e000c852805b1f5a00dc00390cd0076248206fc1d92051016e02d80df1a5d016e06f8007219a016c85886c5011e422400190a505920b3483b9097038a456487d8772838b411c0368007219a000c1f190a481bf001c86680df025b0adc83b40df853a016c047908900ea001c866800300920b042c29097218e128498a92db0b42166480e85cd1c61016e02d808f2112341c78a941680b7023c8448003214a037c14e82c920ee016c8638003214a037c14e808f21120b2483b82cd212e4bfc8148007219a48a4683812d13a2248409fc3610de904b600190a5218e0b2483b82cd212e519c86c829d0086036c03a824d0b9615a42b3802d019604b449091e32d6643443a390f8825b001c8668003214a4e4437a90d50f021d1c86840dfa18e036c04790891a0e166c9148075049a000c8528007219a1a6c78a93631e920eac24180bb017206c497b89350232411c2e58ffb00ca15a443e802d20522adc08f40db800e433400190a5008a011c0248fe5205241dc2b98eba811f001c86682ab011d036632490c6811f023c85890bd0183001c8668003214a1a6c384408f8182023c7fd40c18006429400390cd19ca42f2047c007219a1b1c00190a50d36151486a89530ef2000483a403ba37a3a12003c00721120af404780c100763eb400190a50d6201249a590b101b2431c29280db2052037c0fb84a101761c2c86c80710daa326c7fd88e121a9037e01d8fad01b2431c97090470a4a023c0039089212e0f841da8df681b700ec7d680d9218e4b848238525011e0304003908927fe425c1f083b5054e345a06cc03b1f5a03049a590b11ad2092c04780072112000c85285d3025a40a49ff943701b243642cd85cd0d4a15c489e80730282240446e80df237a036a096c03b1f5a03049a590b1011e001c8448003214a383c94040dba42a3f9206cd097000e422401d8fad01824d2c85886d31ad228b422c808f00064294a1b90d90ae25a7c823864b1cee4f5c776408f8182000c852808f218e13fc85e40c180763eb400380d92111023e274808f20ee1ac406093412161030600187ae811f030484b84e9000642940478003214a010c0039089054200ec7d680770db24b649bf92df208e40a486c81cf027615dc87540c1800e422415e803b1f5a0b6400190a50d624f7c047c4d7216100ee00190a513e2001c84482a90076425c00190a5000e4224047812d205204fc83b82d50182018450786a101b504fe03086a90546283a096c03b212e001c84493ff0579036e2cf90d08183001c84482a921aa023c01d9097000e422403080db20ee4ffc814900d2731023e0039089057a0304823803b212e001c84480610006429401b93ff05aa40a40e682a9011e212442391bd1196326c91890d921aa1ec42cf8fe5207e4342060c03b212e431c003908925b242c406080db20ee1ac416a82a92462435436a859f0e1655b486840db800e0aea060d0c725b242c4003924b211100ee003908900c2000c8528037055a00ec060889f109e238c760808f218e074c82392d9027d03060039089055a018400190a5006e030446788d910a23b0404790c703a6411c96c837a8183001c84482ad0006429401b80c1208e19ac25c40c1800e422403082ad0006429401b81c5025a42c4046884710b23fec06d907725b2020486380c11bea40a2060c24b000e42240298141005a03041908104838b04b485880072112151491890d4825b001c84482ad00c2000c852803724aa001c2f440db8076036c42491bd025904fe94090b0825b000c74690a481b7001c84480610006429401d82ad006e023201dc00313e24292003c003214a001c1688fad13e2000c8528007059641dc01d929f109100ee01d90290006429400382d11f5a00dc1679097059641dc14e824d284e428c7fd90472412016e5938fe48077000c852800705a23eb41679097059641dc85e85030571006604191d2800f00ec0038fad0006429400c902900823c5485e850300b6425c15c9077057e04b403d900f258a474c86a80db009e50d409b90b115861464101412da17a001c02d90971f5a0afc00c90290006429428182b920ee1ac401d8f151ff604d402e8b0f1586080c0fc85191d6e42c44c6804f0ee23b447f2405b800e3eb4902904700be000c8528503007600648148041011621248de8c9b21b2479c02d8fe50f622a6483b405b8006429474785a320ee434439a826e8077001c7d68019205207640e69097240a411a003c003214a006481480411e2a4c4483b803b000e3fec7f290bd0006429406186a90602570c099820510ae0acc46990971d1e4b3427f90c6800f00ec7f28f15262241dc03a95a70db64ba400c9029201e435485e830100064294020877d000e42c4a05851d26e64bdc08c81cb0362411c09d805b218e4b7c0fb90d9212e15dc15990ea80b713fc7ef403b8006) (ReplayFast.packedGroup 6 0x18544448230896b03fc119888712ba52d49b844a388d619dc3388959110623145b18231269a565a201c0af026d1006057812e87ff02bc0ff43fd89b24e3a15cd22f0c0626ac2fb85d3094a12ac1fe88f1154218bc1f188ff111240e41ff840115764dd415c89bf0c4605542bd42b98c5e0f8c47f888908c60ae42328a16880318bc1f188ff111226ca1ffc5fd152d0ff62fb83fd0c5e2a821fec8f90ba62a841f1c4ab094e06542d543d788a249ea1e9d0590f7e3d521e4c36329960e9c203944c876f120c1418337045a10f41f383dc876b242c25843b3a2f6255411543af86c644621d6c4832a510e6e25f86011e4255ec29c85650ac60224072809d0df214c21ccc72900490e461c883ed07e2371a1c8cbc907d22f821c5ce390bc239121c4c07d259d0dee15788d5019d0dde0b182ae86c318e4122823c86af03c4a1743558c8604e419ac20d13261872197c455118d0ca64e68916864b18d42a4432380de258c940430f82564e5a186c2b704b9005e00b93268617005c54e4309802e3f9a16fc01723850b7600b89ee85b3005c1fe42d7802e23ba168c01724110b3e00b930a859b005c900409d802e0272165c017226d0b2600b83ae858f005c92f42c5802e4c72161c01723310af600b939e8577005c95542b9802e18da158c01712f90abe00b890c855b005c4a342a5802e2ff2150c01721c50a6e00b8f9c8533005c3934293802e50ea13fc017249109f600b909284e7005c846425b802e421a12bc0171ec9094e00b907c849f005c251424d802e1b8a125c01720e5091600b8fd6846f005c7d54235802e3df2110c017107d081600b8f9a83d7005c7c941e9802e3dd20efc0171e59071600b8f6e837f005c7a941b9802e3d0a0c6c0171dc9061600b8edc8307005c7634177802e3a9a09fc0171d2104e600b8e708237005c08d412d802e1f5207ec0170e61038e00b8baa81bf005c5e040db802e385a060c017143d024600b81b8811f005c0bb4089802e37fa033c01717b9017e00b8abc80bb005c071405b802e2442016c017154500a600b818c804b005c34a401f805a005e00b8af314e5005e00b834b049d005e0338af3138a29cc500805b004a0174047824b049e4e7400b845d2342007c044802928ae1ccc3df9071018226da014c24d04960f9c52e82dd0f22017a00bc401002e00a40c1824f01b611241258495118a21e40488a491496188439990711529024612780db0496037c1809071202e1ccc04840df889212544628879136e085c3108153134502460a989a4811f01740478025102e45e400b802903060244526815313510246125901729a21cccaad902480bb534402e801f12cd01763408693105252dc399905b0fea4e0c29b402580b628040488a73004a54dc4c34025a9a206fc340824d002e092c01280d101fa52ec05683e705be04d44e280ff00ba037c40b956f0cc21ccc38185ff0253132c29b40df936e125430788c322f608cc4f1409194e6016c50080912976261a048c9c507ce2a9ca6889871452037cab78091145e0d0c51e40df8c4226dc06895368113092c83c824f06061ccc869405d81be022202dca0129a2016c02e846713aa25c202ec12900ba295c238847313ae04e453c405da94e542a02dc129049604b402e8a1512ea4e7402d813f145e28cc23a964713ad04fe0948975137a285400b802904962ae420784071336291c0c18153155e557c81587f320490176094812d08d604fc4e7805d145e0d3c4f0413f88d204a40968a3d02735b9c4c3412d825a11b44f48a43144a263a096c97514f211e423b89d7144a28ca06fc639256d036e1a7824e81b3116cb3540c18c42188c547408f811e29ca048ca7314de2a9a047c981154d01d60788643022e4752033c4632aa9017e00b802920b2101c0c2936680bb11a423589d280b7121c8d040418eb6465201ec95522f618c411894c316c500eea5e9515101900de3f587ed0fa1001e09d80651061000e03280c31071000600390cd0006429400085012179000602d80011f5a000c8528037007a249c42794271ff624848de808f2112093401d8007219a1a6c85e852b15ee151404680911fca435402f85bb208e425c90480de807b001c8668361007a431c02d8007219a000c852939121aa00047d680370d361bc436290b1217a01040468849109646f447493290ade1564323838b03960c92020c05d21cd00f60038003000200ec2e98530800342f400090d1007a422403390770092092c00390cd0d8e016c00190a50f0e3ad40608ce51fca42c47fd812b019620f418780771f3a4aba000c007219a00f484486c700b6000c852869b0f021bc413f8921123e3fec8de8557216242f4919800112a60d5201ec05b0076001c8668003214a3c5403a803d0d7e1b14858851b217a431c3c380db008243442ad90770592471435d90d902721a7a020c007219a42f43c3805b0006429437a8921237a2bdc7f280411d1a41da020c2c9100100f600390cd06c2036402d8003214a001c866869b007a3f9402190770592200486887810de2247c9208921237a0104814943721b200ec25a85711256431c389851b21aa42c485e900f03d5036602d8003214a001c866869b20e9016e09f8fad000e4334096805b21a20714844807501b2435414e8007219a3c5440086b700925a347f28273238a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11242268a75149e10963df87768843168c0ed8aa10bba26ac2e9862b0d02188410384ab09521094068821d10ee21e48bd88bd118a3b9c215842114bd10962d181db1542176c90d8a82884308c40c781fd07ff15fc1f3840d0b05076e55084210ade1a042d186210afe1a64212862b0ca2245c43c821b029a10ac880818f122a23dc0dd8677001a00142558671094e4f442d096590f861f344a1894b10ce21440b089ab1576297c0ed8a7508460f9c1fa83e114062a344c48289051602b473c83ff09cd108634085a30c4215fc34c84250c56194448b8879043610ac478891511ee06ec33b84ab0ce2129c55093d10b4259643e6894310ce24f421095d1152d108634085a30c4219dc252800d000a12ac33481610f5a15e21ffc60107fd076e2bf84a5104a1ddc7b185891efd06ee2bf86810b46188410384ab09521fac31490010376162c55084ab0952168c340957912b215fc0dd81d191061a7a0ddc1bb094607445da89e483a307440dd84a30d02168c31084ab095215fc3f582070c5240042e987d510fe279455084ed14be10340d4902703fa1ec452741d18376128c2d186290afe1a0431084ab095255e43f582072002220c4ac86e3176a1a7c4f241bb9356168c314857f0d02188425584a92af2245c3f582072002256498d85e70d9a2a8454186c70946168c3408621095612a42bf87eb040e18a480087d510fe3a8452784512af2245c98d8aa10ba61294210847908e6086c4f28a5f029a076c0e881dd041e06ec202836307b64bd47ca905d0bde0e7a251c4a314ea168c314857f0d02188425584a92af21fac10390010faa21fc462844908da12548b481dd1355128e0e586630d0a27942d184ab09521a04abc8959228e18842bf87eb040e18a480084490b161ba443984a28d0b168c314857f0d02188425584a92af21fac1039001110625644ec95050b1648d43a08a6d0cdb03fc87c46639312168c314857f0d0212ac254957912b2190c08b89f308ca5274402457f8afe198c9e286b68aff198c419866d102e0b1c342868b106e2a5c2bf877690730e548b948338cc6205c41994f10d6f2aec35b85a2906f115c12d457f8d02168c31087ab00ce293c2bf88f52ba119b6331881708ae19b2419d3c50cc519b639c87fa8cc729d433185a30cda205c40e8f7315751fb601687f48cc7168c3368771085e29d440e86628fab1a042d18621040e12ac25487eb0c5218523d8c14d25f10de633b866906f21eb23d7c643022e153a3c2c0d1285d1dfe33991808eef115c41287f88ee711240ce862f1ef11d3e2b38f5c8e371d3c38d474d8e5645923a3c5f507c51cf63ee937a898f13142638731858e19242a7457f8d021294255815d0afd1c9e106863b27ca450c30e810d022615a400f472190e6067a385c63f041a4f9430e91430ad204e2384c0a72486026c00f46f58ac24f94a9582d124351a7ea82946924691a6e231869f2aae1a6c11146f1835e1bbc8d74171841a18742b4856708c6136427084e301be555c37782230a7e05c435987c08ddf039407b801e8ddb202416146ad8d5a1aacab146cd8d9a26aa374c00d001212ac254820908d622f425c88c3033e0ee424a46e39542175454b458b895612a4104949108f2162a367c0cb03f6413c022801e894712ac25482091156128a366c5e3152d1b1e402874126e11b0631f85611d891ade40c8ab08d3f015487994c52ac5024631f80908caf163432b469b8a6a558a11dc63f1f8611fc8d7951905a208f2048c11704764754abf80dd01211a6625584a9041218ac800469795160c2453442b98fd20b5c10982111dfa044c15c469582320b5a340c681138d1a4ea8c91af01ba55fc11b4681aa3a2622339c10f0212007a0c1c47f0305168625584a70b4119be244811b047119b653a881f156119aea8c91af2afe039411b437b8852121411c81b3055e0dec2f54429821e5582211c4ab095219442148915084a108c45e4665890a43b2324c6490c39198e55d9441156110a625584a90da210a421590008caf163c84f46498aca04e231bc6450615183e320830a8bd7017c111451d821e14722f4c0772d8a173a2efc077284116ee40e84948b470a5c5544583892a29d22bbd30d235e546416892f2852f53cc14b4573905a197a14bc29714e9156e1068635245e160ca8c451d8212017ca8b43e38fd21584109821107c606bc27194ae87c7023c00f84c70b250ae6263801e852f14744c4951d245e174c3f584a50956129c25489c7040e0ae42fc85731542188c31688e711e621042bd85790b5616a40a6815d0f56063c3e187c9149e297c1b18409052d0ae691785d305722a0c4c4855b0be22a841f1854113ca592452f43e3954226ac2bb83e28b430674773920d0b5516763998829285e14dc3fa8051230d162e25c85858b4a2d8a2bbcaa10bbe26aa2a0c7ff075615022bac7e50001156e2ad89c68ae717fc54b457180ee02da1f1c62f07c6483481c451daa362aea11bc163046d13b63f584ab095218b4a488b3a8573147494684ed0ba617f430182b90ab72a5c4d584a50956155e31181552db64fd215cc2b90aae279455d89c7091a47422abc5f705721ffc4f28aa1138e47442428a5f0a831f943e480008a5b0d8c2048eac8a3b0ae44f244eda9e629d226bc4bf2af600b439c8f29059112e610484ab0952) (q (ReplayFast.packedGroup 6 0x1d843b3802d0ffa248c2f744d188c2158431d87d30fb220242f7874d005a1ff2034c4d12502133c034908b0d963ff4a2c90d690b73c643f4484f8e7e1f768ce85c510b5132657695d1169506f62e281bd099217ec39f885b23391e863d087dd09de4caa3eed0ad0a123e823d0d09b214213f47cf44c98992581a367c13905e113260de863b22de191c3d0882f0e7e4674ab4942d10ae213c26485cd03161f743e9928f00b61544367853e909f1364427885ba30e14da42bc2112925213e07c853f009601540fd47a1837a18ec39f884f09921b34073853c89934674a1695690e7e03e429f84c900b61f043d085c6909f18ec2e0861d04261b3407c853c837b191c348863b109e57d4ab587dd10ae136423093e50e7e467429e88550a6e06f425787a10ba1215e8b788518c8e18340c3885090ab4a6c29e4851ad4e1b0c81142f185e2039c00f484fa2de061c20c839120361b0e3618ae915a2054c5a3484d882a3b8a425cfbd0552443241bc62b11010e4641b83911be1211e5dd85e31b5520de1c88836907f09848b9483797a60fdc6dd46e983621ba241ac46d122a247459b88450b7520ce1f78aca90631834864480b8fc22db21f2c36307c90bc6178801e8fc3178c56b47d588da4c123e8c5670ba11f362f385e31c690bc617880ce8f97011c11147b18ace4b223d6c44513911b360d786cc8dd3136437447a38e6a467a398cc050bc63942390c63b2d9e4b2c2e346e98b9a1f0c75180ff25651b8e1fb85e30da1046e31f8489230208f40da811a8d9b069400f46c78bf6007c04e95228d77102cb0a436b86d61f8235cc12d11991ade5fd85e31c8d1a6672a88191cb11a5eb2d8e528d1720a488e455b86c60a3ca9644a58c6a19ac94695192afe156c19a84a503111a1624491d08d03007427345c38b86389233bd22d037d19c6b2d829689471cccab1911d08c6083429e86430a6e48b48fd86b9031a12bc25193ae8cdf388c40f8e548cd3067c331c86f001d18de3228463041a05f4a0695a90e610e86231820d074118560a494608bdf1cec39580248b8b03e4a63458b9cae525c700445f85de162a11bc44d043903d6301865c80bb114c8d3401b81ea117c02e916b003608da2e1cded0fca4a4400045b9898614ea07ac45f01e9168e2cc84c78c8a56a426345a1a71a1904a7c861c8b171db43d190148b07130c02c457f828a47ca003c4c10a6d0016002800680070014001400f800a003a276c005106112e600288348957531429c44a982a605546ea44a78a6e1874259948e894b18e4774817b037218241aa84dd0a95005e22f80168947173c066442b88d248aa211d1b91cd24a6407282450cdd0ffe1f88f4087774c8c3d44361890a0d8406593e08743192416743798f7e11748d58139059d0a5e30390c884d71cd4321820f233a50bc29b922d0d7247ec07c818d0532132c26d93ae83b709ac1d041bb88f21fac104917b12aa0eec45c413d86c6101c1ee40fd88723eca045c7c3031e272a01bc47b080a202a002c08b1562001453a81db006e56441a48a3e811700dc4b481da800b00144f2863703b500de00289e4801b02b409840098c7a15843fd84350c39001607e80051312129415c40058d0204f400480050892108a004c13d08d6108a002c13d052e108c07e859b0b4618ac0dd857f0d02188433b84a5001200143388669094e00348b38f7909723b6c4418eff1e06171443c8001043a086c0ee87cb1286252c8f1893d10a251c41bc8ef31e221aeca0c85cf09d2022c736400d827a0a5c21185d301fa168c31586810c42081c25584a70952063c006803707ce0ffc0fe814d043621dc45e8e61267e3c0a01bc5a30c5615fc3408621040e12ac25384a9092a230c8bd88bd04663c0c07f85c303b620242a7400d827a0a5c21180fd0b36168c315857f0d02188410384ab0952000400684951186231445e8879006e086a006c1bb0cee0034004867103ae0ee439087ca806f129477f8001031e04f414b842301fa166c2d1857f0d0218840a68037136e03442e985a30d9a26240fd80a1015e531429e442394ea20940ed429781fa166c2d1862b0afe1a043108297094a129c34c86512202245c43c821b1e123bfc78185b50b72144c2d88f1728323bcc211860d0b363c5c01b8efb094e3c0c0dd800d0012072ca6b8e6d0856067c1d583bd1dee4d8c8e38417271a29ea215c4a71e0606ec33b867110e221bc4a4884d0fa23a941d583bd053a4d8c77b4037801219c41dc94a110e600da211c6810b4618842bf8651122e21e410d821d001219a421194a1271251c2210c5fb283104f62d1857f0d02188409e8f1b0d3104f62bf84a7216603f426c813c87ff1b342d1413d8d02168c310862b095212ac10383ff0c2a21fc4228889117603f42cd857f0cee0024b038421089e086c2158a9508d612548b381dd05fe10b41b9813c8857166c0dd85a30856178434b8a9a885706ec543830914c910862d18a210bc228620edc1bb157503f62d181db01fa1b8a1ffc57f1e3503f60ed85a30c5606ec2bf86810c42081c25584a915422aec2ee89ab094610840a681790436293c43b887922f622f44628ee70856297c118823307fe063c07f84ed14ea12541fa8a032bd228fc1a48343156228ac07e85799042093a276c57f094a20943bb858f1ec5128e0dd8abb0d02) (ReplayFast.packedGroup 6 0x27c8b7958085531f840fb8026807718f490c803a816b02d4b03429f9e924ec41e685cc84c72dec40c8b76836b0e3c83540b5802601a405a87e71e92114c31d92bb08f655acb6593b1079a0f1c2e8861b2c4a3e048fc93db21f102de85b82ab210102d60098069016e158458c80b5092e0bc426c8f1f0be64b241e8841b20b2255c39d8385249d02d62b0863b036a17cc9648263109602d2131d10f17ce1b5ca2941b58e1a02f488740b78fce205c0098647101602dc0da860d053e1494131429f8026205c3f380b70c8e202c0da860d004e4a849b841b5a1061f84154829f0e1a3e940da906c816f2c4430f80b685e31c3405e802684c748fc0dad63d00e24f9205ac855016902de58b8b0716365aec055c74322a9027e5878b17160e2c6c02cc5531e65004eb03806908a6534c05b80ab00d2114c02c8497013e004a02cc453093210dc21c848108fe1cfc88491df0fa1004e03480ab016e45bc274829d092e105c2088059002658ec5cc937109b23c7c944945926061f8a02cc0690822105c8b7863f047a06d409c80f904c6130c90d818700b102de03480b708a6534a05bc0ab00d2114c05b807105e2126423f888085e345bc034841708224d1caa78850816f02ac0348453016e01ec39f95ff05e2488a05bc0ab0dc202ac8b7806905f6105c20888510ac218ec3f4820f020639ac77a831b173256f42e893031e1d02ae9f2806908a6534c05591c7277902ae034845329a60c8403484530c76126421c961701561f747e180b681570c8431d86b101561542190c06908a6105c208916f10a21fa422081031dea3aac38e832106262cf416a897890671f5cb0947e38d86000480f9013121e40623d2c6ad0e0902de91d80b68f1747dc7a3841a8edf301440c8c008b9733e440c8cfa8b93179c6d145c78e2e1b543c5876e85e311fc419427d85e253fc17784532c2a585c31d827c85e324eca7f82ef0c761714b0a8857050a0bc21f0c28f07c1051e23e873f05de172479a84530886051c2e584d90b8d172639f91b501f2114c1778313222a11f410882fd125204fc3b5893b052653ea0a3c4430fd23cd430681468b8f18ec2e4812523ae17443d2928f0b8e40522e4c63b252a24ec3b59633268a17422e3d1d7287217420a3c63b0b8e172c3d281470fc613842e448a7ac7a48fa44fc5e31bf922765d185e31a69137e26f86d70b99226626c85fb0a5e47843578891a48a4dc2444c77921711f4694d80790fa21c0478f9371233a4c043e048818e7e488a3eec09b10ae0bc21f0c7df07c11b8631d86b10dc201ec05585488dc31ac43ee85490dc202aa42ac04b008e164a425c07300ee52ba05bc0b700ee212a358d1c70d61212e31d854d27e64c0c2e847dda3b20b4a358c2d30db20b8a169c2e30fba0b6a055c2e305b61ac4877409f813e02ac1698833253649ac18848338c7608f40da81388fcf209403446e990960afc37447e1a1820aac84147d180f601c417147a78e5a456c3bc91608e5b1dd43c0915c8dd30a9c7da45c78c76171c22145cb8f4e110a2e3c7a70b8e172c27191d68a0b18842f089c286330d6c0a9900a84d314442828fc480d348e4034425f8ece50ca105ce2f103238aa034cb5b00d2581a0dec63d2a3d046e22c831880d301a40de845922de082c12f8fb11dbe1e8c13480d10236448407391bf0dd2202c44c8cfe8dd35604328891710f25ac457643e38ebe1f9a13ec857027d097e829820b912201a20d5c0712c7901a60de80690356581c39b80cd233a07ae97685368357581c323882f037a467403485d322de56040e288890e5a019c270954d01fe3252034c069037a46743db87bd0c761f42034c20b0c8e06f412f882f219218ec1f181ab16f633fc58086e900d106aeab281ab0c7e4cbc1f181eb04fa33fc05481fa84bf082c0de863d0a5a097c034d0c90b360f8c67f84e909b242cc85f806911be23a42aa8349167d097e9b0919d0f7a22048ce873f0c7a0714396829309c217342a881af10a9082e0de825f04163ec44058f07233a1ef43db863b04d603340c6867726e24d1a105c1bd04be191c105882e84bf0dc417d90c92d2a202c3f08591097e097ca98420b837a0bec44e90c924325a5440587e1106613a425f829d04c2429c1059078913b06f4323919d0f7a22043db873f0c7a22240e282050e5a4dc414984e12aee2e642a84833883a426458588331631226e073809c82db05b4a9548819012220212fc39d214e097c83c4891912206f244cd32f0d8d225e236846719a9225636c85cc9127063447648918eda0b7c3de919c8d23191c348488b98ee17846404889a33a07143de8f2f11031cb4162487f83be0b7a43ecddb27e22f2a439c4ed10a51cf631e873c90e3188430f8c6c90df38746e495d118e51d366f4874d1ca1219e7058c6b2ba236f23eec6b10e091bd67e8804b20f512be2f985610dea473a0dec4af037a18ec39a84610ffa1eec3da87d1853206342708548895f06f431d873710ce1f7426c937127ca1d7c3a8875708c250bc8ce8537253612bc02d80790fa11f760de87370fb9219e13581bc90bb2db4ae88aec8fa755ac20c839121311d36ae88c908d9745ec4aa923520aa5412268cce30bc62e4a0dec1bd09a2216a2f7c5f50c760f8a268c63b0e8e191c41784d10bde10641c88ef90fd117be230863b254e))) (q (ReplayFast.packedGroup 6 0x215c0868113055a007c29e853915ce0154394805712fa0b1496a88150fde5a5a4e3c63d0a9e152c42b911309c60ab429e8ae7058e0b142b38e891f8d27163db89bd03be47d49e9828f00cd270e21a95a9058e1ce4262c4c50a6d1bb6a0686410a9e444c3b386ed058e00b4b0795a8937f12442e649bd8dda4f4c09649b58c820464ac749b39c0a3b9c72945cd8b9a378a4d6c7290e7204b24d5c2ad0a7926a639c824e92231fe43fd86b302ed1e4ea06879312211c9e31d80f1041a1c9c48d49a78e720a4a4d2c04f05c9095e2418256809f118ca73804e85e73b8417987b71359268e0578f6a933f10f41b394088b7b07e42de820293373e1c72e4999a31e322a4cbd53b2ad2233638d802911990dde645846322d646bc7548376932b27dc24a4975821202b44c381f88ba31c6c41087ed005a1cbc4ba808884bf208412f85d0932718140ff49918226007a4c7c7ef1eb524a61ad83e92c6d03f621e80fc8ec71184177919f09163db449487690ec60a4a0edc36308c21f6c096806703b526363fe879313130bcc8f245cdac6a34ea164c5cd05921fea4c3c16502ea007a4c0c40f2bd125f63b081c5058e0b143a7497990220714a5649778bf6562a4bac12d124525c66f1815d1c9109261238249117120ee3e48bd2801f20ec0074967a60215b21c2c967070a2f7a4b3c349068a2ea24b1c1132a7d255e1c4854e92a72dfc1fa8b8292970fbc5e94949876621da4a3c0ff2755038e41080e28ee70fa43b94945869e2b124a1c0b1264924fe3be90ca8a0f44e48a885071fa9241629886d90a510ed61da8be08823568c208923483c70fb40f18ea09157208438d845f0eab19e43aa47938f6a1eec11047558eaa0b321bdc5dd0c5211cc3e4837b0c2227d235cc62111dd17ae0e192bc86f72cec0cb8904855f21143ea4245915632420f1c15303c503a61c884192079038e38d875d0d721cbca92879280bf10a41bd810901c617ac02f843101d20abc122814a927b095413c90629277189c9c3493986922dda49accab0696327a495ccb7069e328a493c34f182d24961a48c4092430d0c621491f88d2199a48ccee71be11cee22881c301260d8c202849b2b5519c63238670895312a462d815718f50a2e1b18487080e3a7403387db051647d2125c73b0fde092a102c9230409092e395824b1223248c110490f85ea110a486cd0d06863412485c60720852426358866681bb46bc06e829a874710f421983a2852f488414b4017890a005a482c7c929a9240659d8b5491ff1f244fa48f9a52237c247ac113013204c246cc11311b122ce17788b3056123be23c93d091d32cec66948e788ea4f42471c5530ca9075e23583fe839f1124310862b08d6075c32886d1039e440245dc95522f628e4ae988bb2a81238640f8c008ea71d4c3f648df84ca0b9246dc0b1026d236604c813491ab019cad648d382b2053c00147598eb2533a403cd851032360a170c28305c1110e241927a87931d64403425785064f644bf4053841a118c241836308860bd4990828f051a0a4c033805304ae1cbc1e4472d869e30da0ebc44911a61cb4acb887703ae4b72469d16908921cb40ee95968417191c1059259103e397a467c34f1959232e61a834f18b9231e41081bc917b011405d48bb92aa45ec2418f8516c628e417b87c3051e019c3a78089052522de08c95e68963107c84c83f989620fe495f48b59942095465643e382320f8a459c735237522ae40c8c8c914f09e412a90e89137276c57648979b6e20646dc4881831a1e5a43ec4770fd6516a434c9a7219121565d885e31aed214626c87f69097339c2f38b9a8b9317245dd47cd8f9a2fac2f08bf2900f1be43cc47f78c763ffa33fc0671eb90f46b3c83d0839f073c33f47e787e23f6a229c75108a516ee23685ba8ee711c43b943d388ba0f4a396c62127cd01a69808068853f0a7c95646f18f061cb218cc44d0631131e10784c68d3b175498f41a5834a1bc2191c6d306450c3634e830c876b12441da43d788f60f5a2a0c59b0a811a1e40e86868fc711ac44b47a388c21e8a3f0c01316e517a628b85e8861f01c418740199cca00623eec483250d1f462358f788f9711ac89a42b188b20ac23a3c7430bc651d2370c4610e6a1ff235dc44918ed1ac6234846d08d632ea344c46908da2d022f9c3b312291746410871b08bd15c617191c70a5d158647e8a048aa3188422486d085570fc415541d192b2074224bc479092d114e3ab8452892f136431d917b12aa08cc11880ff031e40cc9f98741100e174222fc45d00ce1fe2229c02d0f1a558a208c13b00050f469c08be8878f21a4007438f903a36e218fc31f11710e161a18bae8643207c6db431b8bc63202178cea110f90aae22495ce855311743de87f684fb03444c141eb83d615c2029c2570445013e13a8053009e088a0f5c0450f95051e31d87e9293101a695182c8802701a400994b100d2004c13e806900260bbc32381eb0f661014208845f0d12051a0f5c06900260bbc8d486bb002601a432387e703d6051c8d441eba396004a05ad68916ad004e009960b00d1027e45380268027581c05a863b0e8e18ec05a8013013e13642fd873f233a4dc49ae88570a7a226c297409f816a004c034845319fe027c7fa92ba813f1f9c8ce873f0026027c38680b50552443c0f59686813f) (q (ReplayFast.packedGroup 6 0x3f22179cfd52d0613e47e54299a8563f4a144c0a50132007a074d4c901d107f60fe81f9015e1812116c735107e02b420a82f312c908ae1ad94be842f1cd410b86e10f76042210bc7b50dc1042614c818d2a0503f6002939481d3360410b93c51c4e03a410b8733278a03f40e581091ec210c422e905b102e4164236951d1916294c7244109842e4f1471380fd042e03a422e94570f561ccc82c81092a3a55ac6458e49045a394a084c43101fa072c10b80e908ba416c40b873320b24f1411581091c9233dc4f58877129222ec6da4109845603a410b8109191508ae218846d01fa085c074845d28ae1eac3999059045633dc7248e5302aa188c933422d93d60554311930e81fb03f46c0422b81d21174b358c8a81fb03f410b80e908ba51041158bfe81fb085c9e28e270b122ffc2e08cf701fa10c4227872501d2085c22e94570f6e1ef482d88170e66036c9e9879505261bec36d8f69045903f610b80e90e66416420481b1051203f41a18da681fb085c074840903620a24227843108ba416c40b873320b2188c07e89ee85131174a2b87b70f7a1ccc06d83e127a60a4a07ec1b108120d8c997846d015a464407e88772d62086c068814d0a760e7c21081fe81fb45ec07e803d246a0a2407f82ad019e007a2e0c431042e03a422e905b102e33dc2e095b716c6257444389b28b8310c410b80e908ba416c40b83431b6a04f44f4458981d226645ff4431842e03a422e94411cb908d641589c084575934b2885c0837b2334372833882cf07e4056959e8213059cab1872f02121f5c3a741678f7a1edc084410f92b2220c1154109831a550c06e40e99b02378c10b93c51c4e03a42e881672bee06f410b87330dba04242f789ef276a1bfc1a5818f102e346c4b18d3d252634da084c733015a592ca9b8109021e03b404787ed046a3ddc0fd843128ae162429b45d19c4e059cafb80e9037a538410b87330af21c9464586ff102e33dc72e82570bde56da2bcc7330af1059e074964d042e06f42e8844b01d21c6c7138cf71b6a3974318873302ce1bfc4df88170fa208b40c7828d029626aa37fc7f50f2e1eec3da80da86ef042cab94167815a103c14192432b0e0b6c4d586ff002209d20a5c36902ce052a0dec217278a06f46f14257a8aa00820dece27037a0d0c8e58db4837b389c0de82572bee547410b8c8b1c0a392472e89710c4650948cd87ab0e6657ba0dece270e36085c41082572a3a0ddc7028cf71c9236d40de96531ca50dde0748c4d06ee0d2c615425784ae378a3a9c483015a103c1419587076e20cc37f80da84af03a438d825710be36d212bc71b2a3a085c3a98e271cba322c67b8e491b6a25c4318862325f221dc12b89e88ea7038c6da471b8686389a233c63b07ab215c15640e9842e4f146c08de31c4e03a41ea8755042e2ffc1fb844b08321c6c702846706b61c9408a8c8b040e054c1a589970fd6218c69d88c50e661d643a98494932f266c39247ed8e6626aa38dcbff07ee061c63e8ecb1c0a119c1ad8c8b215e392236ec8210e3625bc90e86dd0fd9218e22588ad29ee218a074c75507aa03a47b084191df22ffc3f4818718fa406a1eacd8107aa27a47134725868636d22bbc46328810f566f182170eaa10642bb89cf07aa2ffc4cb89e3102e54eca7187bb0f6a1c9401286fb2a69278e225857713c50f5646380e987aa070c0744997932e27c440b953b0f5639747138cf71c9238140ab92d32b8e55424f8c44b13c739747138cf7134238124cbc4631042265a2bbc577012217023aac21713f2278a2e8c8210e361d542e849e393c6389a4f7c34b068634224f1c9e31b0227a61a58d3a84af11e48bd8955246a568c07f818f2a8a482c12b4753902e1d4c3cb49e3842e22dc4e7c9cf1c4d278608b8238939f36d41a18d80842f085c72d49639a220d6c68d42f9823218ec4f04217842e276c17c45c192c63972244c489022a083c32182410b82185210bc2171b01258e3f295b700010df609b89630559085e10b89e905f2115ca8989ee842f360467b82f906fa085c4f189f113ee53945ff8e0519164b4c441888710f225744f58e492442205c99d89cf1ca52806058813086fb0be44f8821717fe27dc702837d102e4e8c4f7437da5a6221c4ae95091b69085e4f882f913c639745ff8de329ca112c7028c8b25a60df40a9888310f2085a4fbc9e31cb927c617c89e313d23974a9389ef869a34ea4f4c3451b69085e180821693cf1c9c11449e38c1e0be23eec7dd080e26b44e296c085f3278c713402380460be40e0457f841a118c07882290c82246c29c861d243615fa4f2c2ff1171278e72d834f1b01081682c87bf281a26b410249e1a1f2276630e89d78ace07a24eac9cd05b3045c321854f00d2152a0dbc117138d047e08a8a370c8609042a781b70366152c1569421023e14e426182d893a75b0414987bd0ed20a924e8c485022e190c11c854f036e06cc2a582ad00d214f24e7c11921f21a543a095051c95273622e9442939310241b189c52d8256b44d687dc938b117424587bd1389170630e85c10a951856321820f022e08e430e861527e51e4e4d681770fe61e4a4bec13b02b6000a43fc857102b18ec87c854b00d2138c4d542df85be1ca439c887f058a1edc3a742dfad823c7414987bd0ed20b7a334c1510cd1015622e863d138e) (ReplayFast.packedGroup 6 0x45a4b58813b2942056c061866285f7188430f8c488557113c54a80d3043600e433442299b6e2cfc1148d9883b7076c9f5422984521cfc07991fd06a2342a14bc47903890a2e02a8281802655d2114c34f1a9100de01b8d8683bb118c4f3416b8072000a035c16b297100de0358037278a183c44b4037818a01ac01b8bba838b25ac0b5d4692b5d00de59f94e519723144310816b1b7223bc6d880370b92552c42340378c565a243288d8f006e24520b5c1c5061205aa0e2cb3f1972191ca728451104a244c18492210ff61cec3039061032a064c6c689ad139505fe07f83d713960f6c3eb933f2a9a4a8c38c8aaa80d703140e2806b231a01ac6cc8bbb06ae08a2035c06b06423662035d4c908ba191c0bf882f11f627343fc88470e721ca43db80670d7e3c6433890c90b36138430690b326b213a42d984cf0586387c82488e50002422c03588a1077a0a020bfc1dd02fe36645dd82299972073c62841dd83ba08a44958239039e2ee4130c34f174908e6619834f189d08a66588bb31b2608a4315856084532ecc6a18d9313d6311a0eec45d041a03c4114817b02d201543208539123623d400f810d0a9617a409841c5818a07148c68239233a1edc3de86470fc2077400982970e6a04240668537031a02f4291879484b312fc2c895590f72022429b423988ba515c3db87bd0c8e510447d8733047204bc1b18b0d080e50bc0c685372b7225b43ca423988ba515c3de87b7285e18ec44941c5aaea48e40e2422184c20a7417d86f30e7e181c861906d0d460964447892d0e461c4438982930516431436f81c31012520c85541c5818a55d437986470fc207740098297105e181c563916f0e7e430c0e287831b2e32dc0e78c4e838b195448e88450c823c1c8b7873f233a17144c490c30f7a1edc0e2861d04424314b0f877520462ee46cb82ab189d07762ee8bba818b0774062823913b6366211cc0c5167d05ae2ee8db0825f36c43f280011b721f246c740c5818a276c41f405f80be14740b5812f047103160628b4a933337a440c8de4907f03140ee8dc6818b031424689f3107e03144cc899b88263a1a4ccc1dd16b5265e48b869c93072084910483f818a591c41f49759ab227ac6f5483f818a183c062883f12d255d24b6c703099520562ee8be088534c245f340c583ba031440a89db085238ba3a2ce230bb63842214c4292ca21d1240ac0c503ba20545ad49638a822d520c1c5c50305217e2ea8c80902b11fc8d247458fca23e400040c583ba03143a289db01b231c23a2c1dd018a2bb41978ae509461a968b795748a67448c64640c5818a191c4ed845d041e045c321840113a90de61078643098a1eba062c0c504fb205c22e905b04c503160ee881512c603142998b7312c60de43108a59122e21e413e844f04362b640aa8b6e84fb258c1bc8a59122e21e45978ad916de09f4a63453392c60de432186210f7e2dcc52c891710f214cc227821b16ba053423f9157199d14ce3df919d1b090de61bc965a818b190c3108207041e1fac314847710be25b4b2d861d2972151c328855d0e8a1d0c48b900110f223c44ba87c51c9a30040aa89832a7215ec06286a5226614ca4bac7e11af525b642f84770c421efc8ce91dd29721d0c6c1485f88ee18a4310896d2cb6217a4b6c4770c420de4a5c874316ed0de6321820f0c3a15942e9837892c7083c47ec7e9002623f46c2834516f123f6009862108ee23f442a94b90e862caa47ec4770c521884227880b297219443a1891716d65bbc56a485f8ca252e448b874310f22dac4f58ad4902b085442f47258bba17545f941dd92c607746c346158baa37620eec72503420772178d64b18410b3e068921a83bb0774b23872483bb07744b187252a3a317a0eec96303ba20746f441dd88d22054224862112c61c9408b86430a9e1d0416781dd1796378449d88fd05e10b3e08b86430a9e083c26282cf13a210bc30a41dd889218840ee94b9178617545e248158e4a18fc08b854b10ae138c3f6881491f7117447d44c58eae56a40c6808909890aae0aa82ab1b1510a624283632ace10240d4896d085225d24b1c7252c8e258a4c8c5e111c525c62f388e2924b0d0c49245b9855a16e24b1c9630e4925968918e07167632124b1c9630922191c4ea496388ba515c10781170c8619da200c67728ad04be983812e8343594408b8643277606840d3854b055a153c2009420891f1754a5c41dd8c4218a4a5c8f251412077424747258e4a2cfa47dc7bf2442515c417483f802620fa45dc5d51b551c963928b4a8eb337941a78d568e4b1c943ac886384d624e23acc4912aea083c321918f0eb11c96392916f0946218a392c4910c8e217c43180130e49218e248957490bf190c107826b0eb120fe32387258c86083c39f919d04d61c944e69275261920ce6bb85e11add1d6622e905b285e515c06686770eab0114957474f8c42187c64047258c86117410787bf244241643f4940d2b52515c41787292a8e0884667471b990255ec63b46ff8c8e597430590c88c631f2459d88fb133909460798737236209421e2c631033a1f241e245d19ee23eca2e0c0f102651626165814b055913fe2fa890689f341aca77918288630d6c13c8ee7033a53f2210d4cd132204ba14cc26905310f8600a8011039109a61f082690a0d0f8627f850b0a1a)))) (q (q (ReplayFast.packedGroup 6 0x303c9f18cd8851738649728e1c840b337466c828b19c1008e01180550b36191c105882f073d008e062843f00aa0aac39187c708ba081423a86470f8e0e1450b917b122a1774243845d0b36181c3dc8f0712a21f5c40b87fb135a1ca4011880e8faf239c98d892510e11f1e2cd81c30f72488440b838511ce18844928c708f73166c323965b0c0e410c0ca83848e47031419082aa8d33329c66c89eb181d10fe06c95748587053423a86270b36239c0ca8611102628d41f387c327d63fe48fa419999f2207c66f405585860154a6487e080ab03141558055016a33cc3918199102e454c34c41999afa395420984750c56114421f862116e6066432886531d0e154c0b396a91e6e38ea0b3c44f0c4218ac104874322461a34801895906b2063c43c8aa502cd1c8e06282ab00aa02d467987230e93183c34c473ba9ca2dca391c43f0c421c8c6bd91dd0156183c6bf4723887e188431587231c6e2fdc3289689122a380423d8363080a183c7d98e588e47188432384e31cb2448c05589590d2e5974388c879059e2a52271c825073d10fe5b994e5190d0e7e9108670816b02d4161d3c500a902d602a80b5073e0b0a164c5e11c7d066648b8879122a45ec2278a95043603440cc42c385562ddc0098345165902d602a843f016a4f1415580c509c60b0c40b92208587138c31d881708a2191c2e4950f0ff2215c089810d0e721ca43db8067055a007c270853926b2130c1618e1f0c1a0b2489892d68deb1dbc2f1873110323932271c309057211d427184998c561cc424c83d085731fa410885c90e220ae2271d4e5096a03fc2e444b588ea18ac11995af110e188430f895d1906542463f40b580aa0aac9e280b484fb022429e40b5816a0c2413e40b5816a05fe82c96ad0fd102d618484750c8e202c5b6861f2b5e02d407f93e50c1a3c1c47e8aec816b0c2431d885723721bbc271820d08ea18acad78651220224540c78fff02fe02d224cc4b527c902d605a8ad8887f015406286f51602104c9978451073e270424c8439019a028404a801f055a53321cfc41308a24cbc2e48113021a0ab400f89870a72028402b81f904060e7c21f85b28deb015415580c50de909662e9966f04b2212a37ad3c50dea2c0238cc0ab19f51c5631e82b905ae215c388c4b302260ab429c46f58dea1c44a648caa8e231bd418485cb29ca18ec2e4885702260434156801f0a7a47b439f966f181232bc31080aa8deb0d1467c46638c56194448a83b3153d0156331805516e6191c22e91790e660f5ca2b87bd0f6e50bc0668537031a17a454944aba77e03c4255466f9ca21784720466380aa06fe31d845d22f21ccca17853728ae033442b80510f6e06fc03880cb003d134626885e10bce2e522b8c45d22f21ccca17853728ae033407980ed230e02c4649437d815a0df2114c5fb045114b6310861f18250a2e30f80aa80ab0154337828b0415015602a8e55055601541a48e228a47245c43c84cf824e5ac2140c5d32cca59a4997822989b202bc9f285290226043411440558a460aac14080d90c8e15c433187110ba618ec2e48055099e044c086882f139a215c156801f0e5214e422f84c309c20d0c37a8d6c8973072c0cf886d0972296c2968ab48e23191c2e4805501fe23ecaa986698c42187c63f466388ba0aac23a862b0c8e198c2e9863b0b92015426780ff0226043441789cd10ae08cc156801f0ff21ca4443853900ce257426184e10686448c37a8d708cc7191c2e4805501fe23ec3a795528b9318ec4e3887e8ae30aac291828101b2191c63885710ba6015447d89cd2cca59a49b884d9015e171c29745718c4211d4ad780ff0c76015443f4561815e2262291c0c505560a0428ed4c90641133e02a91c8871f18eca88432186420d241a18caa864333741a28ca685030a045b942ab806e361a116c065055506660a6819881171884235862b122a245c8bd8879011508a6261801e819321ccae1408ba2ce08cc8b4897d2d6100de01b80c5019232e40458235133608a46d8812f0baa409c6d542299336225c6dc8b3f0ba6104c997917f1b5617846d1925102ea1364363810d271d022e9e2822d0452463c4cd8db118a236e499d862108f227d46c7808b2201097e9b687fc845308a4116c81722a6225a114d18f22fe0bec31584130ca224548bd899b1b7211e44fa95a30f86063c3fb89cb238e363c59b933c8333104c22882310466063c07f81f902ce0254050843d019e3e22064c037018a08a40648cb9033208b440b9221117636c2116cdb10baa36ac4c190271b724cec6c7419984be36641c7825f22fe18ac2e98dab1b7217846d18b3f231e02bc62881991b1e10240d881ff029a45a424b88768333463c62880af1b56187c6dc8a3b0d620eac0b588c31f7e0c841f78d49045a342a0b5c62b22f62cdc8b38233136e466c0cc816a86433efc1a583e71a161c0c2b840c9845203141908cb90192205c9108d991b6236ac235881d1b7222ac6c78407833a46dca0d40c9806e191c6cc8db10192187cada88fb1b550326235862b04121dc4aa99101033a363c45590271b7236ac3f589f52972157c3e3900101921c543a488a912650f5e4c188fa877b510447d43218452031465c862b0b3600dc8bf825f147636646d58db908d6187c40e89f50ca2554c880891700ca21e48c78c510aa2) (q (ReplayFast.packedGroup 6 0x9ee63186fd1ab1077e4ba8c6282db1c4c5fc407b8fbe47d201fc03f102e101c1b880230c8e01ec12682210416066422e92210ff605fc394845f05be1da430390c5059a1dec0e19043032a064c700407b902e4884b2d82df0de900fe01f816d0dfe01ec1b8802303be1a541e841df86e2008c01f816d0dfe01ec3238695106105b601f807b06e2008c067824d03be09ec2e9816d12860a1a0b6c56502d90a1e42a96650696227213dc03f00f642fc27490c904f602c4292851b0a42433c85990a70f0e1b144b990792d1a14da13dc37100464c9403d42198c42557410c4271819e0a2409881110b06007a01fc07b06e2008c323803f28fa06064da882e807f00fc1b8802300f6033c20386470646070c66681df2cba0602067c2f5021603840674181936a06020efc289026a04dc08882ac8303070c66688fb0fca114423e91770f664164a06928b0e3a1ca4012810304e206041c382f5003e04440ef8291026a1b5416e80991a72182c19642718f7e070c66682712436182c2cc832d1fc6398c6be830120d909c682c83d3055a04444cf41df82221f5a01fc371004601ec4da803f01b3596c203966f0e6211e424c403f8c8e01ec203837100460c8c3038f07050e51f4417845d02fe26f406c87dd007d03661b1848308ba4c84221828f06561f3c15286170cfd00fe22e817f137a0d8c24183ab01b20c741b883e52106024c138921f20da408c1d3803f0fde1edc86181df0d4609ec7d2853d02560ce213dc06105463cfc13d428780f60c8c1b88023136a101c0e186470c0e0dc4011882f0fca45dc000832d1a7235f41a6858a850b0b8c172828505fa1c7c171801f1f123d5c143932117ea15ac33f432380f60dc401189b50c8e01ec1b88023105e11f48bb947d02fe0be408c844125d604d216ed23f28e6009a159c11927c905fe33c867b134d01ee03d845d281a0dc4011817f05ba01ec82c871d02060dc401185bf02fd093623e96d682ff01ec126864711f651f40bf8b7305371774389424d8c8e01ec82c872911f61144a0687bf080e0dc4011947d049a2dcc3f281c32516333419680250c1612fc0f484db276e152409f86170b2d09360bf807b86e2008c03d824d2cb60a6c1e8424d86e2008c03d86470c821db49c682b305be1f749e986071e8a3c1c126854885670dc4011807b05664e343b686410c1e4f4c20e89ad13a50ace03d840706e2008c32387b305be138c3038b730386410c578819515a50a6e3b6937083573ac414d407b8c8e01ec417880b219218342748371004606ac1d58671063a0acc977937121660ccc191908a8567191c417880b219217b430641ab8c8e01ec417837100460c74864860d09d206ac14e82b30ed61d94845476b8c8e01ec417867106e2008c19993708ecb4bbc1ec90b28567191c3b2860c8357191c03d882f2192183420e90990ed62c6415f82b31f5e06ac83c476b8c8e1d9603d882f0bdb4f94338407ba8fa01ec5b984070386596c3238607065b410c2f68712813f10a4887407b8c8e20241b88023080e1ecca3e9177013e0ccc7a6936300f618ec9b888571da5027e1b8802322ee2024196809f26e20f4204fc64726e20494306870d013e43048628779162d0cb61b88023065a45dc3d9847d08a21dac3b282930e3a1ce4081878b03d12026a3e8371004645dc404833926c65532404c3710046114440487fd0e3a1ce4081863b13b120261b880230f7a1edc0f447d7a91a0ce41488bf48b2f06042cb47c7ab96245a3dcc4f722991c8e284909e8e3f028c46f4719970e1a1c5ed47138b361f9400087019076301215bc2b7216d1bee22e873328ae1ef43db80db27a61e5437d82928dfb113c310821a8d431bf4380802489c70d8c4e295ac866f10f41b381df066d0c6e18d8b8a897b117439994570f7a1edc06d93d306721e5436d80668913047c244440786e2472c01142c38d421c4c25e871e8047008c16184070c1e4f143b74407804651f406280550586101c5cd8bd326763012203c0550b36138c01144058226043415691ed003d0b0e16188170046114480280c500aa166c0e18023058610140ca88170bba191c910890a880b4f1430785ca8587015401182ab018a0b0a1cfc6410c390b0e2ee8451073e11d450b88e7110e2574203847b080a0b0ca6587bf0c3e18849e2860f21ba14cc6414407873e166c0e193c5080e48844128ee908ea285c443895d11ce18842cd89651921101e23a8a17110e2574473861f032a17742cd86470c0e41844128e4d25ca39421cfd47d073e334c1bd8cfa873f10949e2860f0bba33b430f81098e3233e2011c055055603140118109073e11a43918817103a166c5cd8c05115648845e9965b080e2fc2391c39f0212015415580c517361c8c3dc864711f51ee62cd965b08d22fc4602861f0b6d1c8e02a80231306166c2b8c8210ce10e7e5f081098046015415580c5231a1174a2b87330f561ef43df87b70ae245bc084874f11cd0426084839e8ae31174a2b87bf0e4615c4473861f068635da2b8c45d28ae1efc391857115e91c8e66f88e7087f187c70d402380463004155802306922f82110c8e117c1008e01180550b360aac06286470bba45bc3799607233a472411088170f560e7c47386210c3e21c4613835118fd0e7e296893b122e21e4478839f068e301c9fa8c9c873f) (ReplayFast.packedGroup 6 0x1ccc25e80cf022216e400f416988f218840b495ae848f02a4ada803f29fe38ba054c28101520e320b5cc8912ee31e2069c62108d605ac12381ba81530a0416f828101a6117401f834f16ee0e1c2e985d50592397c72a82651c0e0d8c2048483036202a41498271850e53d2132c03f265e02bc556862108d6111c18e816b10ee230c54a96c32b2e03440a683e707de07fc13880cf04ca34fa1c3c62108d6111c31586510da224541f38e5f106a574c7034281866e034c1c38395007e0a045b643958c4218ac18e803f0ca2245448b917b10f22a54b6180d529fe38745338410870f034c1c3803f072a0a06a7f8280872b174c3238b7b209a56140bf84d926e2275c39043878c4218ac328891710f25b0c0a88a9501aa24548bd80d3063a00fca7f8e2f14e20cc2069c0d3070e0e361a78c8c870f034c19bc03f29fe31c2069c33701a60b7e1a78e4c81a70cdc06985d5069e0b7a069c46b089e1884315803f0ca2554c3689101122a245c1a7834b01fe01941f3917b10f22a54b6180d101aa034c0a6815116ee0e1c77382df85be39521c3c18f0ffe191c1c389c91a3a02b45008992870f166c25c4337807e53fc310862b066e194416f967e866f24548bd803f29fe0b7c71189c91231003e3158651122e245410491012b5e5b7c45c8065001d0a06140967e84cb099436641fb8c7607442a584d91c2507de2e9966907fa38ba054c283274d027e01f809f08ba0724054817920b21efcb4683a52d020e9c0fb843706ca1664975804b027d02a604f803f0c8e463c0fd8cff015241320fdc03f013e11740e491cb063a5604580862b0ca2245c43c8b6d15da26145968b550dfa2a54238815102b607ea198d5a3000648d2196c85f190d09ce1398d7c8657296434e8c3c83930d8c20481c884e717546bb40a9a65e02a409f93e483f7440400195ae83930a4cacf409f807e027c2098b5b039218ac01f918f013e0f9c23582730ba62cb422384950fa223140c7887903f605348b48aec84e711ac315855115ba0d2c56d41c9a3962c020d7cdeb1be6187c47c89ba82eb37c499d8e2e82cb06743e8409fa39600fc1398201040605940ba8b1908ba0a4c0e481af013e4ccc33c86db1eb24b0a171d4ff007d0b76b54966d0baa4cec6fe429386c64e94153898683930724149807f085109ce01f864705ba09cc58c94ff105e3ebc15f909884e700fc8e582e3091611743b6938d065609cc19c833b0dca10f417b88d48657122c0fc85bd23b60f847a2833729e90c8e7738d1e85c70b7401f864709060d8c9d2845d204e0a9c4c383af0f6e07e40d8860509d246941b1803f274a0a9c4c394f5005e518c7778483063a072c32382fd08861f3c35f828f27ae1f6c4178faf2132491c84542dd819a45e2153c213121d0a4e961910f00fe07249998015269d0a1e2fd80a903fd06ae30f869d0abe4eb201fc03f06e2008c0d5825985de10ea0efc0012082169c85441ab807e004c1b8802303be0cc401f864703561bccb2d8f0683bf00fc3238371004603643f0871309163db400981ab0de6596c78385a083571bcc30340d9807e03641b8802302370bbc39f811b0ec5036601f845906e2008c17784070c8e0364a51801305de1cdc8b9845928ae1bcc4598395073a181c2f540d9807e0dc4011864705de47248ce873f10721eca029c7250d6d00fe01f918d007e191c0d5803f06e2008c8d180d9007e463401f864700a606ae22e93c50779014e029803f080e0dc4011845d278a5104a2b817f0f6e036c9e9806704b20a945f081df21c20d5c1c6839716e606aca6e871283bf191c30386bf080e0dc4011831d03be0a1c147908308d62e2c310855122020a9c913428783861f94389904300022fec5e683b90e3109660df803e83bf101c5cd4053807e463420382871dd2077c02985dd007e0dc401182592cb62154315846b088e0ffc44f873d09310a1e0ef805305ba00fc7a58647080e178c2ee83710046096431581cf08d60ffc6338c8719021cf447d425984b233ca0efc2dd00a6178c01f864707ae386a03dcc6703be04f4617405385c6014c0e7803f06e2008c03d82871dd205ec30f95b51ca10a1eada8c9083bf319c648873d190d01ee02982e305ba00fc1b8802300f63ba40ef861f1aee111c4d08dfd027a0d2c8a241df86e2008c01f82e300a605eeaa9816981fe12f203dc64700f60f5c3a7407b839e5a24633813d185e0d2c621405385ba00fc02995b51c5d014e17182dd007e014c774843f02d1014e16e80530c4231c2029c2e32d1223bc17182dd007e0dc401181df041a116c77490e102d2187c6f58e1528ae05fc029848306c61edc1cb807b0f9d05a687081691dd205ec23c87ff06e2008c88095af13ea063c07f87c32b1a007c14981bf050d0a4e241828d07c9077e3ff82dd0c8e23ec17184790c560b7401f8371004621c43998651220252e44fa8917031e1d043e1887927a6077c2ad829285c70b8c87081691dd205ec22d803f06e2008ca2b817f0f6e036c9e980671d621392171c2e3080e33ec01f83712346008a171c2dd080e191c3ff88fb0c5214b4328891710f21a6460c93f519d90b769e2803e859b11e42388bd4854b189c7dd89b516e50a8e0a686fc8523154c32942878c8e00ac1438ded1bd637cc30f88ee850f298cb4488870c3e257470a8b3b1c39))) (q (ReplayFast.packedGroup 6 0x3e2c062423198e20604633410982120684596420388961fac236902f0b7504260d08b7b021206845768203040e068459d895910fa472c59f4203a3122d520fec5db16cd07a60338c5e8393176c71f41ab8cd606840d58b6c837f0d0c6d541ab834206ac5da8b5b0342472c066c0cd167d06ae0d08b730d3a245c43c80670991008623687eb0892081c48a8917123a255443c8845228e087401083b113c9066e234846d18a5060659d91710f5905fe0858c9082f71acc0a3417982ba256443c88f1291215ec06884b30a71059e1a18347183904f64928238825b1b54169410b8f92319a084d1cb0189022e648808b18cd02a61088565073d022e0ce8630801f11d4880819b2b5e04043f5800f0a8d019e01f808b144602a4310810b06e2019c0628c188153022c3df810b06e200fc0bc806700aa031405485d30bb6166425f8ce6815302a41b8810b00ce031401b81090686337a054c371021602a2084c37100ce0314085808b006e5114212810882230e6c5bb410b86e2019c01b808b00aa04b409e810b02ce0d0c01f859b0221059e1b8806700aa04f408585db007e022c79b8d6e827b0dc401f808b144604b403380370c422484638410b86e200fc0458a23025a409c033803708ea15bc02a86270b36072cad786512202040448a8917033a45ec43c813d0686318c13d8a9501aa042a09ec03f0116288c813813d186d04b601f808b08262d8421b96ca819b0d0c596408b86e2019c06280cd011600fc8c78c18819b0dc4033808b007e463c0668037025a0d0c638412d811600fc8c78c42819b0dc4033803708ea11740458055007e463c11a899b019a534c3a7837100aa00dc23a80cd0b360cb425a80ff2202063c4e583db129e50f2066c59b065a1d3c880819d18cd022e1b88067018a022c01b80cd0686337c1b8806700aa166c062808b2cda188401b803f046a266c084408b86e2019c01b80550b3605ec096808b068659fa045c37100ce015409685d5007e05fc204817b08ba022c2cd8037046a266c72681672d5104b60bd837100ce188402a8a59122e21e454a80d1285e04b2007c7c5001d04b622e8371007e05fc204817b0c42019c02a8a59122e21e4b61814d075e1eac1b194630c8e166c045803708ea44040c78181152a03441a1891512aa56bc07f81ab090e04b20d5c28b0a7212cc0d541af815638aa0bfc17b06e2019c02a859b018a00dc01f817f05ba17544cd83431c3505fe0bd837100ce00dc23a808b0c4201542cd803f0c8e56bc52c910101fe245c0c7819d10f22a54b61834301a205340c081af0c8205fc2a585390b9e04c20c0c41303f905ee1b88067006e11d40458621042a01542cd803f04e60cacad7891701fe21e409e817b115608d46b296b10b6e0d1c0688131015a24320bdc371007e019c02a859b04e604f401b84750c4244040c7817b1aca0d246c1417b88120d8c22e8f9713960f6c4cd94d30dca263c12f413d86e2019c02a803708ea1884880819d1ab5022e1b88067018a2c040bd808b115618841b8806700aa166c01b813d1646198a0bdc37100ce03145808067027a55d2096c3df222604b209ec37100ce00fc045840906c6015423d860f0b36191c8268a59122a3ecc5bd408b86e2019c02a80c5006e022c58040cd86e202a603380c51959022e23a8b550c42166c323819d209a4402033c03f00ce409c054808b07c604f2054c067007e022c09e80a9019a02b420a845d244241644c18b610f1a1e4439787e5086e0ddc1424169869e0d2c616413d807e019c04594ff0c8e060491041119e6e1d12085c2330462019409d816110ca13b452a819d14d5033620a83630506490c9d29639003e042c17a897e815300fc8bf8066813f17bc3a2408b80ce1efc01f8179013e10541d48b61241e0e8c21b836706ca099c0f4813f067501ee10181f90ba65a6a033c03f231e472c0338cad00ce01ec139806700f620cc1598b2c80f7019c621862b0c42194403d8067063a35dc513808a80f7019c1718d6480cf01ec09e80cd239601ec29680a900ce472c01f966d265e2c0439984bd022226aa033d1cb2346117401f873302fe515c3db80db27a6019c0df8fbb0ca205a448b836308124e9414982a71dde0a3c43c868f152a47a4ae24169807e53fc3f185510df6597a09ed1cb1831033606691cb00f60d3c67c40cda39601ec054c2e319bd01ee054813d02d20cb4445885f08ba00fc066807b18ce0a741b18409052606c413840cd8756033437d809e819b00fc44580af0ebe0f8c066949482d304f464080a9027a0cdc23584470c56117430f917d2aa61b4448a80ff07ce06f464888352ba6319a09ec17b02d202a422e81c91ca209946fe813d069634d2132c0a902f611740e48e51267606fc72241c98eba2084a9e88cd0dae1e620bdc16901520c740bd82470ba617542f082810392380c09e834b1a710726143844f08ba00fc132840903621d4c14981c903fd099601f932f04ca37da143c09f027a2d52140c7eb08d6113c3108209063a034c43b88c3152a565c17f84bd01fe3a8c91a83b128b9091e3f5846b089e188431582090ca2245cb6f808a82f700fc22e817b0baa091cb54866f05022dea123c821118e23341e4838a82f718840bd41bd8eba20840de953c82d3091c054803f29fe05a4b34967f16b600fc140d32f04cb) (q (ReplayFast.packedGroup 6 0x245c010917b049221e48b3822d046505960338de8820b1124310846b0c56154488086510686091c1a583e7031e245c1558879043605340ff80ad023a3452076c3e902c9038e4aa806504121fac40288030d92038c45c810503760d7c99c40e385d60bb443040c798861d3c640862b01da194c32881e90ee211ac0e5869d0bc2155447589311282031c46183430f5a038c6488143110e257440288030d9219d20a1c46b0c56459c1438232818f18ac07686510bc21dc4329855511d621ac34e81e9088e11ac0e5917b22ce08cc0c78065018e0ba4082804102d5041610487eb037622e41ae819e818f01943b8855511d624c442c844703960a1c0828143018e06ec3a540ed922a45ec8b38343031e03b20a1c9552a0a314408e8c9081db07a42238067122a247413388452b2e0d2c3d683e702ce02b4648813103fe0384076964f003e050c62883dd18cd069e0d4800f034e06ac14082a5059235d41698d79138e09ca169c4490c420b4c43b821d06a203440068d0085a711ac315917b12aa459c8a388050b4a1d0487c8d728593112431095d110ee21e48bd8955118a245c8b395970f5a063c1fa8d830c56194c1a4877d2a0a0b244da8d48859334146ae89811a950a9600781a9034e0a040d581cb054a0b241a789b505a50b260e581a9034e003c0d58281054a0d3c72782c905a70d0c6d442c995221124310846b0c560c7416488c3118a45ec43c91670466086c469821c8593565c1a587ad07ce34cc6fd82a787ba10f44bf42a58c4211ac31595d10baa178443b887922f6231448b8343069e459c11987ad050e194a149cd3f2bd2381a143c0650aaa23ac005c85910d6002a140c1ab00ce0a046a885d50bc2354c9f28d4e8503019c140834f1bad0a060d5834f0bc217540338dcf27ca37720d5c4490c4211ac3158551220219441f3818f122e21e49e5821a834f06a40d3838d187a17542f08c3f27ca30ea0d3c293034d06a60848067054206a402081ab050233ec1438ca9054a0d0c65942a5ab2a18ecb36428788da18a4ae885d510ee2554402874121f233ca0d4c10900820a1c0d442a18212233c67c41ab982617542f081aa8503330c2ea85e1198a4f9466041bd864224aa0d5cc1127ca3052093c92118a10476a9784330379003e0078041023a21c400785d30212191c66f862b0ca2245c43c81ab054208dc068812705010a862e9862b0ca2245c43c80670c8e353454a80d1136a0a06320854b0b923a5c29c41ab823a31c2093c9b5001d047600785d3023a049c02081aa84cf247442287ad0686038e63380e318a106ae235862b05261884aa986512202245c032887922d25ac4ae88159029e030c16f8a1d0191049e007811d0082042429685d304f60a0452c86510caa06ac0938cac835733ac67485530bf6338a093d5d110f223143d68343024e334cafa8cb8824f0a9465a411d8ba60474315826700ce30d41a582f082470d3c6f2411d8212019c664400f8ba604240338123023a21c4aa48651122a245c43c886f001e31c43c28236801f25548bd887100ce32fc6df8c571a9a2914a8292352b461bf454a844f0e8204ec0ad800321f20ba46e081bb001d04762e981ab050e18ac09385d303560a1c3a7846b0c56111403386510da2245448b891d07d221e44228c910b6e319c08e8c50850f0424296827b19f62bec140c91710f25744676427b821230620d5c5d3021206a431581ab04cf188413d41ab88d618ac0338c59186a318430f917d088e20d42db86d104ce24520d4c067181614b46528ccb15f611b41a18021035652e2091c1230ba604240338281050e21c4aa48651122a245c8bd887910de06a43f5820908f231c422695d125f208dc1248e190072053c0558330850f174c143862b0542049e3108651122e21e409342a18ba60a4e3a7816988d618ac22291010da2063c1f483f502d10a1e2e981090a5a0a1467d846d24ee52e434383210f861d043be83e707d232dc66883ad12690a164938c088503019c6e385d30212069c31082710c5609ee291865084e3019c6638203869e32920d3c0671195048e2e980670caa245c43c8203024621c40d395d1046e03440068d5f1a42095427c41a780ce592c61c962f2a0e3092091c5d30caa245c43c81230c42049e0938236824711142e98655123a2114091959707ea0f9c48a917b22ce063c3d68167034e31441a183b31889069eaf48c6682cf30c40b389b91845048e2e98655123a211448b81090a5a069cb2581228407174c0338655122e21e4101887118ae35340938a948407174c32a891710f2042410182710c42133a138c46b0c56195448a806718b230d4630861f088e0d0c368883504cf0aac1f395d318a9080e32a8067181614b46528ccb068600844ee81ab86960aac65e87412a8a325a0d4cc0f2ba233620b4c13d02d226043968e0682d305a460e41a790f2081cae8823725f232a41018cee824730241a58c06823b1114acb83e72ba61d32084c1ab041e1fa410781090c8a06acad4839f098e019c08e92f30c02048c1388f2f16264eba08ed30d04f63cbc150820f073e1594ac8848d0c8a06a40d3854f04ce04743f8808f0b4509ee10786452b52131c138c2c70e7214da133c68306de3ce2132c7330db9042608481a10356083c12fc7e916e5042608494e1035508e6abe8e10846b) (ReplayFast.packedGroup 6 0x3245978b1f16560d240b28b1d16420d440698b048193019c04f80c902ce55d41a5834f162e2d4c069c40f054d03261a78b78813f0d3c5a4408982120014580400d800a2bb2005c10916010016002804102120034aa480050016027c2f78d650112030e31087450ca2245c43c80d2813f31c4006c00500820014005800d013e030c0648089815e12fc300921b2af6568429480e10112158c0a140c98c42032407e894902031e14b5840fd86863612064c5ef02121ac46dc8db105560594310862b1b46363ca0885db122a1544a5c86cb07ce1d0430c803d01ae1532061c00d024d027e084800d004332e41a18cac801b0014005964b026a04cc04a858907c50016010813b000a002c04f86410e2a444c2a5854f0ece00343a2409f8ba604b404f4021801604ec010862b000a03243108651122a245c8bd887901fa2a5406180d10bde14f45738e211dce37bc39487931b2e06bc71640fd8c561884328891710f2019c5098d4d1a8608dc97c8475007256bc880810101f9030e010862b01921884328891710f2002c54a80d102d214f45738641018505a601080c902c2001471741618c56188432880ab01a904ee09d8021000a002c4da85d30c8e20bc2f7874502c202bc25f8531120a54943838981059628020b0c1750b85056e06a8290827726d40ad40d5922a45ecad1891710f2188422786fd152a035409d415b800a008406486210c56194448b8879122a0c74033816102b635320b0c91710f224548bd8621063a113c37e8a95007238bcad1813b827605420afc6170c36094a0adc44d046e4be40ac814f1ace05468bd820902471fac23c8249066103260028c708043042466f80058192360c00580050042032409181510ba61904889854b0a9e1d9c26b81c88247048c0a8c2d7068636ba091c5d30bb6048c096c0af097e486cabd852901c201a40af812c82470d0c6d040c980420014005834f0191033e1a48d48819303241a482d71a8d03262e985db019202bc25f85292436137407082ad0aca04b2064c3491a89030e2a782c70cb656a2032c44900c9008601080050016030c34a8e548187176c06785d31c7e02bc25f957b120a14a439c872902d604b2032c7d10b4a095a010c2a1000a002c0a8834f0d2a35f44da831d0ba6019c2ed8d571b0a05946ad8d6f015e12fc091921a800b002c002815b2b7615bc01086210279008631581cb2aa61f2c3288065122e21e41a7802102d245a4b58834902b2053c0618a070191056e00281090379003630084d6800b002c006800502b605820b5c563004905863108c8c82b700143108151869e310a0a1c601025b54ac26e808e824714a426e8588800b11ac315856f0ca2440448e818f108a001409184450f5a1b441f383f50525048e03381231aa900163158651123a211448b887908d644040c7955303960d3c01081690f5a0d448b496b102b2030cae18853000a28444c089ec8043019403388cb141a45a4b5880390276058406183c6801b0424006800f8c423062006c00b021233e40068109069e1df44da96bf195d00360078655001a245c43c810904f65ac41678ce6801b0424006855319f10036006800f8c4209ea006c655123a211448b887909d20424033800d136a09c4142844522d25ac4068853919fa41ac1ba85bb069e32ba006c10900ce331c65587ad0696334464f80ad081e0a0cac3812d0671002e005800d001e598470a802127ca382a010c4e92cd1003e006800b0042031c2ea804103ee388a006c00b0042031c3158871001e019c328891710f2050c6df8c6d1abe08dc068800d1a4258bc12a91410e66440a0a1c00b0042031c31588710ca2245c43c806718e257446a680d38f0a2a52063c10919bd0086010800b0212031c2e4967e818f21c466f8e1b0c56194448b887900ce31c4ae88dc68043002c43881090042031c66c8e19136a387423c80d31c164f94b3f411da2f62554082c5852b45034e2ed85531c2a519476740c78042002c08480670bc2175406389b501a64f9471140d390ce383443c81fa818f335c1598cda80430c7400588710212019c0108cdf0c56194448a891722f621e40698dbf14ce357c11b92f901aa053c06340d3801621c4033810919be18ac328891710f224548bd8021063a57446a68a450dfa2a540a8815b018f0cc44da886e804331c4005c00f0352069c063802101c604140e587711aee1124310846b0c5657440ae887710f225248cd917b01a6245c1fa916704661a741a980650016228a082cd772ba221e446289170f5a1a746c28d5b252e35f2071c0671aad00860638021023a04140a180e3037d059e1a1816481c7112431081cb01c621dc10e834b01a2003469a40e3889211ac315917b12aa459c40185a508d618ac8bd823322ce0c743b880e282cb11243d680d31185050e08280411ca10476224862108d618ac10480670aa2440432883e7031e245448b8879043608740a6837306ea0bfc0ff88b9015a43f4793410588921dc4235862b0396574443b887922f6231448b83430696459c11987ad0d3a038c0828db91b1e4a5c6d84105823a350445b8e088043031c0338dd90686019c08285d50bc2112431087710c56072c155811d02ca0084329814310ee0874068834b026202b40578d0e828711248bd80d3028500863f584490c4211ac3158209122a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec20b85611c9a0354184866e81ab188406a814b068a36720a5c5531e6636aa06ac6210c560c7406a834d0ca6154c694407b820a050c09f808b0ba60014743814b015e268c03d81b108f24fba0a5c00508ae4a147438143020a00ec09f808b0ba6019c337847900f602b4050814b08f6241c0a6818b0dfa0da47d9887680f71884315807b040205340c796670df9052e2e992ad0e1a53a445f8d34820b00ec64040d38ca63ccc06a403b811617840a1813f01a600140b0803b02963a1c08289a28297105c2b04105aba221dc8bd818f0362052cad193ee80770014069813f0286022c2f0816108ae019c646816519223a1c9e48825082e527ca3f803b0209059600284570c5608240b28417027505962259285134631440d8868d06b6319a0b0cc772ba221e418481d11c81052e31596672ba1050e0848ced000a115c13d8207027e034c04581090bc233e4673814b1d0e33ec31481428297112c1f3840d082e334c45a822a8287112c94289a3197206c4346835b19a504fe09f80d301160014084832d028639142ed8e330c1e174cb5482dd023a103443b82a324a1050e2f085d52ba238e443b80af22f6183cb54923501fe04d209fc08b021259b2096cc150baa304a069c067011604b46ec85e101a63742096c0670c2a377a088c13505a204da080c62b0f8e1942045c005278a022a070cc2f06823142045c00501160c2400294e50222019c096810101c23232080c111025a019c3a780e11922001408084572a2604ee1a68c2e825b044403381279bd237940b08c5e82230014a72808b000a0c24084800508ae022c088852d081a06c494289a319f633e465c84ad19cd04460338109000a3324225845719f6306467c8cd30c52081c1ad868d1972544c1a68ca081a718ec06440cd99f623a4679408b800a539400293c5000a115c033874f019a18ac069808b1d0e2094206841728fe194483c891504aa45ec1918d38820b319c61788a718a1022e3a780e1191a3244045840d250a04060558c5081c318ac3a78651122e21e43a695d102c23932045cc810116321a069c62b1bbe379462f865102c224546f4917b1d0e3b9c2068dba819b1d3c00284570212019c6648ced19e633e460c80cd19f6120474388250eee103420b826f293e334c65088b525e232e413c90e8819b157c0bc92e5167632e4a808cd2811f18a4047409d8baa3932010c40f05c10016002802116b5001600280211659001604e8021000a118ca2080c7869e2dda04ec005041a03843f480e1013a18ac2238021000a2dcc06380d31186565c1a78b7b07ce04041a58651228a041499d846b0c56459c119818f01fe2d54af480cc81a7008404e8b73000a03840b9846b0c56191c8bd895522ce08cc0c780ff024e240406982230dde03940888343167d049e0108b7a822305f423184e5051a0444417845328ae4db419f411188c6538c394825a818f111c0638914820b221c4ae890101120332080c11103f9038604e8021000a03840828101118645ec4aa81070d3e2dba083c62b22fa33fc24b8b7a820b24545bd87f70c7605c2080c62b088e565c1a783e706962db4033917d19fe2c645bb804f016656c2070c44716e603845b6869d018f24741a18845018d038648a869d16d9031e4aa959707ce2dec48095d3167d027e315917b12aa00f41198a0901ae251a04ec0210015023e23686d080430014b3584332a2e058cb1480f115c25334210809d09550016047809f0042001406380e11c5e01063ad804081c303fc3998621246a220c6b288791e622a52047c1010042001404780a9080a2d6a063c021018d023e04f800502021884010810901c22d6c2f780ff0232023c07e87452b5d038657c811901c104060108b5b00ce04240028021013e03fc6e3811919be18ac080887722f608cc23a8d988203574470d40fd88f211d46cd40e1864232c2047c10d0226101404784bf0c0215942c940cf840207e4300818a8193215c114409f98e2008604f80211659027e0648021013e1884315800501fe11ac119917b11863efc1f3888310f245a40a6807b2d6203441a7942f00ce55d48a58b49014e57443d6813f16d6034c5a940c982122c04010c09f000a008431580ff08d608cc441887922d2053431095530ba645ec4618fbf07ce59c444381190192033c07195d10f5a35dc6ad80d30fd9033e08c80cf1b05032631088792d62034423584491f7e45a41038067069e0d0c17f896106020aac1b9842d01921cccadd40c98a7633f479540218192042401040d38346052a064c1190009027e57680050232049a044d5050e820eda020c73310421e5a006c9591106245c0828650800b00340028b5a801b02240068621000a027c02080d3165e032408040d388d6188403380d306960d0c070816701fa2c34599840f019245a4b5895d1029a0c0459c807b09fe029c6788106819318ac43b887922f6255448b81d122ce451c064865081fb1d7caca854d067248a439985370a2a4f32070c041153e2c6c3af89ff2a8a2dcc3b98b5681a701045a6834b06862c24155875f13fe55145b9933b168503262d28b72813f0224006800500ce032404f8b1f165655d41a8833d271a2c1413b87c305060f04590409f800a003404480c9013e55d41a5834f067a4e3458b82770f860a0c1e08b52813f019c04f40c980ce) (q (ReplayFast.packedGroup 6 0x5744d48e4c82bb188431385d50abe57440ae887710f621e447b88f3122e16a42bd864f099a12cc2758e3f2a4a4cda0cfc17d0346207c323819f19f254746468db7102e3b9c441887922d20d1c0a68d3f0c8206a47269221049e37941e187c32b762034230872b0ece096a0d4c6411dce2214420819d2ca626746f287c308ba10544bc880c834f175497341a382fa191c06981a302fa547440b86471b3231c40cf81990c82069c23a8df1090e05dc40881a50f86371c4d486270b36386cb3f855f2ba221dc8bd88f7046616a407f84cd0a95069ea8e8c710c42189c2cd881708de3b9c441917b10f224540d392211b8e08dc068921b0e8a38442a9864e834f0674320859b102e386cb3f96532836371c3e1880d0ec21d9c22f41a588120d8c22e82a90f7a522a0d1c17d1c55067eb2380d283370fac0cd417da78a05f20cdc475086105f640b9179102e066c0be951d008220746488de90b36205c72896a925ce1eacafc417d82fa205c0cdc7330fea1ed43dd888081c30384717417daa3a166c40b87330fea1eacb3f8e1b18e2157c7e08dc682f300fc5e486470c0e596c0c38bf102ba408a0add64702e904f622283f7122e247445688450cce109c09e80f302b505d60b480c5088a0fdc0ba941f0bba01ec313819b0cce1b44464861f1182282c2a987af05b21d047928c832af631e20bad64700f605a4062941f191e4df4b248e0682d3049c07180c4824f591c093415b8e7e0c541bf919c824f0dc44ed807b0b36002c093407b8b36056c0bc807b02d201646f480f100f605a40ba805902fa187c6ec818b8e6624bcab1858f044505f602c88ef199105e69e2807b02d205d402c8179197e372435c8c5682f301ec0b4817500b2317c0e78cc882eb05a411a41739832239c628417187ee023a02fd66b085e545c078805e82d3166c0ad93c52a3a01eca0f816902d730644c58c7082d3324403d816706f21d3a0b3c5dd0c4e194448e82af18e101ee9e2800b007e2f242cd807b02b7002c2bc857080f7002c5f0800b007e166c323873329922ec40ad80f1125e558c027822323fe163cb2d807a82b7002c0b394c917621ccc0b48b8b0e26301431084450c4e166c0058b9b02b621dc48a95d1152a19445f880d11ebe59720b4c00b17c2002c5dd800b29920d0c5d84115822a17020b3c9690016592438941658baa02aa0adc11d2ba60f9c047414b80162e6a093c6472c9220bc20c83910e0244ba090c4870812076a087c40905610426916836c81fb1184488824b08c22632071c1a1091102ae40c80aa81c3166c47c403b8c8600ea00ec64300390366128962e81ab0f4497140d3841650a205ac46b01f902b62cd80b4813f044c1c7405983960362011c371004501561b88054806f0dc401b403d88d216da01dc17d07410076107864880175324002c005007a2cb2002c03b000a00f4033801d1ade002c002803d278a360a005c03b0bde00f46be80050c1e0164310800b0c56154c329891522f63b9c02c8621001618ac3298915000a3c14033803b003a00f46c28d5b08f2103404f4059807a001401d8225188500f601d80ad00160164310803d0c56001430784af2436034454a887710f2245c3288b73023a2dea056c067000a00ec01e801da78a007202cc0d500b202b40024059800a00ec01e8067003b115c11280e3082e007201ec03d16ce0354002860f001600f4069862116ee2dec02c862b0c422ddc0ad8b7a81a7001401e80ad80760894576403d801618ac00280e10c4200f420b80ad2a6e034cb25403d807a00140338121001600140e5806729d6103410491750c1e042412a91c11a3e342c43e810e8243344c8ba83410555038601e80052c4e0382084c457105658b2070c005007a00ec112917501c1034e06880ff152a21dc43c917b122e08bc328818f0241033e2e98268807b0014307810900790076a699285003900f6002800b0076019c22b94e9019e049c310870d0c5600f469f8d4101a634ba01ec255007a0d3471f403da0de1bac72f803d280a41aa01ec4791de2188431585d30bea194488089f51caa24540ce85a71c0e41a420680d70079049e11281271ba2176c2f78dde819f08946178225069a3232005c005278a002c0678109800a105c01d822500ce5b2c22b847b08fa00760a5801c819f033c002803b08ae038a067c06702120014664845729d21c346508ce7116a5b4c837401d815a0b9416d86db23b20074008807f019e5034382414b88ae503413a801506f9038e05786010117503425f95b2807700ec6bb808b00762cb2045c08b29ca0012045c03b0296038c0b38165089a574404588771066214413941678076052c071800502ca11340458273061236120b2c03b18850586226808a8297042401d8cac81ab4f14002403b807603545b640d38aa6034a06ac005278a03520a1c1a5040104fe412849e81ab00ec5bb8067000a00ec06a81092a3246bc5808b4b02c604fc0a184171d0e105c225862b04122dec59f868d06b20d6c3778b55035a11eca6041438076041a09fc0050076115ca898107869a2c62082c0e50d8d035601d80d5020a0014576844b0c8e022cae8904d10ee21e448b8309020d04160338b4a81ab00ec005408b8c3e0574080407b80f60c147f4407b9fda440a01dc005278a0014a72803b028604fc0458005020a) (ReplayFast.packedGroup 6 0xdc23a8371015a015400e800916de187c2ea9101031e06745ab817b8012019c00e8647233a47243db83db2d1e272a0aec20d0c764dc44bd953310ae1a6c06f86ef02f614fa07dc009242103b6106825e81432cfc5a5811b01da00243f0800516e603ec595844b05d2028430f9581183e2daa050c00915aa0284aa58c1f16ca2bac2f38153020102860048ad50fd611d4315820916d6178c502816112064554ad7803d122a2bac703874101fe0c9c5ac88510fee08344bd847b16ca1a6ca0b81eb0f4a1744050840b053d03ee0048b7308ea18ac757895d110e230411980ff01f6187cac0820d0fd200243f0800516e64f94b5388e316bd03ee315847500123abc4ae888704661d0c801818f0fc22dcc00e80ab0ba603ec12f86191ea252bc0348f0e81f7174c07f80090fc200145b983fd2d4d03b608d8b7700121d0c801819501f65604076916f068a2b1207dc0090c563abc4ae88c10d3a1d0c801819512b221e4799855302ba1cfc29e80d101f608dc38d411b803a2dea054c01d1b71010600480670fc2189c01f8b55033a44043e881fd07de213458c401d8082007405480090236019a0cdc46b001246b2054c01d136a066a04ec009174e073c61a401d803a002404e800b0046031466480090152068c04e800b004600240e7800b003a15fc62f41a3801202740058023003a2f2204ec09d003a048602c8b4a813b007404e82ab015203141a48afe813b007404e800900ce0014564409d803a02745a581992b01027639f87e10026007415580a908d200241a48de500461bcc04e9101031e2cc44c48120833700745a540a9803a183c00480a90016008c6e34199801245bc033417d801217540b041798c3e002434e855f0baa15f207bc0f706a9006e004801b000903b6004817c803b03b40cd80ed0c1e00744da94c9008256ea00ec179003a06641fb844501da068c24680090396191c4da811713c2056c4e3818f1c8a1a5c7ed8c86834705e40cc80ed003a53241a781a4833305e40768009003a072c3078c71089a507c0a98e230332066cb3241998c42183c0048101036e337a0bcd51d01db007430780ed03322d6c0d18178834b002462181cf195905e65bb826502f1068e00e860f01da2d6c0d187e10349069e2578c76834b0d3c59641a38012507c57641998c1e191c00e81cb01da0dc40c380a907ee2db40ab85e3034605e60048b01039e2bb2076c0ed0c6e002400e80ed01520834580898b04bd03b61b8801d0396118c106819922d50076004801d001653245d8860f17c20d0c4da8bba803b00240ae80ed003a05e20cfc3f51631061643c899681db00240bc80a902ba03b43f040fd801245bc0ae40ed8c4e11140048b0101da03f45aa4179801205e4009815c82f306145b98aed001205e4002919d0f56069c5b641858aee02a4004916f000a067a054c60f16b500768ce87b508c250342468645041e02a430e85c5003a0b1c367818501025b320d1d01b204651dc20c419f928a2b520cdc6410152066c20289c30a9d06660cc8b44833702a420286ec833305141cf417da2de00120b9c009283e39520aec00515ad034e3f08004817f0024a0f81728013034c05f800904c503ae43c823681a7002405f8647278a3e0a064c073038102fe40b81c7102e581c30780bf001255d205fc817220d028688b91110a123eda004c81702ba002405f80c901422664185863d1bbd02860648009102e0284a4280d30ede115ca72849b048a1fe40be844d0f52054c3d5835b07da46ca05fc24d00a902860508009102e02fa050c37102ba205c1f380c90142106c075903b243234e2075c00908ae205c069876f29ca581c12288070ff211343d4815304aa1eac1c140d38c1e0022050c0c901a6028481d83090011028640b80c92a3a002420680d3176a527c22b8371093e183c21c84650b9609140be889704f206640cd935b052a0284075802708061c320cdc17d06b61134310862b0412225c18880d1046e21dc8bd823325763bdc18f41998682201a0bece091032381a069c00902ba1d22064d3c500130574323800901a6032440e805b1cb10326004864701a60574711805ba85e027c23340098012207c02088172c0e26d4add40098012057440b817d1b8d002640b815d0082388c90c951d0012066402d82210c5637c463883bb242d016e0208009033218aca8e815d1c4618f47158c710bde032470d81a31c2100261b8881702ba388c4b787d9033600243fa942d00b614da0cdc7390e520b120bec1c700a905de08c89fe82bb205c323817d02ba05dca4f80d282ef3cec0aec17d2a3a05740bb8023033e09143b789990c42069440c819b1b7106960cf817d2a3a09140bb876f004626640ae86211b6e066eafd89db0b9505de0ae88172c7e067c40b815d02fa05dc4e0899882ef067c0bb88191b72205c0ae94851a8205f470489db0336172a0d1c5530a09067e307815c82ef205c0ae963f02ee05f470385411cbd05de0ae88172c7e205c0be815d13b61204a4292f11b6e205c240849d02fa3794489881709021274a42817d08ae51fc0bb8e07033634fa0bbcc9f195624f4668415daa3a05740bb881f18e2008c0be8627044220546e387892dc905de0be88172c0e56ea0aec17d0c8e034c0d1881f02fa547440b8c8d033e381c243864102ee20440d287c31bca))) (q (ReplayFast.packedGroup 6 0x2401b800b0046030c29680fb0296330c2f18155015608643c28cc6829711dc31480090f5248ac43b887912aa245c8918a0519d64f1466c40fb8a5a11dc3148c0b1826178c03280ab181e4f1460b40c38142014c0068009006e002c01180c31986187c2f180ab0336331a061c0f129ca03ec0ee80c281f7187c66c942f069233aa061c4770c52030c674806519b5030e23b8629003a002403d85dd040a02ac0328cea8143002401b800b001a2e6a02ac0090295014e02a800d80a6003415580090186028401b800d00a6030c0b28c51001200dc05a80c300a60034155801d29ca03c490d80fb1b2a367ca1789090bce3fc46d740fb8556002403d898b01f6365c2a98d9082cb11e40b281730c3e0bec0ee8da482e711e40b2862b001205cc0dd8c4f1892312c2f181c482e753940ee82ab1b4a01946ca4165855600249e8898b0c3e0beca728d928187003401b800900162eea029c037001a0024005801d177a0aaca648d4b0896014c629817b0c42054c6d98101016a36b2029c009001600745de82ab29ca07746cd898b1b6500f600e8e50801b00dc01e81ad00a600340b2800902e6073c004807b0c564f1439994c900b63584abd80c282e7002403d800b278a532402d8bad06862f6a0b2c037007a06b4029800d0012002c01181650012073c0058187001201ec0058647278a016c70a860721090596004807b0016016c5fc400d82ca05f400680090016008c15c8ddf00121ea443b89552a1205ca0bec00d0c42002400582b929922fdc5d691231e66154c4ac871117c90036310800911ce002c0118bc90012188400688790b36002c11b80d124365974310800911ce02ac60041658012002c0118165001218840058023003a05f40cf81d1013e18ec2e4887910ae03fc0868ea1055a007c25a85390bc6179c2618dca833f188425481c91baa067c6ee41c98c42002422687a9020221dc2f189552a12390a0bec0090016008c00e864702fa027c31d85c910ae03fc08682ad003e12d491a8539110e130c4ae950911ad05f65fb8bed178a448c42195d082cb0024310800b11ce05f45e38165178505f6004862111ce002c0be8bf080a706b401e803700a6002401b807b00b6076a029c1c900a60ae40edc01d1cb1014e004800b0046072402980090016007404f863b0b92215c07f810d055a007c25a853909861f32029c01d00123784723805302c107263108009001600744738c04835b00f401b81ad0377002403d805b190d06be02d8b86835b06b401e8037035e06ec01b81c7990e02d616b80b50fd106ee0dd9645110e257429941bb8012002c5c541af801211d400581af037606fc31d8009013e00742e4885701fe043415684b5003e14e42f185e7098631d20dfc009190a1d1c63d41bb8012002c5c494c9068a2e020d7c475001206bc4778195284619a20d7c00917122e143a1861f091d06b601e81ab803a324205ac211080900f601b803d031600dc01e80f129ca14e400e86470446163c417953a80cb111405a403d80ca00f401b419b86ae00da01ec357001253940058023007a066c0d581dd0c5600241a485f3140a390a0d5c009001607741a48bf68337539401e8009001607740cd419f8bc602aa0cdc6471c423854015819a807b0024005819f007a23bc4c581950c3e400c3a18dd6807b0024005800906922fbc30f85d50079067e2cd801d0012191c015819f11de591430f888712ba0a2a0cfcbdf17b2066e30f80aa80cb00dc0cd8065031703c40c54065801200dc0cd807b29ca002c011801d033e01940d6805b1bc1067e004807b003a016c712419b806e539410680090016008c00e819b033e06bc0d581bb0fd237820ddc037001203c4106801d1212232446081b78fd200740048e57243625c471d41af803a06963f48e24833f00dc004800b0046066c078801d034a06ac0d6819f1bc106b601b800901e218ac00e890911922304502819f1c8d06ae00480f1001600740cf8bfa834b03c4a72801d1c4a067e39382228337002407894e5001600740cf81a503562f2c6f3819b0aa6486c6e941ab8012002c00e81aa834b002407894e50c56002c00e8be30446239cb2281950bba0534308888522f621d4420891503c216ac32a921b09ee384a0cfc01d001206940d68ddb033e2f2a0d6c01d001206ae4c583491805069600e800917c638740cfc61f11cd04b6004812d11fe303201bc037160105ee155801d0012314ca0f8bbc81431ea4a0f887903a236c2006c62b00120032032c01d180900de59f817b014200dc032819f16e655f40d2811a835357c487c41a58012001423a95812d2a01aa0cfc17b001201940028475001256049e88ad680cb05ec050803700121f84b058fb1023618acac08aed16962d6c01e8065042e067a0d1c01d1c5d066602182c282f700dc05084632a321ccca2b858f0a6d02d600486e2815b0074310861f1905028601b93c50c8e02b400e80b50012560408d80a100ce00143618187101656bca5c902301fe1d0487c86068143046cac087e101422cfa056c037041a1cccab1819900121eac8b78005168a58eca8c814d015a2dcc31d8676815b05e45b640a188ea002482585272b5d015600e8cfa806f2c045bb80a10012019c379800906e202b402a80370c56068c99d8eaf0e86257480188c1031e1a740bd8b508347) (q (ReplayFast.packedGroup 6 0x21e4054c23701a21e8c05640a1803606aa047c01b2b02046c31480090ca2006c48b887910b901662368445003600340049277011e52e43e183e707ee254c3a083ac80a7006c5c5400f803a0024a0f800f17e500f6004800d13be001201dc2b31b95006ea8e801b0242028200dc00d01b202a40c580d30142036400680090076006c31483f7088a3c943a080a900b226c4027846328ae1ccc3b885dd0295006e00680d90036118c00e80a101b2515c3d58059001a26c402787330ee200f407685dd00a650343da80db029503b65b9811519e9014e00e800d00a63e2c67740d9aa3a02a410687e9001200ec5b980a1003a02a42ee8491027902a6a8e80a1023618a401d846d092203ea01ec03d0152062c076403d801a028405489b1001218ac01d83f7088a565c46488c1140a230c4aa846b2cc603fc0eb898b00b203b40788131007a03f42228df91ae6022406c96f31a6103b601d800901420034054898b01a7006c5b940a9803a0284004803b07ee1114acb88c312aa18ac06994db0f863c943a0800d08d6598c07f87d1031e124402c8647105e124405440d3814203b407880d3001200ec22283f72b2e2324460898b041a06da076c0d30012028401d898b01d903f6004803b0c5602841fb84451e4a1d04235866d2cc5034e00480a10c5600ec1fb84452b2e230c4aa846b2cc603fc3e8818f0922016400e800d0c8e20bc01e8f2529b61d043e180a9839612c484c95eb083100f601d8009014218ac1fb84452b2e23244608a05007900ee09293c50075006e106801a80770494050803b0bba1cec10687e9024a028401d94e50396202a01dc03b024a539407e80a1001a0024054823b01a62dcc9be8b54815300ec09294e5041a1fa45b98b0101fa0024050937d22de0494a72800d16ee2cb45aa9527020d00ee00691cb024a539407e80a100b200240548b7716da2d9c580861f0aa611e4477896b106e00ec39d40a9824a539407e8629014200245b68b010c3e2814477891510a21cea015c00d0c8e02a4015414b829654620adc5e70471052e2c6856f0cae41b48618199218904f6323882f10d10496a8e8b5a81fb547408d401b8ebe006a069c45508450316abd8be88187472c00640bf8e7e46d2055c54119a502a615989fc8143547407e401b8c7643e4092801a80b71cd437082ef2c22570201dc74101fe0572011c44502e1005e004800500161f82006c0a9278a030c050803b0152005c00680c5004602ac02d80be8187028401d8017001a0314004941f18a102a600680a913b600ec05080230c52005c062820f00122b7ca0f87a916e621e43f48917140a2ce2054c03b0142008c00b800d018a083c05487e9018602ae0048d95189611b405540c3818a0074004941f15be05d462340a98076005c17d801d0142003432180c5041e02a4069811705b218742ae80c30a6e36946ca8c4b0966178c2ab40d3803a002459a8adf0d1248aa054c01705f600340628009283e24ec56f813d188d00ee00680a1065e01d40118629002e03140048b350faa23244608a0500762ce2050c017001a00240508169167d028600b800d00120284005811701862eda050c0170012034c5634023802e02a200dc54910ae138430e86ef0ace09f200bc017278a005c00d802308ee18a400680c5001202840a587af06f21d04504895912ba257c43c88c1108a1ea450287d518d9052e0508017017e0032050c0a1002f006c0118477001a031400480170c421ea4915887712aa448c71589db16ed005e0068017065e226a00bc00d041e052c3f48017190e052c00b800d003a0024576817518e1005e00d800d041e00243f48023018a01d45b9937d2aea003403a801716a9052e00e8647105e006c0e5802308ee003406283710012052c0ad87d3037d056e00d8023001a031400e800915da059c0ba88708297006c01184770c520034062807501f72db430f806516b5006e00d800d13b62b5c00d800d13b6008c00480052312258c3f040bf8c86083c13595f12bda1002056c01d0d21006e00d80ad004611dc314800d018a002405f8445069203ec09387af0e822824792895907d221e40a581af06f257445f8414b97ee55ac5e840fb801a0d2456a826b221502fe0628009159a049c08b80c317b502b6004800b000a0034431800900162d6a007c009001d017e360805e8037003403a801b15ad02ae310922a8143128c006405382ae05e2011c00d0046276c08d4023803a008c00680c5041e002402980ab015a028405f891f118a21e43d487e9191102fe00e800d041e0692050c0c5003a0024a0f80a0815b560405f40ab80a600ec0064053803a008c00680c5041e002402980ab015a02fc07d87a902a621ec43c88f3118a247c70e8e250bc618fc02d82d9094d03ee00e800d1912045c061c05b0b9102fe00e800915de10ac5ae40ab801a01d4029801d00460034062800916ba2dbc5b984690cce1c2c46484a316d223044c88b7880a70074011800d018a0024313941f00a65474050c15b18e5014e00e8b5d16de11a401bc61f00c9008e00e8c050046003400481830009008e0048005001a0074323960704d620ba007c1852ba100360068cb9001a002401b800b0046332401b800d0156014c05a800f001a33cc05580bf014102ae029800d006e53940c5851c80a702840298629001a) (ReplayFast.packedGroup 6 0x18a40718cf300b252cc701400f8006001403580b5000a0024005801d02da0024002800b000659740068023278a00ac226806b001e00745fd825923ba115c2e9811f172e549c04594e917420464b79400f801a002400585d30b36176c02d800f2cba2e6c99d811d018a2f4c43b81190e524a0cb20854b09ae153a015c009000a002c001801b0636071c2ee8b8a800b0014001802b16e6202c2579694805700140328002800b00ac001801700460034004800505de004c00e87e5023600dc310873f2c2a46d402e80d1046e21dc4aa811d019900de00b801b003a05fc000402b807a008e011802b08da002401c800b006e000c1c8805500f61ccc02986211e6226da02ac0090072002c01b805480b700242ee8168805700ac01c4055872202b201cc01b0006008c01b803900aa1114314800907223c94056874100b61f840d48b7280b7007414d4055802e00240c08b54807300dc00180390722599402d80ac807300740048005002e004c0708574806f022402a80370012008c01c800d04b2002c001808f0e6602d4abd965c811f023c05a8621001211b4915800b175a0d3c5fb408f8012002c2cd91dd069e38da044c039000601ae004800b001a191cb2d82b301a9015601c802b800600ac02a80b52cad0156004800b102a02d45ed402b8012002c01540398072000c405806516e60154abe969480cb166c5cf405b82b62f8202ac0090c8e0074417885a8073000c00b8009000a003402d904a806f000c01b803900a701ac004800b00360c6a01cc0030bba014a01bc037002e2dcc001801b06362afc2f381a6806f000c00d85dd1716002400280030036003402d885e8047000c08d800900160284310844d004600dc3d4815310f622bc0d183f72456109c1c087ab003a5b1c39885911cb100de0048023001600745fd80090016007405a873080470024005800f803a17746024003806e188401c86290012194448b88790f52245422682070fd6000c00780230016003400e806508e60d6ca5c88b90e820b9c326805480cb2e440f7816c806f008c007803900060224004801d001a006c01b837b190e07bc60c4037981a07bc01b8c648073000c00780090046003400e80390c4201943d4887b10f222bc46289170ca2189404781e306321eb40c787ab0152115c12187fd1f761c7439c810305f102a600e824119c1023e0718cd480cb008c00180090016003400e8b9d024e07bc5fd40398036003400e8038806f05fc2ba4003800600dc3158209001a0c740048621089a04043288159029e245448b808f01d500de0118003001e014c004801b006e321c03280b50e9d00de9be8c668007003c011862b0012002c006831d003a00dc310844d020219440a98159029e245c4d782cd10f256bc8808003046d00de006800904b218ac104800b003600745c68c69188a0d6c1f6968914c611c40c9844b0c262214443842d0fa222c41738c73077e11f4a6c400f8012008c006831d001e18a401b82070c4211343288915122e21e411b92f902b2053c04787a9023e0152047d17b02450226004800b003600345be812703de2e1a035c01b038d016623c848322f625547c28803147210f422082f70f860a3c3e7802d124500de0068023023e008c007800d04b200dc9e280bf00360034a938c430276323201bc023001a047c02c8037011e003c00480230016006c006806b088a1f541fb88c312aa022405a8c14811311b4044841f132901ae00d80b518dd0166011808f0012006c006811f02d500de047800d0012008c005801b0c8e061c0548037017e07bc2548607204500de01b800d00464f14054801b04b2003ca93805900ca187c3348c3d069a309a032c479001201aa02ccc3f190a0d3461440378152023c00786290046006c0068059143631bc236803680b3023c0078065001e0024011800b003614b402c8c0e80cb18a400d8479190231c43a78064806f006c63d803718dd02a6011808f001a003c054811f017f006c60c40a9803600243a788ee80a70024029408f8012008c029c00b00a5003e05086210012008c006800f011e1ea443c89170ca202d4054408f811e008c050800f0012002c00e80b517f5023e01180a10012188452c891710f208dc06893c70019003e004800d089a1884005801d001e023c3d4815310f2040448b86510152286c67d40a9803a047c7dd408f8012002c00e8bf317f6058450d8b9c8073038c60d4023801202a431480390046023c06c86210ca2245c43c87a915ad023e0068009000a005c047862114b2245c43c823701a202fa047c01d0012001400987e5002e006c0858000804700e405486290012023c01186210ca2245c48e8879108a1ea456687ad1595008e0548039011e008a056c01d0012191c20c925c8047006c0049581157e008c572408f801a00240028017011e1884069408f8012005c00d8230807302a43148009011e0364310844d0ca2245c43c87a9046e4be401c814f0c5200243288915001a0c740a880c31581016e230805a811f0034004800513be00240028461011e003402dd19d015a50343da80db00b5036600d8aec8153023c00480a10c42113405480d901da054c080801d16e6553c58140a98c4200340048005002e296448b8879046e034405f800d0c4202a2076c01d15b1036600e8009283e2b62069ca59122e)))) (q (q (ReplayFast.packedGroup 6 0x2d9a00bd28d0c6a08348e8801709490286a79800c813b546c0064089801a0224a8d8e408113010467394c9016a35bc71c933b06860d3c6fb834b1b4638fc45b8d2e80830034020928d1c7e083c1bc93bb034216cc3044081832a064c68c404f801a1ffca6f804e80f71aec4d0407380e6020403d80891f99026e0519450809309b49608049026d02465bb809116b5014e6f2815300a5024640d8b7a811f2d6c1f88b5481171ce41cc4089810213d47ec408180e601ec28584f31f9d01ee287850d0f7101ce17996830a2213ec8a4404f809e38fa035c63326de132a034c51f0e19019e8228fa9039a409202dc05b1a4d01961fd83f31be10176a0b967c80b70fec1f88d1e80b30e9c1b1841c80ab53148c387fc80a737940ab8c7e80830034020834913b63842027c81b1c8101064ed803fac8e00fca439649025d00fe01f94870c6636aa01fc1a1290e2eec020803f00a601549dd818f2ad6521c9b7804f18a1015601f809100a7521c6d8404f8892368c6c785e50fcd00feb23859b0ade521c31c820f0ee227cc08b93bb085e00fc93a87fc8083521c6cc403f8c6a49bc034854e807b5b24a10926e80773b0c73581cd1db100e617e8441086a040c38e83131ea100de001800a805b1bc43d3877d0f0e458a015c1cb042a57f2001c00301d100a60018f22804b000c2ac402380062ffa010c0031cb5007604080730a5500268c78008803718e47624017866a40442178e690271004e03b84e6801f035ca0c4009800a2dcca558009001e00145b9951929c207cc0f2802b0d5a004c3c8801d2ac5004e356801b0045003e00494e1001e004ca9d9569223a1e92009c00f00121ab48d7800516e643bc00995630f2220bc38793610c7a481c47640138012003ca7086ad0fde55fc094400fa9c200243568463000a2dcc2fd800f2a7655a4a168028801f00145b985fb00121ab4007882f0f221be48b69563004a159c3cf92c8801f00145b985fb2a32538400486ad0c7a003c00981e709be037a009c00516e617ec0a1400f8bf650b43e082c50f610026a8c800903e207d4a70802d0d36000c0108e3c801345bc0278013001e002400b4013aa32004c0b191af01361bba009c00329c200b434d916f009e00145b98039040206c4afb82e5002600da01cc00516e645bc01694e10d36013c10689a5001e00dca0b8fb8806f000c9618d2c805300a43d887c0802f005c832402d800a2dcc2fd9519005a07c4b04402d800a2dcca8c81632afe04148d7402b8d5a54ec0028b73041a051a004c00300122ca2011c7a50e1e2252010c299019e1c8c2838503227d00763e085670f3e4eca00dc0b31121005e0018d631a4a370a009c299019e44ac284911a801f000c2e6400d800638f2002d18f000a002c007800b22de004c345800d0eb1004e6e3800d801a205c963800a801b002c002800d001f43740b1816f08fa20b4a24893729d9003600594df001a003c0058013000a1a145808b5512522dea009c00d001e002c002831d01c237c4717868529c20d6c3168b3b19be386cb1b83c512b606742af83eb108216bc2d685d707b1003e5bb916f235e0034027800f020e2cb2007c0050b36490c20786ef01364e945e7836b00410036a8d800a800b19ac00594df000900261a58b14800b0014004951b2a32058c231822729c20032004c0031b69001649c8005278a0014004800b21ba058c8dc82250ffe00362cd820d0019002e0018b74800b1a9434580048013002c00791b921ba058c112859b041a4f140068008801f1154240813e8017000c2cd820d08c6002c71494e1044e54640b1868b000638a4006c6350c3a259c476400b8006546c713400980063972002ce27000700348e58005000600fc00b8013001e002c05580090006019c01f810f0019002e3108003007e005c004800b00ce0034a7f84792676043c6f884490081004e00280090006019c01f800b0026005c00694ff0036003c00e8c0f021e3ec4236852d02590076004800300ce003401f80170016006c99d810f15c5003e004800300ce00fc00694ff0c8e00748e440058012000c033803f001a53fc323800b002e189c009801d0142188408791c90de61f943d196a900020344328832901c1000e0068023000a05dc00180090046001403d8dde800b008c00680e3000600e46638037000a00ac016800f0012008c0058003003600343238119016a0acc31d8cc3030e3304268854b02aa154c9779036805b003c001800d0012008c12c8ca5089e115c310800b0c8e33141bd931b197a245c43c86fd27e208740a68cc301a2503408c802c8073003c001803b001a002401182591aaa113c01c8037000a02d40e896ef1bad00ee01c80370046000c006803d0bc6179c05a803a807b001401c8009001e188414b40398012003c3108037000a23bc0018dde806f0024011800b00062f22016d6410a7a486c0af87290c1600b42ca402b80060024011800b001e00ac00680370072331c65f8259040500e600786210012008c0058003001a073c23c88ef1b8a370405a82b313fa071201bc0030012008c005801b001a2efc5e38b8f04b20d3c04e402b803a00246e48bcb039e332a011c0031695003e00d800318bd001600e8de90007008c0048005001a115c23e800300561134035800f283e1ea443b80b500125034006801d1cb2) (q (ReplayFast.packedGroup 6 0x4492005c0070a4a032c09685d3023a049c00380b102d204fc20f805f004a3934005802b191900967268e2b1bca055c67c927f2a3a00ac6424007823a04b409b80f1004a001c08e802d025a00d4a8c8d3f0032014c15f82b5027e532420f8049205900d6003811d003e04fc3c18088804b04740168019003e04b403080d10049001e09b8035003e00b4003809b01a31e0c7d1409b823a00640968025aa32014c7c74007804a026ca64800704e9028609a81870312051493180ef01d5018601a8136804b041414e8137004a00d608e812d01e1009609b80d1023a00b400c801f025a00940b58de52a3204fca648c8d1c9a0284311844d1b06087c1818382804b05b409a87830f02009483590bb01fa42dc01a91e70a8a0184031907e820b0a7409a811d005a006400f812d020a05240b6878320d603f401a854523d505b6a8c8052829305aca64814882d704d43c1906b01fa00d42a2806320690526aaf8d82820b1eacab181868197046c3cd4035806a124c44681048113107c02f909080f34084012c1d92121007e0128127023a05a40b580670112009409a816902d6019c03c813701963c3400f814902b505ae08e812d004a04dc078c0f1030d05a608e8168804b047405885250a4204fca64841f00be43f4893911f225a43c43c3802482d3052c00c40518a7a056c02884cb0cfa19e4340856c82cf01dc08a41658272041a0b1c56502b503b636c80ec82c31b540764037806e13849c2815f8aca1822064c1ed0c3a16cc0a491930ce60322023ce770c96011c04ec48503661dfa01bc07d0139009601290572b35005e00b8036805b00b401b40e181c200da0aed4f3006d00f601e803682b75ba401b41598ae600da07ac0f5006d054e1b0803682a30c9401b414fa4de00da0a6d36f006d052ea6f8036828f505401b4143a95600da0a0d51b006d04fe6c48036827b4a3401b413ba57200da09cc659006d04c62f88036825f17fc01b412d8bfa00da094c5f9006d049e2fb8036824b18d401b411d8c0600da08dc829006d043e31c8036820720b401b40e5904e00da047c661006d01ae32f80368047197401b40199802043c04780370c6a01ac29b853d003204ac32e80e524de14842ef401980d614f409a811900460062035c71d0206046c5738539026e00dc31a804b023a49bc089865d00d6148408a411d8dbe29fa08dc0370a6a0474092811b00ee039408a4125821e14d4092411d821e14d4085811d024b49940274123ab36234408241218ad60b1a02bc03701ca015a08ac037245e045429c811b02565084a0a4057806e18cc9b785390a7a015ca62411f8a42047628d811b806e14e4095926e822b00dc31a80c124de04ac1e7959301bd030601b863500ee17a40609592821f00dc087810b026e04cc1e781150d5e49a4b7441158a72043e01b922f021e04d408c8037026a044c96380e5055a0844b7485650c12147c28c8537064a208c2e3410f806e043c31a865d0cbe149400d410f806e04aca0a40198ee203cc00c40078e72001a02fc05f0769042e9178036820f4b1c01b40ed81da1c1207bc13701e63d3a02bc04b00ad039631a809f07a901d62af85d90aad000e59f80031b6d0156025805480af014409b402d905200b4399918b0f35006e07690ee801701d4005832f00ae002402b916f065e006c734822722d6039415e8b0c803708fc07b8639085e08f422d82230282006c29c405781e259ac02b86932a2e04dc2178eb1008e0aea00dd1f30b0e006a082c035056a0232056c0ad213904062da939281fb1dd485c40ad9f4602b485440fb9f3e02d484d40ed8d561abc29b40eb99fa54849c2804e80b3016420f40cd81c603347cf80c31f4d033605190a1018a0332074d06b21ca010c7e240db81b634e205fc0bf1f45038e0668fa2815702ac07190a1015242b2071c0c30166426a055d0a9213a02ac85b4023a9e6008a070c135026e01e415686350422588a00cc38500322eca06fc53915ce493409b4005800a2dca066d0b7019a427206dcd1f0f92350206cc537100214e206bcf4929023cf4027400d96ee003458c408d89d20232012c4e90049035627484ba81a713a426a40cf89d2134a006c6eb00190336284800c818b140c00640c38a02003205fc4fd001902d627b800c816713d400640ad89e20032055c4ef001902a6275800c8147143c006405f83960fe202bcae100bd00fe0958754800700fc001402da96e000a010c321037a32c200cc38504c1003e00c80571cca1af43738a7f001e04d4005400f80ae399400786350a26197200cc0190a6a015c7329589001e236c02b8e65001e150c289865d0015006602b80191cca003c28980210a861972010c5450f2a00b4010409da82e139a04bc0a3012e007a047c09d011d02866f283f71c5502763c38888805342548478ff700524242047c93f216d0226008801514620702032c6b52499016e02d806512962f8202dc05b1745021e0478ad680f7021c00640738a5e01cc006404f8a561e84006403da88e14f401e94148083467439f84610a7a14dc07c91fb00a900365b3809d1c820284708804f001a0224020859d1c7d01060208d6f01420d3c70840418142384400680411b460d24a528e3e80832d9c00680ef0082339c04e8e41014238440278119062e37dc03d933b17d252ac71c40418082) (ReplayFast.packedGroup 6 0xb0400e4007801604b400680b1004a006404c8007001d0066006800b21220eac2928001a152002c82082b7216e02dc036906b0d8a4f0425081df000242ec06993350f39001e00c800b0a4a02c4008802b005e001c20f95d5282500be848800b0a4a0e4c15b906a805700640058107014a04e403c80250162049c00ed4c9023634fc6819041069e00aa00cc10702720562006c00b001a007409381070272011c012809901620064096800e805b016c37b81c2803b009408880568033003400f800b003241aca09852515110066006801f003a006485b82c12121009e8e5802701ad006614e800b024e004429286e900fe3adcad391cb012500360058127003e00748548011001a14949028019003600b40178a7c805b004400581270032006c292801d005a00be09b802f2bb500b60058525240a3ed403786d30a3e3f1483580e9026e00b40b440198016149409b800b0e060b5414e8525240a3ed400880190016149428f80e920d601bc3698fc5005b04d41688f91005a2374067402d8d5246f48f18e9f01a900360058031001642a4006906b024e004400d8033020e148409c89f303860eac1e681b502b2107c84e9081216e0dc4021802d263100ce00f8fa2801b002c006803181620382006c00b003e00740068137020e029409c80c8801b004400581270036003200ec00b042608441448e7a801b002c400800702d204b495483071cc60074006800f801e4082017c3071e9d007e00f808501c2410200fc01f005e074c848402f804a023c0088019010a01cc3c78150803f021400f82b520d65144005802f025a007c15a906b010a00940e68034805f007c15a906b053a021407b8072803f021400f802f21ca00c4019803700e60b549ff930901e63f7201bc085001604b401ac01120420e4c050402582d2002a00fc0850016007c0b480110016006403987031745007e0ea90b5010a04dc0e690a92042002c031808d1092478c00f80070a6a20f484e812320d5007e0058371072e0e4c835830d04ba1aa4353915f0a3e44ea007cd3502ae055468980dd185d002e008810b001e00940058097042201740ad400b804a042c00f812504260434005854e804b007c09a807d026e042c0088013006e0ab200fc01f002a00e200fc01f01560094083804b0089003e01a870d001e00fc0838049009704acb684049806a1c34022c1070f22007c29d403f801e009600f8024801f042c007801f0b6200fa01cc01f015500d60858039001e007c00880ab006a16c41e793848073033400fc125008a007c01c861c803f00440858581003d011608580450262059c0298134808b042c008801e808338b464785571c9d00fe29c815b013e0844156403d8156001430481650b0218747808f0b01663c1201cc0510025009e087807880370f2c030841c801f0014024400d853a049400d8027266200342898022801b004400d8027001e0494011829d007200343049419129a505a01cc077007d009e00d8125053a14e40138077008a00f428d8022804f009c007829d01b23e62013c29d0a6e006c09286d90d564f74011401b853a054400880270a6e167c00d4027853a041c0a8810b004e1e3c03440278216053c14e80110072003c0134039801a0c3c032853c8037053c29c830f009d003e14e801b0106003c009c21103220ab401c400f824a008c14e801b001e3d2428994170025003e092806b02060a7400d86e70a6e022c14e81250036020c0208023000a003429b871d096e056c20f81b9009a01ac007922d0fe60162020c29d00360104998829d0082006c37385370d564f740854041853a003c961801b010600fc29c80450022042c28d80ba807f145c025803d802202ea007c01b001e036200dc14f201e054200ac16102a100460858005823a00140a5816101da0542002c01b023a00140978129002a033409280111e0a028c735401b823a001409781291e16005402f80cc800b07b400240139a0e053c19981508013052c04d4005807e05740048107023a04bc09480050036004c02585e900ca50640a781511ef600f403894591149006e08e812900360222009c11d01560474094803f020e004c03b942100aa029c9a1815d001204e40a3853900824aba02ac077023a00fca1880b8807f042c057809502520452002d3bb1fd6043c11e842f028603d4002809d007e042c09780550a710276087820f008303d4020409b804a03b4066405f824a0042026c1452c3e49e4026853880bb15a40af40518226053a00ac14f02a2005485b80bf2399009601280ac807b01c429e803d01ce1c2494d401580be02d405190ac8023014430e94c5002a004402e4089824a255c0a8407b80ee059c9b5853880f3121404e823c80c311fc0e1405780f23e8a024c609001b0124097812d00ae04b40978049017a00347cf80610e1a3e9c06180e280c304bc0968049017a00347358f9f025e04c40968fa3004a030c7d38389028e0404262405780ae2b5a006c10702360124096800d0b0204b43868f0b02b5017e7d380b31f41015e03d8b1880930594024854b00a710141088162809304b40978035080a084401b4035826a04cc03b88bc804b009407d402da30a0c32015cd23032a3262012c0c501523e8200fc0570c11002e03b94172841001e08e801f000e02c4292800b027e107c02f87810f06))) (q (ReplayFast.packedGroup 4 0x63c0cb866516a9000e000812716e6000c00080170ade00142e9801909222bb40058075010e12cc0a98538800700040a591cb00321244261853901f22cb41a18002803300040ae8b5a8027001403d4011800a3a2a007c00514c100360008b7a801700045ad8aed26aa2db2003cb010003002c092813b11b2004c01180df055a000428984db0a6e022c2b5815a800304940058023001a04d408c88d90276037c156806b0026054400784c100021d5c3a8818d04fe0422000c00b11b2004c09280230276037c156815100d6003409a8119001e13040008121073d0006092800b004604ec06f806b01e62364156800d026a04640a8800f0a6a009400380e109661d0400080ff102e174ca8e8013002204fc0ad855d009a019c010878329360102007c5370a561fbc73f87170b3e0db4350400d823e002a003c00b002204f40a689fb2776592408b89f30162146c292801b005a00a2000c10b003e3e8c006800b0022041c0588007001e000400c80250016049c00887e501b644a482f841d010258c46504001801a001c007800b020e00942908525014a02c4093801d0fca424482081df016e0004013819319e50076008801981ca1074848400f8016041c09c80110162056402d40078016041c09c80250a4a0294058800d024e01e40038159216e) (q (ReplayFast.packedGroup 2 0x2c004800f2b260304008803b15ad002609880130011002e0a580150079001e0968b6c8007052c00080190ade000c42780c71659000e000800515ae052c000812716e6000c0a080070c5e006424880910abe174c0ca9039110a221c420895d0b5613340a894b50019000e000800515ae00040938b730006) (ReplayFast.packedGroup 0 0x8580010006001c000800316da049400080050262)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39767 : (runProg 6 (evenMask 217) (s39767,get4 s39767 0) p39767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h80 h102 h103 h104 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s39767 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3216,Z7084,(R u1 Z3 1)⟩,⟨(R Z616 u80 80),(R (R Z4302 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1438 u60 60),(R (R Z5051 u60 60) u124 124),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2283,Z5694,Z2283,Z2283⟩⟩,⟨⟨(R u65 Z129 65),Z3460,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u65 Z129 65)⟩,⟨Z962,(R (R Z4578 u60 60) u124 124),Z962,Z962⟩,⟨(R u93 Z1583 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2510 113),Z6014,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z314,Z3725,Z7546,Z314⟩,⟨(R u24 Z1107 24),(R (R (R Z4781 u8 8) u60 60) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1830,Z5320,Z1830,Z1830⟩,⟨Z2670,(R (R Z6314 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z505,(R Z4034 u8 8),Z505,Z505⟩,⟨Z1330,Z4906,Z1330,Z1330⟩,⟨Z2164,(R (R Z5500 u60 60) u124 124),Z2164,Z2164⟩,⟨(R u24 Z2853 24),Z6658,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 Z3292 126),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u65 Z27 65)⟩,⟨Z714,Z4343,Z714,Z714⟩,⟨(R u29 Z1468 29),Z5075,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2333 45),Z5739,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z178,Z3506,(R (R Z7447 u16 16) u80 80),Z178⟩,⟨Z991,(R (R Z4683 u60 60) u124 124),Z991,Z991⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5205 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z6086,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z343,Z3794,Z7699,Z343⟩,⟨(R u24 Z1154 24),(R Z4801 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1859,Z5366,Z1859,Z1859⟩,⟨(R Z2757 u38 38),Z6362,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z539,Z4100,Z539,Z539⟩,⟨Z1355,Z4946,Z1355,Z1355⟩,⟨Z2197,Z5547,Z2197,Z2197⟩,⟨(R u113 Z2927 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3333,(R (R (R Z7299 u16 16) u80 80) u104 104),(R u1 Z44 1)⟩,⟨Z776,(R (R Z4412 u60 60) u124 124),Z776,Z776⟩,⟨(R u93 Z1496 93),Z5098,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5787 u60 60) u124 124),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z194,Z3613,(R (R Z7468 u16 16) u80 80),Z194⟩,⟨(R u24 Z1007 24),(R Z4734 u8 8),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u102 Z1750 102),Z5237,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2576 49),Z6170,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3850,Z7749,(R u65 Z434 65)⟩,⟨(R u24 Z1202 24),(R Z4825 u8 8),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u103 Z2020 103),(R (R Z5416 u60 60) u124 124),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2787,Z6438,Z2787,Z2787⟩⟩,⟨⟨Z560,Z4152,Z560,Z560⟩,⟨Z1382,Z4981,Z1382,Z1382⟩,⟨Z2230,Z5602,Z2230,Z2230⟩,⟨(R Z2996 u124 124),Z6833,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3390,Z7382,(R u1 Z91 1)⟩,⟨Z920,(R (R Z4504 u60 60) u124 124),Z920,Z920⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5126,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R Z5895 u16 16) u80 80),(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩⟩,⟨⟨(R u102 Z277 102),Z3647,Z7492,(R u102 Z277 102)⟩,⟨Z1039,(R Z4755 u8 8),Z1039,Z1039⟩,⟨(R u103 Z1808 103),Z5267,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2614 113),Z6254,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z483,(R Z3976 u8 8),(R Z7808 u104 104),Z483⟩,⟨Z1278,(R Z4862 u8 8),Z1278,Z1278⟩,⟨(R u109 Z2110 109),Z5458,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2827 103),Z6566,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z587 u16 16),Z4238,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1410,(R (R Z5009 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2253,Z5642,Z2253,Z2253⟩,⟨(R Z3046 u124 124),(R (R Z6932 u16 16) u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3242,Z7089,(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4314,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1442,Z5058,Z1442,Z1442⟩,⟨(R Z2292 u124 124),(R (R Z5706 u60 60) u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R Z162 u8 8),Z3467,(R (R Z7421 u16 16) u80 80),(R Z162 u8 8)⟩,⟨Z970,Z4588,Z970,Z970⟩,⟨(R u93 Z1593 93),Z5182,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),Z6030,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z328,Z3733,Z7555,Z328⟩,⟨Z1128,(R Z4786 u8 8),Z1128,Z1128⟩,⟨Z1834,Z5335,Z1834,Z1834⟩,⟨Z2677,(R (R Z6323 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z509,(R (R (R Z4039 u8 8) u60 60) u124 124),Z509,Z509⟩,⟨Z1341,Z4917,Z1341,Z1341⟩,⟨Z2176,Z5522,Z2176,Z2176⟩,⟨(R u24 Z2860 24),Z6694,(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z3304 126),(R (R Z7200 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z722 u110 110),(R (R Z4358 u60 60) u124 124),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u29 Z1475 29),Z5082,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2385 45),Z5746,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z182,Z3555,(R (R (R Z7453 u16 16) u80 80) u104 104),Z182⟩,⟨(R u24 Z995 24),(R (R Z4699 u60 60) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5215,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6106,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z347,Z3800,(R Z7710 u104 104),Z347⟩,⟨Z1186,(R Z4808 u8 8),Z1186,Z1186⟩,⟨(R Z1866 u104 104),Z5375,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 (R u102 Z2768 102) 126),Z6378,(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z544,(R (R Z4110 u60 60) u124 124),Z544,Z544⟩,⟨Z1359,Z4955,Z1359,Z1359⟩,⟨Z2210,Z5568,Z2210,Z2210⟩,⟨(R Z2942 u125 125),(R (R Z6788 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3352,(R (R Z7306 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4450,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1503 29),Z5108,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2440,(R (R Z5844 u60 60) u124 124),Z2440,Z2440⟩⟩,⟨⟨(R u1 Z207 1),Z3618,(R (R Z7473 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z1018,(R Z4738 u8 8),Z1018,Z1018⟩,⟨(R u102 Z1757 102),(R (R Z5244 u60 60) u124 124),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2586 49),Z6190,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3856,(R Z7770 u104 104),(R u65 Z447 65)⟩,⟨(R u24 Z1210 24),(R Z4834 u8 8),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R Z5428 u60 60) u124 124),(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨(R Z2810 u39 39),Z6498,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z564,(R (R Z4180 u60 60) u124 124),Z564,Z564⟩,⟨Z1391,(R (R Z4988 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2237,Z5607,Z2237,Z2237⟩,⟨Z3018,Z6842,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3417,(R (R Z7402 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z926,Z4527,Z926,Z926⟩,⟨(R u29 Z1555 29),Z5137,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2493 49),Z5966,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z284,Z3666,Z7500,Z284⟩,⟨(R u29 Z1044 29),(R Z4761 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,Z5292,Z1818,Z1818⟩,⟨Z2628,Z6270,Z2628,Z2628⟩⟩,⟨⟨Z491,(R Z3991 u8 8),Z491,Z491⟩,⟨(R u93 Z1292 93),(R Z4867 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z5466,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2831,Z6578,Z2831,Z2831⟩⟩,⟨⟨Z595,Z4250,Z595,Z595⟩,⟨Z1414,(R (R Z5018 u60 60) u124 124),Z1414,Z1414⟩,⟨(R Z2263 u60 60),(R (R Z5651 u60 60) u124 124),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3050 u124 124),Z6952,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3260 u125 125),Z7094,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4321,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1450,Z5063,Z1450,Z1450⟩,⟨(R u45 Z2298 45),(R (R Z5714 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z166 u8 8),Z3493,(R (R (R Z7436 u16 16) u80 80) u104 104),(R Z166 u8 8)⟩,⟨Z981,Z4657,Z981,Z981⟩,⟨Z1606,(R (R Z5191 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2518 113),Z6046,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z332,Z3741,Z7590,Z332⟩,⟨(R Z1142 u88 88),(R Z4792 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1838,Z5347,Z1838,Z1838⟩,⟨Z2681,(R (R Z6339 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z513,(R Z4047 u8 8),Z513,Z513⟩,⟨Z1345,Z4925,Z1345,Z1345⟩,⟨(R Z2183 u110 110),Z5532,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2877,(R Z6756 u104 104),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,Z7208,(R u1 Z36 1)⟩,⟨(R Z747 u16 16),Z4374,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1485 93),Z5087,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),Z5768,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z186,Z3575,(R (R Z7459 u16 16) u80 80),Z186⟩,⟨Z999,(R (R Z4711 u60 60) u124 124),Z999,Z999⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5224,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z6130,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3818,(R Z7733 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1192,(R Z4813 u8 8),Z1192,Z1192⟩,⟨(R Z1870 u104 104),Z5397,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2773,Z6394,Z2773,Z2773⟩⟩,⟨⟨Z548,Z4118,Z548,Z548⟩,⟨Z1364,(R (R Z4963 u60 60) u124 124),Z1364,Z1364⟩,⟨Z2217,(R (R Z5574 u60 60) u124 124),Z2217,Z2217⟩,⟨(R Z2970 u60 60),Z6799,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3359,Z7311,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4460 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2458 u16 16),(R (R Z5851 u60 60) u124 124),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z247,Z3633,(R (R Z7481 u16 16) u80 80),Z247⟩,⟨Z1025,(R Z4744 u8 8),Z1025,Z1025⟩,⟨(R Z1787 u39 39),Z5254,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2590 49),(R Z6202 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z466,Z3868,(R Z7797 u104 104),Z466⟩,⟨(R u24 Z1219 24),(R Z4842 u8 8),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5436,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u103 Z2816 103),Z6518,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z569,Z4196,Z569,Z569⟩,⟨Z1396,Z4998,Z1396,Z1396⟩,⟨Z2241,(R (R Z5614 u60 60) u124 124),Z2241,Z2241⟩,⟨Z3025,Z6855,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3428,(R (R Z7406 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z932,(R (R Z4541 u60 60) u124 124),Z932,Z932⟩,⟨(R u29 Z1565 29),(R (R Z5145 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2497 49),Z5978,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3708,Z7517,(R u102 Z288 102)⟩,⟨(R u93 Z1076 93),(R Z4768 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,Z5298,Z1822,Z1822⟩,⟨Z2651,(R (R Z6294 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z497,(R Z4002 u8 8),Z497,Z497⟩,⟨Z1307,(R Z4890 u8 8),Z1307,Z1307⟩,⟨Z2150,Z5472,Z2150,Z2150⟩,⟨Z2840,Z6598,Z2840,Z2840⟩⟩,⟨⟨Z605,Z4256,Z605,Z605⟩,⟨Z1419,(R (R Z5039 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2269,(R (R Z5660 u60 60) u124 124),Z2269,Z2269⟩,⟨(R u126 Z3197 126),(R (R Z7053 u16 16) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3272,(R (R Z7189 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z693 u16 16),Z4331,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1462 u124 124),(R (R Z5070 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2321 109),Z5734,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z174,Z3500,(R (R Z7443 u16 16) u80 80),Z174⟩,⟨Z986,(R (R Z4664 u60 60) u124 124),Z986,Z986⟩,⟨(R (R Z1653 u80 80) u88 88),Z5197,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),Z6066,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3762,Z7688,(R u103 Z336 103)⟩,⟨Z1146,(R (R (R Z4796 u8 8) u60 60) u124 124),Z1146,Z1146⟩,⟨Z1852,Z5357,Z1852,Z1852⟩,⟨(R u113 Z2720 113),(R (R Z6346 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z524,Z4076,Z524,Z524⟩,⟨Z1350,Z4932,Z1350,Z1350⟩,⟨(R Z2188 u110 110),(R (R Z5539 u60 60) u124 124),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z6779 u16 16) u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3321,(R (R Z7293 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z771 u80 80),Z4406,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1490 93),Z5091,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),(R (R Z5776 u60 60) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z190,Z3589,(R (R (R Z7464 u16 16) u80 80) u104 104),Z190⟩,⟨Z1003,(R (R Z4726 u60 60) u124 124),Z1003,Z1003⟩,⟨(R Z1735 u38 38),(R (R Z5232 u60 60) u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2556 113),Z6146,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z406,Z3824,(R Z7742 u104 104),Z406⟩,⟨(R Z1197 u88 88),(R Z4819 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R Z5405 u60 60) u124 124),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,⟨(R u126 (R u102 Z2777 102) 126),(R Z6418 u104 104),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨Z556,Z4130,Z556,Z556⟩,⟨Z1370,Z4975,Z1370,Z1370⟩,⟨Z2223,(R (R Z5585 u60 60) u124 124),Z2223,Z2223⟩,⟨Z2982,Z6829,Z2982,Z2982⟩⟩⟩,⟨⟨⟨Z87,Z3382,Z7318,Z87⟩,⟨Z905,Z4474,Z905,Z905⟩,⟨(R u93 Z1531 93),Z5120,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2467,(R (R Z5861 u60 60) u124 124),Z2467,Z2467⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3641,(R (R Z7486 u16 16) u80 80),(R (R Z269 u8 8) u38 38)⟩,⟨Z1035,(R Z4750 u8 8),Z1035,Z1035⟩,⟨(R u103 Z1796 103),Z5261,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2604 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z476,Z3882,(R Z7802 u104 104),Z476⟩,⟨Z1254,(R Z4855 u8 8),Z1254,Z1254⟩,⟨(R (R Z2055 u8 8) u39 39),Z5443,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2820,Z6546,Z2820,Z2820⟩⟩,⟨⟨Z579,Z4211,Z579,Z579⟩,⟨Z1406,Z5005,Z1406,Z1406⟩,⟨Z2246,(R (R Z5635 u60 60) u124 124),Z2246,Z2246⟩,⟨Z3042,Z6863,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3452,(R (R Z7410 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z941,Z4550,Z941,Z941⟩,⟨(R u29 Z1569 29),Z5156,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),Z5995,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3718,Z7525,(R u102 Z292 102)⟩,⟨Z1091,(R Z4773 u8 8),Z1091,Z1091⟩,⟨Z1826,(R (R Z5307 u60 60) u124 124),Z1826,Z1826⟩,⟨Z2660,(R (R Z6306 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z501,(R Z4012 u8 8),Z501,Z501⟩,⟨Z1323,(R Z4900 u8 8),Z1323,Z1323⟩,⟨Z2157,Z5493,Z2157,Z2157⟩,⟨(R u24 Z2847 24),(R Z6618 u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z612 u80 80),Z4274,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1427,(R (R Z5044 u60 60) u124 124),Z1427,Z1427⟩,⟨Z2275,Z5687,Z2275,Z2275⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),(R (R Z7075 u16 16) u80 80),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3234,Z7085,(R u1 Z4 1)⟩,⟨(R Z617 u80 80),(R (R Z4303 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1439 u60 60),Z5053,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2286,(R (R Z5695 u60 60) u124 124),Z2286,Z2286⟩⟩,⟨⟨(R u65 Z130 65),Z3462,(R (R Z7416 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z967,(R (R Z4579 u60 60) u124 124),Z967,Z967⟩,⟨(R u93 Z1590 93),Z5177,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z6018,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3726,Z7547,(R Z321 u8 8)⟩,⟨(R u24 Z1108 24),(R Z4783 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1831,(R (R Z5324 u60 60) u124 124),Z1831,Z1831⟩,⟨Z2673,(R (R Z6315 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z506,(R Z4036 u8 8),Z506,Z506⟩,⟨Z1333,Z4908,Z1333,Z1333⟩,⟨Z2166,(R (R Z5503 u60 60) u124 124),Z2166,Z2166⟩,⟨(R u24 Z2856 24),Z6662,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 Z3293 126),(R (R Z7195 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R (R Z719 u80 80) u110 110),Z4348,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u29 Z1471 29),Z5076,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2336 45),(R (R Z5740 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z179,Z3545,(R (R Z7450 u16 16) u80 80),Z179⟩,⟨Z992,(R (R Z4684 u60 60) u124 124),Z992,Z992⟩,⟨(R (R Z1658 u80 80) u88 88),Z5208,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),Z6090,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3795,(R Z7705 u104 104),(R u103 Z344 103)⟩,⟨(R u24 Z1155 24),(R Z4802 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1860,Z5367,Z1860,Z1860⟩,⟨(R (R Z2759 u38 38) u62 62),Z6366,(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨Z541,Z4102,Z541,Z541⟩,⟨Z1356,(R (R Z4949 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2198,(R (R Z5548 u60 60) u124 124),Z2198,Z2198⟩,⟨(R u113 Z2933 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,(R (R Z7300 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4418,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5099 u60 60) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5839,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3614,(R (R Z7469 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u24 Z1008 24),(R Z4735 u8 8),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u102 Z1751 102),Z5240,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2577 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3852,Z7750,(R u65 Z440 65)⟩,⟨(R u24 Z1203 24),(R Z4826 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2021 103),Z5420,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2796,Z6442,Z2796,Z2796⟩⟩,⟨⟨Z561,Z4164,Z561,Z561⟩,⟨Z1383,Z4984,Z1383,Z1383⟩,⟨Z2232,Z5603,Z2232,Z2232⟩,⟨Z2999,Z6839,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3408,(R (R Z7398 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z921,Z4510,Z921,Z921⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5127,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u49 Z2490 49),Z5954,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z281,Z3649,Z7494,Z281⟩,⟨(R Z1040 u88 88),(R Z4756 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 Z1809 103),Z5270,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2615 113),Z6258,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z486,(R Z3984 u8 8),Z7833,Z486⟩,⟨(R u93 Z1281 93),(R Z4863 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z5459,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2828,Z6567,Z2828,Z2828⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4242 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1411,Z5011,Z1411,Z1411⟩,⟨Z2255,(R (R Z5644 u60 60) u124 124),Z2255,Z2255⟩,⟨(R Z3047 u124 124),(R (R Z6939 u16 16) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3243,Z7091,(R u1 Z12 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4316,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1444,Z5060,Z1444,Z1444⟩,⟨(R Z2293 u124 124),Z5710,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R Z163 u8 8),Z3488,(R (R Z7422 u16 16) u80 80),(R Z163 u8 8)⟩,⟨Z971,Z4651,Z971,Z971⟩,⟨(R u93 Z1594 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),Z6034,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z329,Z3735,Z7556,Z329⟩,⟨Z1138,(R Z4787 u8 8),Z1138,Z1138⟩,⟨Z1835,(R (R Z5337 u60 60) u124 124),Z1835,Z1835⟩,⟨(R Z2678 u124 124),(R (R Z6326 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z510,(R (R (R Z4040 u8 8) u60 60) u124 124),Z510,Z510⟩,⟨Z1342,(R (R Z4918 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2177,Z5525,Z2177,Z2177⟩,⟨Z2867,Z6698,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z3305 126),(R (R Z7201 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z724,(R (R Z4359 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1476 29),Z5083,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2386 45),(R (R Z5747 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z183,Z3559,(R (R Z7454 u16 16) u80 80),Z183⟩,⟨(R u24 Z996 24),(R (R Z4700 u60 60) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5218,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z380,Z3811,Z7712,Z380⟩,⟨Z1187,(R Z4809 u8 8),Z1187,Z1187⟩,⟨(R Z1867 u104 104),Z5376,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u126 Z2769 126),Z6383,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z545,(R (R Z4111 u60 60) u124 124),Z545,Z545⟩,⟨Z1360,Z4956,Z1360,Z1360⟩,⟨Z2211,(R (R Z5569 u60 60) u124 124),Z2211,Z2211⟩,⟨Z2946,(R (R Z6789 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3353,Z7307,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4454,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),Z5109,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2452,Z5846,Z2452,Z2452⟩⟩,⟨⟨(R u65 Z221 65),Z3619,(R (R Z7475 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1019,(R Z4739 u8 8),Z1019,Z1019⟩,⟨Z1762,Z5246,Z1762,Z1762⟩,⟨(R u49 Z2587 49),Z6191,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z455,Z3857,(R Z7775 u104 104),Z455⟩,⟨(R u24 Z1212 24),(R (R (R Z4835 u8 8) u60 60) u124 124),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z5430,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨(R Z2811 u39 39),(R Z6502 u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z565,Z4188,Z565,Z565⟩,⟨Z1392,Z4990,Z1392,Z1392⟩,⟨Z2238,Z5610,Z2238,Z2238⟩,⟨(R Z3020 u60 60),(R Z6848 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3422,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u1 Z102 1)⟩,⟨Z927,Z4529,Z927,Z927⟩,⟨(R u29 Z1556 29),Z5138,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2494 49),(R (R Z5970 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z285,Z3689,Z7513,Z285⟩,⟨(R u29 Z1050 29),(R Z4764 u8 8),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1819,Z5294,Z1819,Z1819⟩,⟨Z2647,Z6278,Z2647,Z2647⟩⟩,⟨⟨Z492,(R Z3992 u8 8),Z492,Z492⟩,⟨(R u93 Z1293 93),(R Z4885 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),Z5467,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2832 103),Z6586,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z599,Z4252,Z599,Z599⟩,⟨Z1415,Z5020,Z1415,Z1415⟩,⟨(R Z2266 u60 60),Z5656,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6953,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3261 u125 125),(R (R Z7173 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4325,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1451,Z5066,Z1451,Z1451⟩,⟨(R u45 Z2300 45),Z5716,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z167 u8 8),Z3495,(R (R Z7437 u16 16) u80 80),(R Z167 u8 8)⟩,⟨Z983,Z4660,Z983,Z983⟩,⟨(R u24 Z1624 24),Z5193,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2519 113),Z6050,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3756,(R Z7605 u104 104),(R u103 Z333 103)⟩,⟨(R Z1143 u88 88),(R Z4793 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1846,(R (R Z5349 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u49 Z2682 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z518,(R Z4048 u8 8),Z518,Z518⟩,⟨Z1347,Z4927,Z1347,Z1347⟩,⟨(R Z2184 u110 110),Z5535,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z2888 u88 88),Z6766,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,Z7209,(R u1 Z37 1)⟩,⟨(R Z748 u16 16),Z4378,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1486 93),Z5088,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),(R (R Z5771 u60 60) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z187,Z3581,(R (R Z7460 u16 16) u80 80),Z187⟩,⟨(R u24 Z1000 24),(R (R Z4712 u60 60) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1712,Z5228,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6134,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3820,Z7734,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1193,(R Z4814 u8 8),Z1193,Z1193⟩,⟨(R (R Z1894 u38 38) u39 39),Z5399,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u126 (R u102 Z2774 102) 126),Z6398,(R u126 (R u102 Z2774 102) 126),(R u126 (R u102 Z2774 102) 126)⟩⟩,⟨⟨Z550,Z4120,Z550,Z550⟩,⟨Z1365,Z4968,Z1365,Z1365⟩,⟨Z2219,Z5576,Z2219,Z2219⟩,⟨(R (R Z2972 u60 60) u62 62),Z6809,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3372,Z7314,(R u65 Z69 65)⟩,⟨Z883,Z4466,Z883,Z883⟩,⟨(R u93 Z1528 93),Z5114,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2459 u16 16),(R (R Z5854 u60 60) u124 124),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z255,Z3635,(R (R Z7482 u16 16) u80 80),Z255⟩,⟨Z1029,(R Z4745 u8 8),Z1029,Z1029⟩,⟨(R Z1788 u39 39),(R (R Z5255 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),Z6206,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z471,Z3875,(R Z7798 u104 104),Z471⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z4845 u8 8),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2047,Z5437,Z2047,Z2047⟩,⟨Z2817,Z6534,Z2817,Z2817⟩⟩,⟨⟨Z573,Z4198,Z573,Z573⟩,⟨Z1400,(R (R Z4999 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2242,Z5616,Z2242,Z2242⟩,⟨Z3037,(R Z6856 u104 104),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3430,(R (R Z7407 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z933,(R (R Z4542 u60 60) u124 124),Z933,Z933⟩,⟨(R u29 Z1566 29),Z5147,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2498 49),Z5986,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3710,Z7520,(R u102 Z289 102)⟩,⟨(R u93 Z1077 93),(R Z4769 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1823,(R (R Z5300 u60 60) u124 124),Z1823,Z1823⟩,⟨(R Z2652 u60 60),(R (R Z6295 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z498,(R Z4004 u8 8),Z498,Z498⟩,⟨Z1310,(R (R (R Z4891 u8 8) u60 60) u124 124),Z1310,Z1310⟩,⟨Z2151,Z5488,Z2151,Z2151⟩,⟨Z2841,(R Z6602 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z606,Z4258,Z606,Z606⟩,⟨Z1421,Z5041,Z1421,Z1421⟩,⟨Z2270,Z5662,Z2270,Z2270⟩,⟨(R u126 Z3199 126),Z7054,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3273,(R (R Z7191 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z694 u16 16),Z4332,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1463 u124 124),Z5072,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2324 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z175,Z3501,(R (R Z7444 u16 16) u80 80),Z175⟩,⟨Z988,Z4671,Z988,Z988⟩,⟨(R Z1654 u88 88),Z5198,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2525 49),(R Z6070 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z340,Z3763,Z7690,Z340⟩,⟨(R Z1147 u88 88),(R Z4798 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1853,Z5358,Z1853,Z1853⟩,⟨(R (R Z2731 u101 101) u125 125),(R (R Z6347 u16 16) u80 80),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨Z525,Z4078,Z525,Z525⟩,⟨Z1352,(R (R Z4934 u60 60) u124 124),Z1352,Z1352⟩,⟨Z2189,Z5541,Z2189,Z2189⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6780 u16 16) u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3323,(R (R Z7294 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z772 u80 80),(R (R Z4409 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1491 93),Z5092,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5778,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z191,Z3591,(R (R (R Z7465 u16 16) u80 80) u104 104),Z191⟩,⟨Z1004,(R (R Z4727 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1736,Z5234,Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6154,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3825,(R Z7745 u104 104),(R u1 Z408 1)⟩,⟨(R Z1198 u88 88),(R Z4820 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R Z5409 u60 60) u124 124),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R u126 Z2778 126),Z6422,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z557,Z4134,Z557,Z557⟩,⟨Z1376,(R (R Z4976 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2224,(R (R Z5595 u60 60) u124 124),Z2224,Z2224⟩,⟨(R u126 Z2989 126),Z6830,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨Z88,Z3384,Z7323,Z88⟩,⟨Z906,Z4497,Z906,Z906⟩,⟨(R u93 Z1532 93),Z5121,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2482 u104 104) u110 110),(R (R Z5863 u60 60) u124 124),(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3642,(R (R Z7488 u16 16) u80 80),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1036 u88 88),(R Z4752 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z1797 103),Z5262,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2605 113),(R (R Z6235 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z477,Z3883,(R Z7803 u104 104),Z477⟩,⟨(R u29 Z1255 29),(R (R (R Z4856 u8 8) u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2056 u8 8) u38 38),(R (R Z5451 u60 60) u124 124),(R (R Z2056 u8 8) u38 38),(R (R Z2056 u8 8) u38 38)⟩,⟨(R u103 Z2821 103),Z6554,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z580,Z4214,Z580,Z580⟩,⟨Z1407,Z5006,Z1407,Z1407⟩,⟨Z2247,Z5637,Z2247,Z2247⟩,⟨Z3043,Z6868,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3454,(R (R Z7412 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z957,Z4551,Z957,Z957⟩,⟨(R u93 Z1580 93),Z5172,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),(R Z5998 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3719,Z7532,(R u102 Z293 102)⟩,⟨Z1095,(R Z4774 u8 8),Z1095,Z1095⟩,⟨Z1827,(R (R Z5311 u60 60) u124 124),Z1827,Z1827⟩,⟨Z2661,(R (R Z6307 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z502,(R Z4024 u8 8),Z502,Z502⟩,⟨Z1327,(R (R (R Z4902 u8 8) u60 60) u124 124),Z1327,Z1327⟩,⟨Z2158,Z5495,Z2158,Z2158⟩,⟨(R u24 Z2849 24),Z6630,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨(R Z613 u80 80),Z4286,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1430,Z5046,Z1430,Z1430⟩,⟨Z2277,Z5689,Z2277,Z2277⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),(R (R Z7080 u16 16) u80 80),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3235,Z7086,(R u1 Z7 1)⟩,⟨Z618,Z4310,Z618,Z618⟩,⟨Z1440,(R (R Z5055 u60 60) u124 124),Z1440,Z1440⟩,⟨(R Z2289 u124 124),(R (R Z5699 u60 60) u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z141,Z3463,(R (R Z7417 u16 16) u80 80),Z141⟩,⟨Z968,(R (R Z4580 u60 60) u124 124),Z968,Z968⟩,⟨(R u93 Z1591 93),Z5179,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),Z6022,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3729,Z7550,(R (R Z323 u8 8) u39 39)⟩,⟨(R u24 Z1111 24),(R Z4784 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1832,Z5326,Z1832,Z1832⟩,⟨(R Z2675 u124 124),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z507,(R (R (R Z4037 u8 8) u60 60) u124 124),Z507,Z507⟩,⟨Z1335,Z4914,Z1335,Z1335⟩,⟨Z2170,(R (R Z5507 u60 60) u124 124),Z2170,Z2170⟩,⟨(R u24 Z2858 24),Z6670,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 Z3294 126),(R (R Z7197 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4354,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u29 Z1472 29),Z5077,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2382,Z5742,Z2382,Z2382⟩⟩,⟨⟨Z180,Z3546,(R (R Z7451 u16 16) u80 80),Z180⟩,⟨Z993,Z4692,Z993,Z993⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5209,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6094,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3797,(R Z7706 u104 104),(R u103 Z345 103)⟩,⟨(R u24 Z1158 24),(R Z4803 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1864,Z5368,Z1864,Z1864⟩,⟨(R u126 Z2762 126),Z6374,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z542,Z4106,Z542,Z542⟩,⟨Z1357,Z4952,Z1357,Z1357⟩,⟨Z2199,Z5566,Z2199,Z2199⟩,⟨(R u113 Z2934 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,(R (R Z7302 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4425,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),Z5101,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2424 109),(R (R Z5840 u60 60) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3615,(R (R Z7470 u16 16) u80 80),(R u1 Z201 1)⟩,⟨Z1009,(R Z4736 u8 8),Z1009,Z1009⟩,⟨(R u102 Z1755 102),Z5241,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2578 49),Z6178,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3854,Z7753,(R u65 Z441 65)⟩,⟨(R u24 Z1205 24),(R Z4828 u8 8),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u103 Z2022 103),Z5421,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2802,Z6446,Z2802,Z2802⟩⟩,⟨⟨Z562,(R (R Z4178 u60 60) u124 124),Z562,Z562⟩,⟨Z1386,Z4985,Z1386,Z1386⟩,⟨Z2235,Z5604,Z2235,Z2235⟩,⟨Z3011,(R Z6840 u104 104),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3412,(R (R Z7400 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z923,Z4515,Z923,Z923⟩,⟨Z1553,Z5132,Z1553,Z1553⟩,⟨(R u49 Z2491 49),Z5958,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3651,Z7495,(R u102 Z282 102)⟩,⟨(R Z1041 u88 88),(R Z4757 u8 8),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z1810 103),Z5271,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2616 113),(R Z6262 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z488,(R Z3988 u8 8),Z488,Z488⟩,⟨(R u93 Z1286 93),(R Z4864 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),(R (R Z5461 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2829 103),(R Z6570 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z593,(R (R Z4243 u60 60) u124 124),Z593,Z593⟩,⟨Z1412,Z5015,Z1412,Z1412⟩,⟨Z2257,(R (R Z5647 u60 60) u124 124),Z2257,Z2257⟩,⟨(R Z3048 u124 124),(R (R Z6944 u16 16) u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3258 u125 125),Z7092,(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4317,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1445,Z5061,Z1445,Z1445⟩,⟨(R Z2294 u124 124),Z5711,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R Z164 u8 8),Z3489,(R (R Z7434 u16 16) u80 80),(R Z164 u8 8)⟩,⟨Z979,Z4652,Z979,Z979⟩,⟨(R u93 Z1595 93),(R (R Z5187 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2516 113),Z6038,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3737,(R Z7580 u104 104),(R u103 Z330 103)⟩,⟨Z1139,(R Z4788 u8 8),Z1139,Z1139⟩,⟨Z1836,Z5339,Z1836,Z1836⟩,⟨(R Z2679 u124 124),(R (R Z6330 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z511,(R Z4045 u8 8),Z511,Z511⟩,⟨Z1343,Z4920,Z1343,Z1343⟩,⟨Z2178,Z5526,Z2178,Z2178⟩,⟨Z2868,Z6710,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 Z3306 126),Z7204,(R u65 Z34 65)⟩,⟨(R Z745 u16 16),(R (R Z4360 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1483 29),Z5084,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),Z5749,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z184,Z3564,(R (R Z7455 u16 16) u80 80),Z184⟩,⟨Z997,(R (R Z4709 u60 60) u124 124),Z997,Z997⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5219 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z6114,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3813,Z7718,(R (R Z400 u80 80) u88 88)⟩,⟨Z1190,(R (R (R Z4810 u8 8) u60 60) u124 124),Z1190,Z1190⟩,⟨Z1868,Z5377,Z1868,Z1868⟩,⟨(R u102 Z2770 102),Z6386,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z546,(R (R Z4112 u60 60) u124 124),Z546,Z546⟩,⟨Z1362,Z4960,Z1362,Z1362⟩,⟨Z2212,Z5571,Z2212,Z2212⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z6791 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3355,Z7309,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4458 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1506 29),Z5110,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2456,(R (R Z5847 u60 60) u124 124),Z2456,Z2456⟩⟩,⟨⟨(R u65 Z232 65),Z3620,(R (R Z7477 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1023,(R Z4740 u8 8),Z1023,Z1023⟩,⟨Z1765,Z5248,Z1765,Z1765⟩,⟨(R u49 Z2588 49),Z6194,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z459,Z3861,Z7776,Z459⟩,⟨(R u24 Z1214 24),(R Z4837 u8 8),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z5432,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R Z2812 u39 39),Z6506,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z567,Z4190,Z567,Z567⟩,⟨Z1394,Z4996,Z1394,Z1394⟩,⟨Z2239,Z5611,Z2239,Z2239⟩,⟨(R Z3021 u60 60),Z6849,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3424,(R (R Z7404 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z930,Z4531,Z930,Z930⟩,⟨(R u29 Z1557 29),Z5141,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2495 49),(R (R Z5971 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3690,Z7515,(R u102 Z286 102)⟩,⟨(R u29 Z1051 29),(R (R (R Z4765 u8 8) u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1820,(R (R Z5295 u60 60) u124 124),Z1820,Z1820⟩,⟨(R Z2649 u60 60),Z6282,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z495,(R Z3994 u8 8),Z495,Z495⟩,⟨(R u93 Z1299 93),(R (R (R Z4886 u8 8) u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2133,Z5469,Z2133,Z2133⟩,⟨(R u103 Z2833 103),Z6590,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z600,Z4253,Z600,Z600⟩,⟨Z1416,Z5036,Z1416,Z1416⟩,⟨(R Z2267 u60 60),Z5657,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7017,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3263 u125 125),Z7174,(R u65 Z21 65)⟩,⟨Z671,Z4326,Z671,Z671⟩,⟨Z1453,Z5067,Z1453,Z1453⟩,⟨(R u45 Z2312 45),Z5732,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z172,Z3496,(R (R Z7438 u16 16) u80 80),Z172⟩,⟨Z984,(R (R Z4662 u60 60) u124 124),Z984,Z984⟩,⟨(R Z1629 u16 16),Z5194,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2521 113),Z6058,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z334,Z3758,(R Z7606 u104 104),Z334⟩,⟨(R Z1144 u88 88),(R Z4794 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1847,Z5351,Z1847,Z1847⟩,⟨(R u49 Z2693 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z519,Z4056,Z519,Z519⟩,⟨Z1348,Z4930,Z1348,Z1348⟩,⟨(R Z2185 u110 110),Z5536,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6768,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,(R Z7257 u104 104),(R u1 Z38 1)⟩,⟨(R Z749 u16 16),Z4382,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1487 93),Z5089,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5773,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z188,Z3582,(R (R (R Z7461 u16 16) u80 80) u104 104),Z188⟩,⟨(R u24 Z1001 24),Z4717,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1733 u38 38),Z5229,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2554 113),(R Z6138 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z3821,Z7740,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R Z1195 u88 88),(R Z4815 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u102 Z1969 102),(R (R Z5400 u60 60) u124 124),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 Z2775 126),Z6410,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z551,Z4124,Z551,Z551⟩,⟨Z1368,Z4969,Z1368,Z1368⟩,⟨Z2220,(R (R Z5578 u60 60) u124 124),Z2220,Z2220⟩,⟨(R u126 Z2978 126),(R Z6810 u104 104),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3373,Z7316,(R u65 Z70 65)⟩,⟨Z894,Z4469,Z894,Z894⟩,⟨(R u93 Z1529 93),Z5115,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2460 u16 16),(R (R Z5857 u60 60) u124 124),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z264,Z3637,(R (R Z7484 u16 16) u80 80),Z264⟩,⟨Z1030,(R Z4747 u8 8),Z1030,Z1030⟩,⟨Z1789,Z5257,Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z6210,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z472,Z3880,(R Z7799 u104 104),Z472⟩,⟨(R u24 (R Z1226 u8 8) 24),(R (R (R Z4846 u8 8) u60 60) u124 124),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R (R (R Z2053 u8 8) u38 38) u39 39),Z5439,(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R (R Z2053 u8 8) u38 38) u39 39)⟩,⟨Z2818,(R Z6538 u104 104),Z2818,Z2818⟩⟩,⟨⟨Z574,Z4206,Z574,Z574⟩,⟨Z1402,Z5001,Z1402,Z1402⟩,⟨Z2243,Z5632,Z2243,Z2243⟩,⟨Z3038,(R Z6857 u104 104),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3434,(R (R Z7408 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z934,(R (R Z4543 u60 60) u124 124),Z934,Z934⟩,⟨(R u29 Z1567 29),Z5150,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2499 49),Z5990,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z290,Z3715,Z7522,Z290⟩,⟨(R u93 Z1082 93),(R Z4770 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,Z5302,Z1824,Z1824⟩,⟨(R Z2653 u60 60),(R (R Z6298 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z499,(R Z4006 u8 8),Z499,Z499⟩,⟨Z1321,(R (R (R Z4895 u8 8) u60 60) u124 124),Z1321,Z1321⟩,⟨Z2152,Z5490,Z2152,Z2152⟩,⟨(R u24 Z2844 24),(R Z6606 u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z607,Z4266,Z607,Z607⟩,⟨Z1424,Z5042,Z1424,Z1424⟩,⟨Z2272,Z5666,Z2272,Z2272⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R Z7068 u16 16) u80 80),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3274,(R (R Z7192 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z695 u16 16),Z4341,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1464 u124 124),Z5073,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),Z5737,(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125)⟩⟩,⟨⟨Z176,Z3503,(R (R (R Z7445 u16 16) u80 80) u104 104),Z176⟩,⟨Z989,Z4680,Z989,Z989⟩,⟨(R Z1655 u80 80),Z5201,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),Z6074,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3764,Z7691,(R u103 Z341 103)⟩,⟨Z1148,(R Z4799 u8 8),Z1148,Z1148⟩,⟨Z1854,Z5359,Z1854,Z1854⟩,⟨Z2734,Z6350,Z2734,Z2734⟩⟩,⟨⟨Z531,Z4082,Z531,Z531⟩,⟨Z1353,Z4936,Z1353,Z1353⟩,⟨Z2191,Z5544,Z2191,Z2191⟩,⟨(R u49 Z2895 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3327,(R (R Z7296 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z773 u80 80),(R (R Z4410 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1493 93),Z5095,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z192,Z3595,(R (R (R Z7466 u16 16) u80 80) u104 104),Z192⟩,⟨Z1005,(R (R Z4728 u60 60) u124 124),Z1005,Z1005⟩,⟨(R Z1737 u38 38),Z5235,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2558 113),Z6158,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3843,(R Z7747 u104 104),(R u1 Z420 1)⟩,⟨(R Z1199 u88 88),(R Z4822 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),Z5411,(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,⟨(R u102 Z2779 102),Z6426,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z558,Z4146,Z558,Z558⟩,⟨Z1380,Z4978,Z1380,Z1380⟩,⟨Z2225,Z5598,Z2225,Z2225⟩,⟨(R u126 Z2990 126),(R Z6831 u104 104),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3385,Z7343,(R u1 Z89 1)⟩,⟨Z907,(R (R Z4502 u60 60) u124 124),Z907,Z907⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5123,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R Z5867 u60 60) u124 124),(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩⟩,⟨⟨Z275,Z3644,Z7490,Z275⟩,⟨(R Z1037 u88 88),(R Z4753 u8 8),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 Z1798 103),Z5264,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2612 113),Z6238,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z478,Z3885,(R Z7804 u104 104),Z478⟩,⟨(R u29 Z1260 29),(R Z4858 u8 8),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2083,Z5453,Z2083,Z2083⟩,⟨Z2822,Z6558,Z2822,Z2822⟩⟩,⟨⟨Z581,Z4216,Z581,Z581⟩,⟨Z1408,Z5007,Z1408,Z1408⟩,⟨Z2249,Z5639,Z2249,Z2249⟩,⟨Z3044,(R Z6909 u104 104),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3456,(R (R Z7413 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z959,Z4552,Z959,Z959⟩,⟨(R u93 Z1581 93),Z5173,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z6002,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z294,Z3722,Z7533,Z294⟩,⟨(R u24 Z1096 24),(R Z4778 u8 8),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1828,Z5313,Z1828,Z1828⟩,⟨Z2664,(R (R Z6310 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z503,(R Z4028 u8 8),Z503,Z503⟩,⟨Z1328,Z4904,Z1328,Z1328⟩,⟨Z2159,(R (R Z5496 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u24 Z2850 24),Z6638,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z614 u80 80),Z4290,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1434,Z5047,Z1434,Z1434⟩,⟨Z2279,(R (R Z5690 u60 60) u124 124),Z2279,Z2279⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),(R (R Z7081 u16 16) u80 80),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3237,Z7088,(R u1 Z8 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4313,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1441,Z5057,Z1441,Z1441⟩,⟨(R Z2291 u124 124),(R (R Z5702 u60 60) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z161,Z3465,(R (R Z7419 u16 16) u80 80),Z161⟩,⟨Z969,Z4587,Z969,Z969⟩,⟨(R u93 Z1592 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),Z6026,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3732,Z7553,(R (R Z325 u8 8) u39 39)⟩,⟨Z1127,(R Z4785 u8 8),Z1127,Z1127⟩,⟨Z1833,Z5330,Z1833,Z1833⟩,⟨(R Z2676 u124 124),(R (R Z6322 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z508,(R (R (R Z4038 u8 8) u60 60) u124 124),Z508,Z508⟩,⟨Z1336,Z4915,Z1336,Z1336⟩,⟨Z2171,(R (R Z5518 u60 60) u124 124),Z2171,Z2171⟩,⟨(R u24 Z2859 24),Z6690,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3300,(R (R Z7199 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R (R Z721 u80 80) u110 110),(R (R Z4357 u60 60) u124 124),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u29 Z1473 29),Z5081,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),(R (R Z5744 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z181,Z3547,(R (R Z7452 u16 16) u80 80),Z181⟩,⟨(R u24 Z994 24),(R (R Z4698 u60 60) u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5211,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z6098,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3799,(R Z7707 u104 104),(R u103 Z346 103)⟩,⟨Z1167,(R Z4807 u8 8),Z1167,Z1167⟩,⟨(R Z1865 u104 104),(R (R Z5370 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2764,Z6375,Z2764,Z2764⟩⟩,⟨⟨Z543,Z4108,Z543,Z543⟩,⟨Z1358,Z4953,Z1358,Z1358⟩,⟨Z2209,Z5567,Z2209,Z2209⟩,⟨(R u113 Z2939 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3351,(R (R Z7305 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4426,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1502 29),Z5104,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z5842,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z206 1),Z3616,(R (R Z7472 u16 16) u80 80),(R u1 Z206 1)⟩,⟨Z1017,(R Z4737 u8 8),Z1017,Z1017⟩,⟨(R u102 Z1756 102),Z5243,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2579 49),Z6182,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3855,(R Z7769 u104 104),(R u65 Z446 65)⟩,⟨(R u24 Z1206 24),(R Z4831 u8 8),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u103 Z2023 103),Z5425,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2808 u39 39),Z6494,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z563,(R (R Z4179 u60 60) u124 124),Z563,Z563⟩,⟨Z1388,Z4987,Z1388,Z1388⟩,⟨Z2236,(R (R Z5605 u60 60) u124 124),Z2236,Z2236⟩,⟨Z3016,Z6841,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3413,(R (R Z7401 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z924,Z4525,Z924,Z924⟩,⟨(R u29 Z1554 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2492 49),Z5962,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3663,Z7499,(R u102 Z283 102)⟩,⟨Z1042,(R Z4758 u8 8),Z1042,Z1042⟩,⟨Z1815,(R (R Z5274 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2617 113),Z6266,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z489,(R Z3990 u8 8),Z489,Z489⟩,⟨(R u93 Z1287 93),(R (R (R Z4865 u8 8) u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z5463,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2830 103),Z6574,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z594,(R (R Z4244 u60 60) u124 124),Z594,Z594⟩,⟨Z1413,Z5017,Z1413,Z1413⟩,⟨Z2260,Z5649,Z2260,Z2260⟩,⟨(R Z3049 u124 124),(R Z6951 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3259 u125 125),Z7093,(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4318,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1447,Z5062,Z1447,Z1447⟩,⟨(R u45 Z2297 45),Z5712,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z165,Z3491,(R (R Z7435 u16 16) u80 80),Z165⟩,⟨Z980,Z4654,Z980,Z980⟩,⟨Z1604,Z5189,Z1604,Z1604⟩,⟨(R u113 Z2517 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z331,Z3739,Z7582,Z331⟩,⟨Z1140,(R Z4789 u8 8),Z1140,Z1140⟩,⟨Z1837,Z5342,Z1837,Z1837⟩,⟨(R Z2680 u124 124),(R (R Z6334 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z512,(R Z4046 u8 8),Z512,Z512⟩,⟨Z1344,Z4924,Z1344,Z1344⟩,⟨Z2182,(R (R Z5529 u60 60) u124 124),Z2182,Z2182⟩,⟨Z2871,(R (R Z6749 u16 16) u80 80),Z2871,Z2871⟩⟩⟩,⟨⟨⟨Z35,(R Z3315 u124 124),Z7206,Z35⟩,⟨(R Z746 u16 16),Z4366,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z5085 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),(R (R Z5751 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z185,Z3566,(R (R Z7457 u16 16) u80 80),Z185⟩,⟨Z998,(R (R Z4710 u60 60) u124 124),Z998,Z998⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5221,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z6118,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3816,Z7732,(R (R Z401 u80 80) u104 104)⟩,⟨Z1191,(R Z4812 u8 8),Z1191,Z1191⟩,⟨(R Z1869 u104 104),(R (R Z5379 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u126 Z2771 126),Z6390,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z547,Z4117,Z547,Z547⟩,⟨Z1363,Z4962,Z1363,Z1363⟩,⟨Z2215,Z5573,Z2215,Z2215⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z6792 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3357,Z7310,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4459 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1508 29),Z5111,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2457 u16 16),Z5849,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z244 u101 101),Z3632,(R (R Z7478 u16 16) u80 80),(R Z244 u101 101)⟩,⟨Z1024,(R Z4741 u8 8),Z1024,Z1024⟩,⟨(R Z1786 u39 39),Z5253,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2589 49),Z6198,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z465,Z3866,Z7781,Z465⟩,⟨(R u24 Z1216 24),(R Z4839 u8 8),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z5433,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨Z2815,Z6510,Z2815,Z2815⟩⟩,⟨⟨Z568,Z4194,Z568,Z568⟩,⟨Z1395,Z4997,Z1395,Z1395⟩,⟨Z2240,Z5613,Z2240,Z2240⟩,⟨(R Z3023 u60 60),Z6850,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3427,(R (R Z7405 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z931,Z4538,Z931,Z931⟩,⟨(R u29 Z1564 29),Z5142,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2496 49),Z5974,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z287,Z3691,Z7516,Z287⟩,⟨(R u93 Z1070 93),(R Z4767 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,Z5297,Z1821,Z1821⟩,⟨(R Z2650 u60 60),(R (R Z6293 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z496,(R Z3996 u8 8),Z496,Z496⟩,⟨Z1304,(R Z4888 u8 8),Z1304,Z1304⟩,⟨Z2136,(R (R Z5470 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2835,Z6594,Z2835,Z2835⟩⟩,⟨⟨Z601,Z4254,Z601,Z601⟩,⟨Z1418,Z5038,Z1418,Z1418⟩,⟨(R Z2268 u60 60),Z5659,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u126 Z3195 126),Z7039,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3264,(R (R Z7188 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z692 u16 16),Z4330,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1456,Z5069,Z1456,Z1456⟩,⟨(R u109 Z2318 109),Z5733,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z173,Z3498,(R (R Z7442 u16 16) u80 80),Z173⟩,⟨Z985,(R (R Z4663 u60 60) u124 124),Z985,Z985⟩,⟨Z1639,Z5195,Z1639,Z1639⟩,⟨(R u49 Z2523 49),Z6062,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3759,Z7612,(R u103 Z335 103)⟩,⟨(R Z1145 u88 88),(R Z4795 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1848,Z5353,Z1848,Z1848⟩,⟨(R u113 Z2708 113),(R (R Z6343 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z522,Z4058,Z522,Z522⟩,⟨Z1349,Z4931,Z1349,Z1349⟩,⟨(R Z2187 u110 110),Z5538,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6770,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,(R Z7265 u104 104),(R u1 Z39 1)⟩,⟨Z767,Z4402,Z767,Z767⟩,⟨(R u93 Z1489 93),Z5090,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),Z5775,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z189,Z3585,(R (R (R Z7462 u16 16) u80 80) u104 104),Z189⟩,⟨(R u24 Z1002 24),Z4720,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1734 u38 38),Z5231,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2555 113),Z6142,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3823,(R Z7741 u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R Z1196 u88 88),(R Z4816 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),Z5403,(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,⟨(R u102 Z2776 102),Z6414,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z555,Z4126,Z555,Z555⟩,⟨Z1369,Z4973,Z1369,Z1369⟩,⟨Z2222,(R (R Z5581 u60 60) u124 124),Z2222,Z2222⟩,⟨(R u126 Z2979 126),Z6811,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3375,Z7317,(R u65 Z71 65)⟩,⟨Z904,Z4470,Z904,Z904⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5116,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2461 u16 16),Z5859,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R Z268 u8 8),Z3639,(R (R Z7485 u16 16) u80 80),(R Z268 u8 8)⟩,⟨Z1031,(R (R (R Z4748 u8 8) u60 60) u124 124),Z1031,Z1031⟩,⟨(R Z1791 u39 39),Z5258,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2603 113),Z6218,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z475,Z3881,(R Z7801 u104 104),Z475⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z4848 u8 8),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R (R (R Z2054 u8 8) u38 38) u39 39),(R (R Z5440 u60 60) u124 124),(R (R (R Z2054 u8 8) u38 38) u39 39),(R (R (R Z2054 u8 8) u38 38) u39 39)⟩,⟨(R u103 Z2819 103),Z6542,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z575,Z4210,Z575,Z575⟩,⟨Z1403,Z5002,Z1403,Z1403⟩,⟨Z2244,Z5634,Z2244,Z2244⟩,⟨Z3041,(R Z6862 u104 104),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3451,(R (R Z7409 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z936,(R (R Z4544 u60 60) u124 124),Z936,Z936⟩,⟨(R u29 Z1568 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2502 49),Z5994,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3716,Z7524,(R u102 Z291 102)⟩,⟨(R u93 Z1083 93),(R Z4772 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,(R (R Z5304 u60 60) u124 124),Z1825,Z1825⟩,⟨(R Z2654 u60 60),(R (R Z6299 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z500,(R Z4008 u8 8),Z500,Z500⟩,⟨Z1322,(R (R (R Z4898 u8 8) u60 60) u124 124),Z1322,Z1322⟩,⟨Z2156,(R (R Z5491 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2846,(R Z6614 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z611,Z4270,Z611,Z611⟩,⟨Z1425,Z5043,Z1425,Z1425⟩,⟨Z2273,(R (R Z5669 u60 60) u124 124),Z2273,Z2273⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7071 u16 16) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3284,(R (R Z7193 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z696,Z4342,Z696,Z696⟩,⟨(R Z1465 u124 124),Z5074,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2330 45),Z5738,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z177,Z3505,(R (R Z7446 u16 16) u80 80),Z177⟩,⟨(R u24 Z990 24),(R (R Z4682 u60 60) u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5204,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),Z6078,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3793,Z7692,(R u103 Z342 103)⟩,⟨(R u24 Z1151 24),(R Z4800 u8 8),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1858,(R (R Z5360 u60 60) u124 124),Z1858,Z1858⟩,⟨(R (R Z2755 u38 38) u62 62),Z6358,(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩⟩,⟨⟨Z536,Z4096,Z536,Z536⟩,⟨Z1354,Z4942,Z1354,Z1354⟩,⟨Z2193,Z5545,Z2193,Z2193⟩,⟨(R u113 Z2921 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3328,(R (R Z7298 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z774 u80 80),(R (R Z4411 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1494 93),Z5096,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),(R (R Z5783 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z193,Z3596,(R (R (R Z7467 u16 16) u80 80) u104 104),Z193⟩,⟨(R u24 Z1006 24),(R Z4733 u8 8),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u102 Z1749 102),Z5236,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2575,Z6162,Z2575,Z2575⟩⟩,⟨⟨Z429,Z3847,Z7748,Z429⟩,⟨Z1200,(R (R (R Z4823 u8 8) u60 60) u124 124),Z1200,Z1200⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R Z5412 u60 60) u124 124),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R u126 (R u102 Z2780 102) 126),Z6434,(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨Z559,Z4147,Z559,Z559⟩,⟨Z1381,Z4980,Z1381,Z1381⟩,⟨Z2229,Z5601,Z2229,Z2229⟩,⟨(R u126 Z2991 126),Z6832,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3388,(R Z7375 u104 104),(R u1 Z90 1)⟩,⟨Z908,(R (R Z4503 u60 60) u124 124),Z908,Z908⟩,⟨(R u93 Z1534 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R Z5870 u60 60) u124 124),(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩⟩,⟨⟨Z276,Z3645,Z7491,Z276⟩,⟨(R Z1038 u88 88),(R Z4754 u8 8),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1799,(R (R Z5265 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2613 113),Z6242,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z481,Z3886,(R Z7805 u104 104),Z481⟩,⟨(R u29 Z1261 29),(R Z4861 u8 8),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2084 45),Z5457,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2823 103),Z6562,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z585,Z4232,Z585,Z585⟩,⟨Z1409,Z5008,Z1409,Z1409⟩,⟨Z2251,(R (R Z5640 u60 60) u124 124),Z2251,Z2251⟩,⟨Z3045,Z6918,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3458,(R (R Z7414 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z960,Z4576,Z960,Z960⟩,⟨(R u93 Z1582 93),Z5174,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),Z6006,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z300,Z3724,Z7534,Z300⟩,⟨(R u24 Z1098 24),(R Z4780 u8 8),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1829,Z5316,Z1829,Z1829⟩,⟨Z2667,(R (R Z6311 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z504,(R Z4033 u8 8),Z504,Z504⟩,⟨Z1329,Z4905,Z1329,Z1329⟩,⟨Z2161,Z5498,Z2161,Z2161⟩,⟨Z2852,Z6651,Z2852,Z2852⟩⟩,⟨⟨Z615,Z4298,Z615,Z615⟩,⟨(R Z1437 u60 60),(R (R Z5048 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2281,Z5693,Z2281,Z2281⟩,⟨Z3211,Z7082,Z3211,Z3211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39767 ok39767)
