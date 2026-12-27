import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s41318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 7231952416195958210572) (lf 57349)) (node (lf 11745452171) (lf 139653010145347) (lf 8560181064089500958776) (lf 11745452171)) (node (lf 57729259970569) (lf 819754093865517108) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 1130522263792844822) (lf 15906726091) (lf 15906726091))) (node (node (lf 110511187370119) (lf 3219847) (lf 7969822180245194080270) (lf 110511187370119)) (node (lf 16174686383) (lf 1080973871933161544) (lf 9076861052532334362712) (lf 16174686383)) (node (lf 1071978770662473870) (lf 1135030263614505014) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17248952559) (lf 1062950677531951160) (lf 17248952559) (lf 17248952559))) (node (node (lf 86321931657349) (lf 783720904101576748) (lf 1153018271696814102) (lf 86321931657349)) (node (lf 135802102669463) (lf 131954281513072) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866687640) (lf 9372026965513663807564) (lf 123159866687640) (lf 123159866687640)) (node (lf 7986815065) (lf 140754334629998) (lf 7986815065) (lf 7986815065))) (node (node (lf 1368227) (lf 112163273834572) (lf 1153029267886997542) (lf 1368227)) (node (lf 516143) (lf 8855337969871575646252) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 1130511268005314572) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 9076590792574226530312) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3457357) (lf 1153030365653811212) (lf 1597587)) (node (lf 97318390292621) (lf 10470228052) (lf 9076897063737167347768) (lf 97318390292621)) (node (lf 15638012101) (lf 1008916279773954100) (lf 15638012101) (lf 15638012101)) (node (lf 139104396091597) (lf 1130522264732368932) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 42334217674763) (lf 10470228035) (lf 8707754993589701623822) (lf 42334217674763)) (node (lf 8929043885775664726162) (lf 1135024764043100246) (lf 1153055660864077932) (lf 8929043885775664726162)) (node (lf 48933972369477) (lf 1135019269169315916) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 1062957274601717828) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879251) (lf 1135001675037114412) (lf 9076897045045469675542) (lf 118207768879251)) (node (lf 12953526455) (lf 15033663572) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 1135039062526099568) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 6051171642093026263048) (lf 2089211) (lf 2089211))) (node (node (lf 10846928735012479320070) (lf 139650862661699) (lf 1153055656166457382) (lf 10846928735012479320070)) (node (lf 9445602264933595545776) (lf 9372026947921477763116) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852564517) (lf 140754333827084) (lf 7852564517) (lf 7852564517)) (node (lf 3522835) (lf 7969885227341442498568) (lf 3522835) (lf 3522835)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 6124994650483552600078) (lf 10000375941)) (node (lf 1433647) (lf 105564794454062) (lf 9003056050843736145988) (lf 1433647)) (node (lf 59928551710789) (lf 9371909858729212428340) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438291503) (lf 1130512369261789222) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 122891) (lf 131952335323248) (lf 1153051256509267982) (lf 122891)) (node (lf 101716973740181) (lf 123156846313516) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 1144052856703139964) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576181) (lf 1098987171132375110) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 119307280507017) (lf 1144009973803499566) (lf 7969876235535350530084) (lf 119307280507017)) (node (lf 1548467) (lf 7527055302971760164908) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 828747552714588168) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513899808129212) (lf 8707529810309797806088) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12416508069) (lf 1144024264971190339) (lf 9076680886557006659632) (lf 12416508069)) (node (lf 97926681115943860034904130) (lf 918839888777412654) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274535) (lf 1130522263255973902) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 9003074032256896827400) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 7305658328797149446158) (lf 4765048839)) (node (lf 7010555477762724118670) (lf 123157517369398) (lf 9076843028238220197958) (lf 7010555477762724118670)) (node (lf 15906611405) (lf 7896107283534492270646) (lf 15906611405) (lf 15906611405)) (node (lf 9372026984762366017710) (lf 972874286937866288) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1204243) (lf 112161126056012) (lf 8707836061681529323540) (lf 1204243)) (node (lf 1499191) (lf 963869286773473332) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 1144037464077221960) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310421719) (lf 1130533264412213352) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 121506572181645) (lf 900819991971561526) (lf 1153051257985663012) (lf 121506572181645)) (node (lf 4094074925) (lf 7379517379178834346028) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490649) (lf 1107970729612066824) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304359002353) (lf 1153011673687425032) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15637881009) (lf 131952334995540) (lf 9076843016143592292400) (lf 15637881009)) (node (lf 127008023060679) (lf 8855355985369596788782) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 1130511268542185492) (lf 15503777959) (lf 15503777959)) (node (lf 3391797) (lf 6493992581253686394892) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 8707691942095406694412) (lf 1138821)) (node (lf 1417261) (lf 1135039060579942512) (lf 8707836081472738623544) (lf 1417261)) (node (lf 12101532535098123517960) (lf 9297978767246163886132) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1941613) (lf 1130534358420930582) (lf 1941613) (lf 1941613))) (node (node (lf 13490135177) (lf 3441021) (lf 9002839848374808018958) (lf 13490135177)) (node (lf 132504104607917) (lf 963882480644571212) (lf 9076897081329353392216) (lf 132504104607917)) (node (lf 1843401) (lf 9372080996614564446262) (lf 1843401) (lf 1843401)) (node (lf 132507057856689) (lf 1130537659237564472) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 702645114753925252) (lf 810742495423397932) (lf 7969876227838769135638) (lf 702645114753925252)) (node (lf 135801968320663) (lf 109961632448584) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 131956428636244) (lf 778333) (lf 778333)) (node (lf 7852597305) (lf 140753998405750) (lf 7852597305) (lf 7852597305))) (node (node (lf 55528894341157) (lf 117660630409302) (lf 8781541983078813581350) (lf 55528894341157)) (node (lf 12953575599) (lf 1008918478260371500) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 1130522263121756172) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 7969822176946659196936) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 9076770938758344933388) (lf 1409359877)) (node (lf 97318390243469) (lf 138548935327868) (lf 8560181070686570725444) (lf 97318390243469)) (node (lf 128106595131529) (lf 918833285667848244) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590573) (lf 1071946881670430756) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835723) (lf 98966986489908) (lf 8560262105793049591822) (lf 112711552835723)) (node (lf 29140480991253) (lf 139653010358398) (lf 1153056760509939822) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 131954281152596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 1130537660042870852) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145171) (lf 810743601377476654) (lf 7231916400593078714404) (lf 118209782145171)) (node (lf 106115288703129) (lf 123159664885846) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728715) (lf 129752774959212) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347548) (lf 7231763262812585050120) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88859811120685952352403462) (lf 109956800512067) (lf 8560118009296671146032) (lf 88859811120685952352403462)) (node (lf 1153027620096901296) (lf 810743596075876398) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638241477) (lf 738675560569667598) (lf 15638241477) (lf 15638241477)) (node (lf 3277079) (lf 9002902895471056437256) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 7305586271203111387150) (lf 13221666949)) (node (lf 61026049810471) (lf 963865987970154542) (lf 1153051260133146692) (lf 61026049810471)) (node (lf 12249052438445024641036) (lf 9298239976024551850036) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194347) (lf 1071947981182058534) (lf 16175194347) (lf 16175194347))) (node (node (lf 95667109314694) (lf 139651064201342) (lf 1153055654555844622) (lf 95667109314694)) (node (lf 101716973625493) (lf 105564794486830) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 8855355999663247949896) (lf 122610110881991) (lf 122610110881991)) (node (lf 138554908754100) (lf 140750777180230) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 119309428007061) (lf 98966985932852) (lf 8560181053094384680996) (lf 119309428007061)) (node (lf 1564851) (lf 8855220876281263800364) (lf 1564851) (lf 1564851)) (node (lf 1135030266232406172) (lf 891797947497889800) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 14093884496544902398014) (lf 7305586267904576503816) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11879637129) (lf 123158993854540) (lf 8707755012281399296048) (lf 11879637129)) (node (lf 1026932878649893058) (lf 1080969475363045422) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7986798663) (lf 1130533258372415502) (lf 7986798663) (lf 7986798663)) (node (lf 3375405) (lf 9076870015751124008968) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355786375) (lf 3408241) (lf 1153012773601722382) (lf 13355786375)) (node (lf 8781505959783715618958) (lf 109964048924744) (lf 1153051260267364422) (lf 8781505959783715618958)) (node (lf 8707854107422429315212) (lf 9371846809433940754486) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913457) (lf 1062946279485440048) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013707411) (lf 13087506516) (lf 6493992586751244533782) (lf 12013707411)) (node (lf 65424767508503) (lf 105565331357750) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 963882476215369804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323383) (lf 140754334580840) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 990895282651873420) (lf 123157516673078) (lf 7305703377987562766374) (lf 990895282651873420)) (node (lf 12953559213) (lf 9297978762848117375020) (lf 12953559213) (lf 12953559213)) (node (lf 17248821469) (lf 698136016963354636) (lf 17248821469) (lf 17248821469)) (node (lf 141304358904001) (lf 7305658325498614562824) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1044936280432230564) (lf 123159664312387) (lf 1153052358302613552) (lf 1044936280432230564)) (node (lf 15503777927) (lf 1135002771931168814) (lf 15503777927) (lf 15503777927)) (node (lf 7584161865) (lf 1062934734143586324) (lf 7584161865) (lf 7584161865)) (node (lf 3424567) (lf 9002749775282748817420) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 7969876222341210996748) (lf 1138823)) (node (lf 59926672416805) (lf 1144052852273938499) (lf 1153040264211398712) (lf 59926672416805)) (node (lf 110514274869385) (lf 105565196550196) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792233005) (lf 1130494776941264932) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9597722763) (lf 3359103) (lf 7969876223440722624526) (lf 9597722763)) (node (lf 3691421747) (lf 1144026465739718732) (lf 9076861061328427384936) (lf 3691421747)) (node (lf 16174915785) (lf 123158725656648) (lf 16174915785) (lf 16174915785)) (node (lf 17248952553) (lf 891820488761327684) (lf 17248952553) (lf 17248952553))) (node (node (lf 810733705035423876) (lf 918828892922937388) (lf 9002902903167637831702) (lf 810733705035423876)) (node (lf 9076626847213796245654) (lf 1135017067730141256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007711) (lf 1144046255204073556) (lf 1007711) (lf 1007711)) (node (lf 1693418338862825528) (lf 6789032397843495747592) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10773348927598900822020) (lf 15033958467) (lf 8781623047872106397734) (lf 10773348927598900822020)) (node (lf 17114325167) (lf 1135001672419541036) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 1130533258238197772) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 7305793433487435923464) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 9003074034455920082956) (lf 4630618117)) (node (lf 130304812884133) (lf 900814493675225132) (lf 1153030369411907652) (lf 130304812884133)) (node (lf 128107668906121) (lf 9371864822732938641460) (lf 128107668906121) (lf 128107668906121)) (node (lf 8855504637150434525356) (lf 1130538757407031332) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552966797) (lf 12886147139) (lf 9076770939857856561166) (lf 112711552966797)) (node (lf 64325255864341) (lf 783720903631814700) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726246480931749908) (lf 1080981571198910550) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852679221) (lf 972886381565771846) (lf 7852679221) (lf 7852679221))) (node (node (lf 963870386017198226) (lf 105564793757742) (lf 8707655926492527198244) (lf 963870386017198226)) (node (lf 516157) (lf 131956428996720) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 698140414741495816) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 8781289765007005958152) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12282290311) (lf 123158724673603) (lf 9076626843361478115376) (lf 12282290311)) (node (lf 680003) (lf 864791195690647598) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 792718756098211854) (lf 15906676901) (lf 15906676901)) (node (lf 3490079) (lf 8707836055084459556872) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3178857) (lf 7231862345302922264590) (lf 1006706695)) (node (lf 91277957880799342247591950) (lf 1144009973065302062) (lf 8560262136579375169606) (lf 91277957880799342247591950)) (node (lf 12249124504285601103884) (lf 918839889314283574) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 17114734831) (lf 140748629696550) (lf 17114734831) (lf 17114734831))) (node (node (lf 122889) (lf 95668451639342) (lf 8707655917696434176020) (lf 122889)) (node (lf 134702859460757) (lf 963865988238589998) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415255) (lf 1080973869248577608) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 1062968269717995608) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850667668) (lf 123157382455348) (lf 1153030367264423972) (lf 972878684850667668)) (node (lf 1466539) (lf 7379508371979579588652) (lf 1466539) (lf 1466539)) (node (lf 1040479) (lf 1044920334828765192) (lf 1040479) (lf 1040479)) (node (lf 141304358953151) (lf 6125057697579801018376) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 15637733513) (lf 1080976073842098252) (lf 1153030368069730352) (lf 15637733513)) (node (lf 1026932878448541828) (lf 7896107279136445759534) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577798375) (lf 1107970730014720014) (lf 16577798375) (lf 16577798375)) (node (lf 3359023) (lf 6789041407241773760524) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3424627) (lf 8560081961807954444302) (lf 11208417415)) (node (lf 62125695688749) (lf 15033958552) (lf 1153056757825585222) (lf 62125695688749)) (node (lf 1827015) (lf 9298077847537477845046) (lf 1827015) (lf 1827015)) (node (lf 1657386792662171696) (lf 1107982275759226928) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14161436819) (lf 15033983132) (lf 6494001593950499291158) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 123157517402166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401673) (lf 1144026463994544204) (lf 5973401673) (lf 5973401673)) (node (lf 1144050111280365750) (lf 1130537662727225452) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 778255) (lf 1144014371850010678) (lf 1153018272770555942) (lf 778255)) (node (lf 12685058205) (lf 963875884916981804) (lf 12685058205) (lf 12685058205)) (node (lf 106994141370981130044981282) (lf 1130493675819008012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224555201) (lf 6789194527430081380360) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1044936280432214152) (lf 1144031961552699459) (lf 7305793459875714990136) (lf 1044936280432214152)) (node (lf 48933166964805) (lf 9298122879135705120814) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257865) (lf 140754333892628) (lf 15638257865) (lf 15638257865)) (node (lf 3277113) (lf 7231916387398939181068) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204363) (lf 3457353) (lf 7969885229540465754124) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 100066028355638) (lf 9003074058645175894072) (lf 90673421238059478307651620)) (node (lf 128107668906183) (lf 1135012671294242868) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104127639757) (lf 882795697320525860) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624270987) (lf 3473791) (lf 9076680867865308987406) (lf 13624270987)) (node (lf 16308936883) (lf 138548666662996) (lf 1153056760107286632) (lf 16308936883)) (node (lf 5839167571) (lf 112163071623244) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107210014896) (lf 1130522266879852612) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5838659591) (lf 123156845584428) (lf 9076770944255903072278) (lf 5838659591)) (node (lf 3825655861) (lf 123158993797196) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 1144037465016746070) (lf 1810643) (lf 1810643)) (node (lf 1024123) (lf 9076428662987640897544) (lf 1024123) (lf 1024123))) (node (node (lf 12148056197) (lf 131954483134576) (lf 9076861025044543668262) (lf 12148056197)) (node (lf 141300197728441) (lf 9298122878036193493036) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258149) (lf 1130537656284774412) (lf 7047258149) (lf 7047258149)) (node (lf 3375377) (lf 8781532959386884407304) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 1153055654421626892) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 1080958478770372652) (lf 9002983993249698086980) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 1135006070466052148) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 1130504672680280102) (lf 1957999) (lf 1957999))) (node (node (lf 918828892453707914) (lf 10201235523) (lf 9003056021156922195982) (lf 918828892453707914)) (node (lf 93091568007182266614972436) (lf 900814493943660588) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106488855) (lf 138553499058300) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564565) (lf 1062958374113345606) (lf 7852564565) (lf 7852564565))) (node (node (lf 84122774184073) (lf 123158389964846) (lf 1153018272636338212) (lf 84122774184073)) (node (lf 516139) (lf 6641611587432091074604) (lf 516139) (lf 516139)) (node (lf 8389369941) (lf 747682759421771784) (lf 8389369941) (lf 8389369941)) (node (lf 141304224653501) (lf 6051198663690790535176) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 127005875364007) (lf 1135017068199903304) (lf 8560172052492199690288) (lf 127005875364007)) (node (lf 1728707) (lf 1008906383766503470) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 1130511268139532302) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260709) (lf 1153040260990173192) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3195245) (lf 1153011674090078222) (lf 2617368583)) (node (lf 105015240155303) (lf 1080962876816883764) (lf 9076770970644182138950) (lf 105015240155303)) (node (lf 130305886871693) (lf 1080969475899916342) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943791) (lf 882802294390292528) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288440841) (lf 12886179907) (lf 7969885233938512265236) (lf 3288440841)) (node (lf 9002857885867424759956) (lf 1144009973333737518) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 9298122893429356281928) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800663) (lf 1130538760896692312) (lf 8523800663) (lf 8523800663))) (node (node (lf 1286299) (lf 1144013272338382900) (lf 9002983975657512042532) (lf 1286299)) (node (lf 2056363) (lf 8855247897879028072492) (lf 2056363) (lf 2056363)) (node (lf 1827031) (lf 1071941932593037320) (lf 1827031) (lf 1827031)) (node (lf 9445881521099734106302) (lf 7305649318299359805448) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12416491657) (lf 1144026463994478659) (lf 9002983982254581809200) (lf 12416491657)) (node (lf 12027736542807803314182) (lf 9371846805035894243374) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911047) (lf 1130494775867523092) (lf 16040911047) (lf 16040911047)) (node (lf 3211569) (lf 8707502790911056789516) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3424633) (lf 9076590795872761413646) (lf 1122313)) (node (lf 11879702701) (lf 918844285347528776) (lf 9076843038133824847960) (lf 11879702701)) (node (lf 1826959) (lf 1008923976489680950) (lf 1826959) (lf 1826959)) (node (lf 141303419363565) (lf 1130511270958104632) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10182981059645083369476) (lf 138548935098435) (lf 7305703369191469744150) (lf 10182981059645083369476)) (node (lf 105015777091751) (lf 112163072213068) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509721) (lf 1080987069562355788) (lf 123709622509721) (lf 123709622509721)) (node (lf 9372058511608756486326) (lf 1130537662861443182) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 303139) (lf 109964048269379) (lf 7305793449980110340134) (lf 303139)) (node (lf 16980091037) (lf 1144019870012129324) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 1130500272888872972) (lf 1876163) (lf 1876163)) (node (lf 1157564759124213952) (lf 8560081958509419560968) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 3154468875) (lf 138553498820732) (lf 9002893914660080746552) (lf 3154468875)) (node (lf 48933166964745) (lf 9298239972726016966702) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080992019110461640) (lf 1130504671606538262) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506491) (lf 8707655913298387664908) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 7305739392490930634764) (lf 155653)) (node (lf 15772016811) (lf 139653010710654) (lf 9002902921859335503928) (lf 15772016811)) (node (lf 57730333745161) (lf 7896026217641687826484) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 1044920335768289302) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004103) (lf 3375485) (lf 8560117990604973473806) (lf 13490004103)) (node (lf 132504104607919) (lf 1135017067461705800) (lf 1153051261475323992) (lf 132504104607919)) (node (lf 1679561) (lf 1144037462869262390) (lf 1679561) (lf 1679561)) (node (lf 16175194289) (lf 1130533261190987832) (lf 16175194289) (lf 16175194289))) (node (node (lf 99516339658901) (lf 783720897659125804) (lf 7969822184643240591382) (lf 99516339658901)) (node (lf 135801968418983) (lf 138551351279740) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311374549144) (lf 9372081008709192351820) (lf 119311374549144) (lf 119311374549144)) (node (lf 7986815033) (lf 1130538762775740532) (lf 7986815033) (lf 7986815033))) (node (node (lf 1400995) (lf 12886237268) (lf 7969885243834116915238) (lf 1400995)) (node (lf 8523341871) (lf 9298059827641410191404) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 891797947766325260) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 1153018270757289992) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 8560262104693537964044) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 117658214400086) (lf 1153055657374416952) (lf 95119232770189)) (node (lf 13490495625) (lf 8855337974269622157364) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091565) (lf 1130531060825522212) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5167751181) (lf 13087506584) (lf 9002902898769591320590) (lf 5167751181)) (node (lf 1482805) (lf 1144031963297857622) (lf 1153056760375722092) (lf 1482805)) (node (lf 64327403610181) (lf 1144026468424073292) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 1130533261996294212) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834823) (lf 1135001672419401772) (lf 6494001601647080685604) (lf 100615582834823)) (node (lf 106115288719513) (lf 131951865233492) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827019) (lf 1144046261780856944) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 6124958618387998687240) (lf 2056435) (lf 2056435))) (node (node (lf 10847144912193109418018) (lf 139651064529022) (lf 7231952435987167510576) (lf 10847144912193109418018)) (node (lf 1153027620231151800) (lf 9372080991117006307372) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 698139315632504846) (lf 6778560549) (lf 6778560549)) (node (lf 3195157) (lf 8560181037701221892104) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 6493929531958414721038) (lf 11074117765)) (node (lf 26941189316623) (lf 900815593186852910) (lf 1153049061109858372) (lf 26941189316623)) (node (lf 42336231399437) (lf 1080987067951743028) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503521126143666995246) (lf 1130522264866586662) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 385039) (lf 138548666662947) (lf 9003083042754686468110) (lf 385039)) (node (lf 99517816152213) (lf 1080958479038808108) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 918844280784126024) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664461493) (lf 1130537660177088582) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119309428007063) (lf 105565197197364) (lf 9002893903664964468772) (lf 119309428007063)) (node (lf 1548459) (lf 783720898799976492) (lf 1548459) (lf 1548459)) (node (lf 16980353229) (lf 1130504670667014152) (lf 16980353229) (lf 16980353229)) (node (lf 9335178535360133824700) (lf 8781316786604770230280) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11208532105) (lf 1144024269602144328) (lf 1153029268558086192) (lf 11208532105)) (node (lf 97926681079912863791333380) (lf 105564793897006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 1044920335231418382) (lf 7986864231) (lf 7986864231)) (node (lf 3260711) (lf 9076861008551869251592) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9597689991) (lf 3309935) (lf 7969741115451901263886) (lf 9597689991)) (node (lf 8781505959783715651750) (lf 1080963976328511542) (lf 1153049061244076102) (lf 8781505959783715651750)) (node (lf 14832738445) (lf 1008916279908171830) (lf 14832738445) (lf 14832738445)) (node (lf 1974385) (lf 1130522265537675312) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 112160655638595) (lf 9003074038853966594068) (lf 1543675923)) (node (lf 31339772796967) (lf 123157383184436) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571222) (lf 9298239987019668127816) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310421687) (lf 1130534363923857512) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 846763051944411276) (lf 900827140072210486) (lf 1153055656032239652) (lf 846763051944411276)) (node (lf 8389107765) (lf 7527091331768779194412) (lf 8389107765) (lf 8389107765)) (node (lf 17248821471) (lf 1130538755527983112) (lf 17248821471) (lf 17248821471)) (node (lf 141304359002337) (lf 6494001586253917896712) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15637815433) (lf 138549404860500) (lf 9003074054247129382960) (lf 15637815433)) (node (lf 118210990497927) (lf 9298077843139431333934) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266164902) (lf 1130512368053829652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424565) (lf 6789140486433576091660) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 9002839847275296391180) (lf 1204357)) (node (lf 26941055131685) (lf 1144046257687216240) (lf 8781623057767711047736) (lf 26941055131685)) (node (lf 13490512069) (lf 9371765743541136310324) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930637) (lf 1130537656955863062) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 900803497552822404) (lf 3473789) (lf 9076626824669780443150) (lf 900803497552822404)) (node (lf 16174817457) (lf 123158993764428) (lf 1153055659521900632) (lf 16174817457)) (node (lf 1974473) (lf 918844288031883336) (lf 1974473) (lf 1974473)) (node (lf 17248952557) (lf 1130538758749208632) (lf 17248952557) (lf 17248952557))) (node (node (lf 810733705035423890) (lf 819749701120606252) (lf 9076680872263355498518) (lf 810733705035423890)) (node (lf 7010591510958326464662) (lf 963880281889751112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 138553498501204) (lf 761939) (lf 761939)) (node (lf 7852466233) (lf 140754334695542) (lf 7852466233) (lf 7852466233))) (node (node (lf 10773132750418740527108) (lf 117660629778499) (lf 1153030367398641702) (lf 10773132750418740527108)) (node (lf 17114341567) (lf 9371864818334892130348) (lf 17114341567) (lf 17114341567)) (node (lf 1990851) (lf 1044920335097200652) (lf 1990851) (lf 1990851)) (node (lf 3449251) (lf 8781478916191355863048) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 3473749) (lf 8707908114877520871436) (lf 2483101701)) (node (lf 130304007577765) (lf 139648446955646) (lf 8707755023276515573828) (lf 130304007577765)) (node (lf 15638143177) (lf 1008918478797242420) (lf 15638143177) (lf 15638143177)) (node (lf 139104127393965) (lf 1130534359360454692) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95118293049477) (lf 100066498117686) (lf 8707836058382994440206) (lf 95118293049477)) (node (lf 64324987412517) (lf 1135039057694261360) (lf 1153056760912593012) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 138551351017556) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16309182643) (lf 1130538759554515012) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782145159) (lf 819750800632234030) (lf 7305703376888051138596) (lf 118209782145159)) (node (lf 12416622745) (lf 1080981568782991446) (lf 12416622745) (lf 12416622745)) (node (lf 2056403) (lf 698134917183275016) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347516) (lf 7305550239107557474312) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12282355879) (lf 963880277192015939) (lf 8707691961886615994416) (lf 12282355879)) (node (lf 565315) (lf 1008905284254859310) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1130493675953225742) (lf 15638241445) (lf 15638241445)) (node (lf 3359007) (lf 9076689871766028861448) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221798021) (lf 3195235) (lf 9076473702282449567758) (lf 13221798021)) (node (lf 61026049777679) (lf 123156980498478) (lf 1153052359644790852) (lf 61026049777679)) (node (lf 12249124496039062568972) (lf 9372026952319524274228) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140203907735783) (lf 1130534359494672422) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1006739465) (lf 94568940011564) (lf 1153056754067488782) (lf 1006739465)) (node (lf 134702591025317) (lf 900815593455288366) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653084887) (lf 9298077857433082495048) (lf 135804653084887) (lf 135804653084887)) (node (lf 134706416615604) (lf 140754334302278) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 119309428007049) (lf 107214463991860) (lf 8707755005684329529380) (lf 119309428007049)) (node (lf 1564843) (lf 9297942734051098345516) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 1130512367248523272) (lf 1826911) (lf 1826911)) (node (lf 14093884496544365527102) (lf 8707538817509052563464) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15637815463) (lf 123158993141827) (lf 8781541988576371720240) (lf 15637815463)) (node (lf 918844288368394372) (lf 1144019870146347054) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986798631) (lf 1071941932995690510) (lf 7986798631) (lf 7986798631)) (node (lf 3391789) (lf 9076897037348888281096) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10134610055) (lf 3457393) (lf 6789194530728616263694) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 112163072180300) (lf 1153052359779008582) (lf 8781505959233624260750)) (node (lf 1663175) (lf 918834385179476022) (lf 1663175) (lf 1663175)) (node (lf 62129722695729) (lf 1071953478740197424) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161191059) (lf 117658213859395) (lf 7305649325995941199894) (lf 14161191059)) (node (lf 30239992635415) (lf 900819991501799478) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 123158993207372) (lf 1777753) (lf 1777753)) (node (lf 140204310192311) (lf 1071986464089030764) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8117414155484147122316) (lf 123158390030390) (lf 7969786164642314584102) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 900825490133680172) (lf 12953559197) (lf 12953559197)) (node (lf 17248821465) (lf 698139315498287116) (lf 17248821465) (lf 17248821465)) (node (lf 141304358772929) (lf 7969741112153366380552) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1044931881714614408) (lf 1080981569252753494) (lf 9076897059339120836656) (lf 1044931881714614408)) (node (lf 127008023044231) (lf 1144009971320127534) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282160193960349040712) (lf 1098963531162615828) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473719) (lf 7969741114352389636108) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 8560172032700990390284) (lf 1204359)) (node (lf 59926672416781) (lf 1144052856904466556) (lf 9003056044246666379320) (lf 59926672416781)) (node (lf 14564270279) (lf 963875885453852724) (lf 14564270279) (lf 14564270279)) (node (lf 110016382146554406048989228) (lf 792723704772952100) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476770955) (lf 3383707) (lf 8560172033800502018062) (lf 11476770955)) (node (lf 3557187603) (lf 117657945423956) (lf 1153051262549065832) (lf 3557187603)) (node (lf 16175079629) (lf 1080973874617516104) (lf 16175079629) (lf 16175079629)) (node (lf 141303419314353) (lf 891820486613844036) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1237015) (lf 918841537910636588) (lf 1153030366324899862) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1144024266984898632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 1144052852273938516) (lf 680011) (lf 680011)) (node (lf 1693418338862694456) (lf 7969624018563054534664) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 12148121765) (lf 15033983168) (lf 9002983976757023670310) (lf 12148121765)) (node (lf 1144019871287656622) (lf 1144008871808499756) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7315726437) (lf 1071941932861472780) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 7969876220142187741192) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 9076861010750892507148) (lf 2483200005)) (node (lf 130303739076749) (lf 94568201224236) (lf 8560262135479863541828) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 963869282075836468) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9298240007368015970476) (lf 140754334023716) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 774704907278172292) (lf 13087801496) (lf 1153040261392826382) (lf 774704907278172292)) (node (lf 64324987297813) (lf 810742501396086828) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 1135024766727454806) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727329415253) (lf 1130522267014070342) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7896026202252887867526) (lf 900827139535339566) (lf 8781442902787499622436) (lf 7896026202252887867526)) (node (lf 499763) (lf 138553498763388) (lf 499763) (lf 499763)) (node (lf 9224371956932425629850) (lf 1130485978969063432) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224719085) (lf 9002650693891923230728) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15503646887) (lf 123158725681224) (lf 1153022671488221232) (lf 15503646887)) (node (lf 1614019) (lf 7379517380278345973806) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1130504671069667342) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 8781623031379431981064) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3211625) (lf 7305649321597894688782) (lf 1543577607)) (node (lf 91277957943850287122169870) (lf 819754098428919860) (lf 8707836089169320017990) (lf 91277957943850287122169870)) (node (lf 13758980293) (lf 105565330767926) (lf 13758980293) (lf 13758980293)) (node (lf 140203907735727) (lf 140754334040102) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3288457225) (lf 107214061928494) (lf 9002803822876323872788) (lf 3288457225)) (node (lf 134702322458773) (lf 123156980531246) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164807) (lf 1135017065582329928) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523800691) (lf 1130533263338471512) (lf 8523800691) (lf 8523800691))) (node (node (lf 7969822186296669536392) (lf 123158390014004) (lf 8560262117887677497380) (lf 7969822186296669536392)) (node (lf 1466523) (lf 7527082324569524437036) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 1130531058946473992) (lf 15101321431) (lf 15101321431)) (node (lf 141304358887647) (lf 6493992579054663139336) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12416589989) (lf 1135019267223158860) (lf 8560262124484747264048) (lf 12416589989)) (node (lf 1630279) (lf 1008916279371300910) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 1130538755930636302) (lf 15638257863) (lf 15638257863)) (node (lf 3408175) (lf 7231763265011608305676) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 8707655914397899292686) (lf 13355901063)) (node (lf 7583703087) (lf 131954281480304) (lf 8707908156658962727000) (lf 7583703087)) (node (lf 1958087) (lf 123157516812342) (lf 1958087) (lf 1958087)) (node (lf 1657386792662138928) (lf 1130538758212337712) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7748434236364146507923) (lf 131952335356016) (lf 7305658333195195957270) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 1080963976596946998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 1008923977966075980) (lf 5973385289) (lf 5973385289)) (node (lf 1144050111280234678) (lf 1108015261108060268) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 4228046863) (lf 1144021519950659638) (lf 7969822193439333613606) (lf 4228046863)) (node (lf 16980091061) (lf 123158188621868) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 747682759690207244) (lf 1892581) (lf 1892581)) (node (lf 141303419248833) (lf 7231916385199915925512) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1400875) (lf 131956429054064) (lf 7969876246530466807864) (lf 1400875)) (node (lf 57729259987013) (lf 1080987067549089838) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145189) (lf 1130494776001740822) (lf 16175145189) (lf 16175145189)) (node (lf 3359035) (lf 7305703363693911605260) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335435) (lf 3375437) (lf 8560181039900245147660) (lf 1335435)) (node (lf 90673421184014633310388236) (lf 12886179992) (lf 9076861034940148318264) (lf 90673421184014633310388236)) (node (lf 119310502125705) (lf 1144019870549000244) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127639725) (lf 1130511269615927332) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 1153029266276384782) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 139648178307156) (lf 9076870070726705397868) (lf 12282388627)) (node (lf 16309215443) (lf 963882483328925772) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 1044942876092203076) (lf 1990771) (lf 1990771))) (node (node (lf 5838921751) (lf 123158389948460) (lf 8707908120375079010326) (lf 5838921751)) (node (lf 171527639580724) (lf 1080976071224852556) (lf 171527639580724) (lf 171527639580724)) (node (lf 1810635) (lf 9298239994716249522262) (lf 1810635) (lf 1810635)) (node (lf 1040507) (lf 1152998479547695112) (lf 1040507) (lf 1040507))) (node (node (lf 15369412773) (lf 138551351337084) (lf 1153051258119880742) (lf 15369412773)) (node (lf 141300197728433) (lf 1080987067414872108) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315693637) (lf 1107970729880502284) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 9002893888271801679880) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 1153056753933271052) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 1135001674298916908) (lf 9076770969544670511172) (lf 8707709976289488486540)) (node (lf 1925323) (lf 1144013269855010868) (lf 1925323) (lf 1925323)) (node (lf 69826572574827) (lf 882796796832153638) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7527046286980775231620) (lf 15033630755) (lf 9076842997451894620174) (lf 7527046286980775231620)) (node (lf 93091568025196665124454420) (lf 918828892453175340) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426915254295) (lf 139653010686078) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852564533) (lf 1130533262130511942) (lf 7852564533) (lf 7852564533))) (node (node (lf 101715094462613) (lf 1080959579020197934) (lf 7969822192339821985828) (lf 101715094462613)) (node (lf 417835) (lf 6715398563727063498796) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 1130494775062216712) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131228) (lf 6124985639985762959368) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 127005338427527) (lf 1135017065582231619) (lf 8707746005082144538672) (lf 127005338427527)) (node (lf 1613893) (lf 8855256906177794457646) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 891797947900542990) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 8707908112678497615880) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 6494001589552452780046) (lf 4764852231)) (node (lf 97318524477583) (lf 105565331324982) (lf 1153040265150922822) (lf 97318524477583)) (node (lf 14832738501) (lf 1135012671428460598) (lf 14832738501) (lf 14832738501)) (node (lf 17114718439) (lf 1130511270421233712) (lf 17114718439) (lf 17114718439))) (node (node (lf 401421) (lf 13087801500) (lf 8560181044298291658772) (lf 401421)) (node (lf 9002839869819446395028) (lf 900818891990171700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068439) (lf 9371909869724328706120) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800631) (lf 140751985139800) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269907) (lf 1144021519816441908) (lf 9076770951952484466724) (lf 1269907)) (node (lf 2056347) (lf 9297969755648862617644) (lf 2056347) (lf 2056347)) (node (lf 17114587351) (lf 1130534357481406472) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099733975230) (lf 7969732104954111623176) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15637880997) (lf 117653516222531) (lf 9076770958549554233392) (lf 15637880997)) (node (lf 98531217821732469624815622) (lf 918829987132964910) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 792718756500865044) (lf 16040911015) (lf 16040911015)) (node (lf 3244337) (lf 9076437672385918910476) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4899020805) (lf 3449251) (lf 1153018271159943182) (lf 4899020805)) (node (lf 106114751783085) (lf 109961364013128) (lf 1153049062452035672) (lf 106114751783085)) (node (lf 1958031) (lf 8855401025763917086774) (lf 1958031) (lf 1958031)) (node (lf 16175194349) (lf 1130512370469748792) (lf 16175194349) (lf 16175194349))) (node (node (lf 86321931657363) (lf 138551552606332) (lf 7969786155846221561878) (lf 86321931657363)) (node (lf 135802505339063) (lf 12886179924) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441666201) (lf 1135030265090900044) (lf 119311441666201) (lf 119311441666201)) (node (lf 7986913385) (lf 1108016360619688046) (lf 7986913385) (lf 7986913385))) (node (node (lf 319523) (lf 109964250579016) (lf 7969876236634862157862) (lf 319523)) (node (lf 4228309039) (lf 900814489111822380) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 828747552983023628) (lf 1876131) (lf 1876131)) (node (lf 1157564758318907584) (lf 8707655911099364409352) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 11745468587) (lf 138553498501187) (lf 9076680890955053170744) (lf 11745468587)) (node (lf 57729259986953) (lf 9372080992216517935150) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 882790749182656534) (lf 1925227) (lf 1925227)) (node (lf 3522875) (lf 9002803818478277361676) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 7969822179145682452492) (lf 77978150488493595035746308)) (node (lf 15771984011) (lf 1135039058432458864) (lf 1153030368606601272) (lf 15771984011)) (node (lf 12101532535098123534404) (lf 1008906384169156660) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040943787) (lf 1130531059885998102) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268778629) (lf 3391869) (lf 8707691943194918322190) (lf 10268778629)) (node (lf 12953460909) (lf 1144024266716463176) (lf 9076870059731589120088) (lf 12953460909)) (node (lf 1843405) (lf 9298239977124063477814) (lf 1843405) (lf 1843405)) (node (lf 141303419347177) (lf 1130534360702631992) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 99516071190661) (lf 878297596391964716) (lf 8560117995003019984918) (lf 99516071190661)) (node (lf 135801968418967) (lf 139650862907518) (lf 135801968418967) (lf 135801968418967)) (node (lf 1008925627905540248) (lf 123159664312404) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986683961) (lf 140753864188020) (lf 7986683961) (lf 7986683961))) (node (node (lf 1466531) (lf 12885590083) (lf 8560181054193896308774) (lf 1466531)) (node (lf 1040447) (lf 9371846803936382615596) (lf 1040447) (lf 1040447)) (node (lf 1990891) (lf 1130512367516958732) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 7231952413996934955016) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3375445) (lf 8707836057283482812428) (lf 1089541)) (node (lf 130303739125925) (lf 15033663640) (lf 1153056756886061112) (lf 130303739125925)) (node (lf 128107668906181) (lf 9298059832039456702516) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057627309) (lf 1062939682415673380) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 95118293049483) (lf 94568939978796) (lf 9076689875064563744782) (lf 95118293049483)) (node (lf 31339638579237) (lf 131956428963952) (lf 9076897093423981297774) (lf 31339638579237)) (node (lf 48933972254741) (lf 117660629778516) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 1071964473856475204) (lf 16443662515) (lf 16443662515))) (node (node (lf 118207768879239) (lf 1135014320024813612) (lf 7969741127546529169444) (lf 118207768879239)) (node (lf 12416639129) (lf 138548935098452) (lf 12416639129) (lf 12416639129)) (node (lf 2056415) (lf 1144052858850623612) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 6493893499862860808200) (lf 2056427) (lf 2056427))) (node (node (lf 10847144907794593103878) (lf 918844280247222339) (lf 7305739412282139934768) (lf 10847144907794593103878)) (node (lf 1153027620231151792) (lf 864790096179003438) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906709733) (lf 698140415144149006) (lf 15906709733) (lf 15906709733)) (node (lf 3277077) (lf 8707754990291166740488) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 6789077437138304417806) (lf 13221601413)) (node (lf 61026184060967) (lf 918829991696367662) (lf 9003074065242245660740) (lf 61026184060967)) (node (lf 59928551661581) (lf 1135030263480287284) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584176538450182190) (lf 1130531060959739942) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 11745222795) (lf 138549405089916) (lf 1153052356020912142) (lf 11745222795)) (node (lf 134702322573461) (lf 1135001674567352364) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804250415315) (lf 7896125307828606435400) (lf 135804250415315) (lf 135804250415315)) (node (lf 138554908754148) (lf 1107994370387132486) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 101715094446217) (lf 105565196410932) (lf 1153029267752779812) (lf 101715094446217)) (node (lf 1548443) (lf 7895990184446622285868) (lf 1548443) (lf 1548443)) (node (lf 14832738461) (lf 882790748243132424) (lf 14832738461) (lf 14832738461)) (node (lf 2089087) (lf 6124994647185017716744) (lf 2089087) (lf 2089087))) (node (node (lf 15637733541) (lf 112155823800387) (lf 7969885249331675054128) (lf 15637733541)) (node (lf 97926681115941660810297348) (lf 963875885051199534) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 1130531059349127182) (lf 7449927751) (lf 7449927751)) (node (lf 3309863) (lf 1153051256106614792) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134560903) (lf 3342703) (lf 8707610878401625505806) (lf 10134560903)) (node (lf 8781442908838841073806) (lf 1135007171857055798) (lf 9003074066341757288518) (lf 8781442908838841073806)) (node (lf 15906480269) (lf 8855337975369133785142) (lf 15906480269) (lf 15906480269)) (node (lf 62129856946281) (lf 1044931880975925296) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10109185075051545919507) (lf 112163273539660) (lf 9076861015148939018260) (lf 10109185075051545919507)) (node (lf 31339772698647) (lf 1080962877085319220) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 9372026963314640552008) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805995245751) (lf 1130537662458789992) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 990878240020267148) (lf 963877534855512118) (lf 6789194543922755797030) (lf 990878240020267148)) (node (lf 8389107757) (lf 1008906383632285740) (lf 8389107757) (lf 8389107757)) (node (lf 15101305049) (lf 140747891343368) (lf 15101305049) (lf 15101305049)) (node (lf 141304359002305) (lf 6789149491433807593480) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15637880969) (lf 138546787287107) (lf 9076861030542101807152) (lf 15637880969)) (node (lf 15503909063) (lf 123156979941422) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 1130522263658627092) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 7305649320498383061004) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 1153022669072302092) (lf 1335429)) (node (lf 24741897609229) (lf 1144046255204073539) (lf 9002983986652628320312) (lf 24741897609229)) (node (lf 119310502125765) (lf 900825490670551092) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930605) (lf 1130538756467507222) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1006739467) (lf 3506557) (lf 1153022669206519822) (lf 1006739467)) (node (lf 1080969475564880044) (lf 1080976070956417100) (lf 1153056759033544792) (lf 1080969475564880044)) (node (lf 1974497) (lf 109964048367688) (lf 1974497) (lf 1974497)) (node (lf 141303419347121) (lf 140749837656120) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 810731505810817156) (lf 105564660326444) (lf 7969885235038023893014) (lf 810731505810817156)) (node (lf 9076653869361651925158) (lf 123158725361736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 139653010145364) (lf 761931) (lf 761931)) (node (lf 7047159865) (lf 5239505895649074839560) (lf 7047159865) (lf 7047159865))) (node (node (lf 10773348927599370608674) (lf 117660831973462) (lf 8560262118987189125158) (lf 10773348927599370608674)) (node (lf 12819292335) (lf 123156845723692) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 1130531059214909452) (lf 1990819) (lf 1990819)) (node (lf 3482023) (lf 9002839845076273135624) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 9003056020057410568204) (lf 4630585349)) (node (lf 103915728511117) (lf 783720903363379244) (lf 9002902928456405270596) (lf 103915728511117)) (node (lf 14564270217) (lf 8855355988668131672116) (lf 14564270217) (lf 14564270217)) (node (lf 9298240007368016167116) (lf 1098968479434702884) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112710479093893) (lf 12886147107) (lf 8781623034677966864398) (lf 112710479093893)) (node (lf 31339638464533) (lf 1144046256949018736) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 139650862661716) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 140750642962500) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 819738705199775878) (lf 819750794189783086) (lf 7969786163542802956324) (lf 819738705199775878)) (node (lf 12953526425) (lf 1135024764311535702) (lf 12953526425) (lf 12953526425)) (node (lf 1728667) (lf 698136016694919176) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675216444) (lf 7969633025762309292040) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11745419399) (lf 963880284506996808) (lf 8781478938181588418608) (lf 11745419399)) (node (lf 581699) (lf 9297969756748374245422) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 747682759824424974) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 1153030365385375752) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 6493992582353198022670) (lf 7231862348606289805445)) (node (lf 91276186993368266130636814) (lf 1080959578282000430) (lf 1153055658179723332) (lf 91276186993368266130636814)) (node (lf 12249124504285601153036) (lf 9372080995515052818484) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194343) (lf 1130537658029604902) (lf 16175194343) (lf 16175194343))) (node (node (lf 122893) (lf 94568469520428) (lf 6493992585651732906004) (lf 122893)) (node (lf 134702591025301) (lf 918829991964803118) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 9371864833728054919240) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513980596) (lf 1044953871208480856) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 828746454143238280) (lf 963877534721294388) (lf 9002902910864219226148) (lf 828746454143238280)) (node (lf 1564827) (lf 9371729710346070769708) (lf 1564827) (lf 1564827)) (node (lf 8523604055) (lf 972862740790706184) (lf 8523604055) (lf 8523604055)) (node (lf 115457101795695841518534718) (lf 8781325793804024987656) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12416508041) (lf 123158994116684) (lf 9002902917461288992816) (lf 12416508041)) (node (lf 8412634141899923931268) (lf 7527172397661583638574) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 1130534357884059662) (lf 6912794663) (lf 6912794663)) (node (lf 3440941) (lf 1153055654153191432) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 7231916388498450808846) (lf 11208351879)) (node (lf 1450033) (lf 12886147156) (lf 9076897071433748742214) (lf 1450033)) (node (lf 1958091) (lf 1008918478931460150) (lf 1958091) (lf 1958091)) (node (lf 13577312605488510992432) (lf 1098975076504469552) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 15033720988) (lf 7969732112650693017622) (lf 12013723795)) (node (lf 65424633258023) (lf 100066027798582) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106603593) (lf 1080976068271833164) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805189939383) (lf 1130534364192292972) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 188431) (lf 1080963977066709046) (lf 9002803832771928522790) (lf 188431)) (node (lf 16980123837) (lf 918839888643194924) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942040) (lf 698140415009931276) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304224686305) (lf 9002758780282980319240) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1044936279761125512) (lf 1135024762163740739) (lf 1153055656837546032) (lf 1044936279761125512)) (node (lf 8486466154191170060422) (lf 1008923975952810030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 1130538756333289492) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506487) (lf 8560036924712169029644) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335431) (lf 3408201) (lf 9002893890470824935436) (lf 1335431)) (node (lf 59926403915789) (lf 94568470216748) (lf 9076843020541638803512) (lf 59926403915789)) (node (lf 15638012103) (lf 123158188687412) (lf 15638012103) (lf 15638012103)) (node (lf 139104396091627) (lf 1130500274499485732) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624254603) (lf 3408255) (lf 8707745986390446866446) (lf 13624254603)) (node (lf 12282405043) (lf 15033630804) (lf 9076897090125446414440) (lf 12282405043)) (node (lf 131956429390024) (lf 1135017070146060360) (lf 131956429390024) (lf 131956429390024)) (node (lf 16175145137) (lf 1130512371275055172) (lf 16175145137) (lf 16175145137))) (node (node (lf 3691175955) (lf 94568939421740) (lf 8560262110191096102934) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 112160655704140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844770111562) (lf 1080987070233444438) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1693418338057388088) (lf 8707493781512778776584) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 11611185285) (lf 131954281570416) (lf 9076770953051996094502) (lf 11611185285)) (node (lf 141300197744825) (lf 1008923975818592300) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852597349) (lf 1130534357749841932) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 8560172030501967134728) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3211609) (lf 1153051256375050252) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 963864888458526764) (lf 8707836088069808390212) (lf 6936768500368374268044)) (node (lf 1663051) (lf 123157382594612) (lf 1663051) (lf 1663051)) (node (lf 9298226494919463764140) (lf 792724804284579878) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918820095354028164) (lf 109964250251336) (lf 8707908115977032499214) (lf 918820095354028164)) (node (lf 93091568025198314593337380) (lf 819749700650844204) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1144031965982212182) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 1044943975603830854) (lf 8389566549) (lf 8389566549))) (node (node (lf 963870386017198214) (lf 123156980588590) (lf 9002803831672416895012) (lf 963870386017198214)) (node (lf 499755) (lf 139653010391166) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 738675560167014408) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 9076437670186895654920) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15503515783) (lf 1080973872671359048) (lf 7305793455477668479024) (lf 15503515783)) (node (lf 1630403) (lf 7527091332868290822190) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 882790748645785614) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 9002983960264349253640) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 7969732108252646506510) (lf 2617319431)) (node (lf 91277957943850287122137102) (lf 963869286505037876) (lf 8781623065464292442182) (lf 91277957943850287122137102)) (node (lf 13758980237) (lf 963875885588070454) (lf 13758980237) (lf 13758980237)) (node (lf 16175194287) (lf 828759098861748272) (lf 16175194287) (lf 16175194287))) (node (node (lf 401423) (lf 98966516031540) (lf 7969876226739257507860) (lf 401423)) (node (lf 6936804533563976614036) (lf 1080959578550435886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 1144024264971288648) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986896951) (lf 1130534362850115672) (lf 7986896951) (lf 7986896951))) (node (node (lf 972878684850667656) (lf 1080962877555081268) (lf 8707836070477622345764) (lf 972878684850667656)) (node (lf 2056371) (lf 810742496564248620) (lf 2056371) (lf 2056371)) (node (lf 1843423) (lf 1062934733338279944) (lf 1843423) (lf 1843423)) (node (lf 141304358887615) (lf 6789140484234552836104) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11879620745) (lf 1135019264605519939) (lf 8707836077074692112432) (lf 11879620745)) (node (lf 12027736550504451858498) (lf 8855337970971087274030) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638257831) (lf 140747891392526) (lf 15638257831) (lf 15638257831)) (node (lf 3457327) (lf 7969633027961332547596) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3375481) (lf 8781442890692871716878) (lf 13356032135)) (node (lf 7583703085) (lf 138551351246972) (lf 8781695132953935151192) (lf 7583703085)) (node (lf 1630351) (lf 1080963973643927606) (lf 1630351) (lf 1630351)) (node (lf 1657386792527921200) (lf 140749300785200) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1220629) (lf 131951865233475) (lf 7969741119849947774998) (lf 1220629)) (node (lf 101717107957927) (lf 1144014371380248630) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549287205854937160) (lf 8855401037858544992332) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1112522164304265398) (lf 140754334613612) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6375530511) (lf 109964048269347) (lf 9076626837863919976486) (lf 6375530511)) (node (lf 12684992669) (lf 1080969475228827692) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 1130494775330652172) (lf 1925349) (lf 1925349)) (node (lf 1157564759124345056) (lf 7305703361494888349704) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 3154485291) (lf 131956428636227) (lf 8560172056890246201400) (lf 3154485291)) (node (lf 40136939708425) (lf 1135030263077634094) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 792718756635082774) (lf 15638241481) (lf 15638241481)) (node (lf 3391803) (lf 7969786150348663422988) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597579) (lf 3391821) (lf 8707754992490189996044) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 109961633005640) (lf 1153051259327840312) (lf 90673421238059478307651596)) (node (lf 128106595147913) (lf 7527172400960118521908) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091621) (lf 891802896575283236) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1155085) (lf 3539327) (lf 7969885230639977381902) (lf 1155085)) (node (lf 16308953267) (lf 123159664853078) (lf 1153052362329145452) (lf 16308953267)) (node (lf 14430134419) (lf 123158994092108) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 1044942873944719428) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256777044238822162438) (lf 1080958479508570156) (lf 9076843001849941131286) (lf 10256777044238822162438)) (node (lf 106115288719541) (lf 1135019266753396812) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 9372026971011221946454) (lf 2056413) (lf 2056413)) (node (lf 1007731) (lf 5460875831733246869512) (lf 1007731) (lf 1007731))) (node (node (lf 8412526040113556504708) (lf 138551351017539) (lf 1153052357631524902) (lf 8412526040113556504708)) (node (lf 141300197695665) (lf 1135030262943416364) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693605) (lf 1130538755796418572) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 9076680864566774104072) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 6493920524759159963662) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 1144008873553674284) (lf 1153040265016705092) (lf 8707709974640019669132)) (node (lf 1663115) (lf 1008923976355463220) (lf 1663115) (lf 1663115)) (node (lf 69826572574823) (lf 1130511269750145062) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 918828892453707908) (lf 15033630787) (lf 9003074035555431710734) (lf 918828892453707908)) (node (lf 93091568025198314593222676) (lf 94568469659692) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 1135039060378615920) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852433461) (lf 1071965573368102982) (lf 7852433461) (lf 7852433461))) (node (node (lf 119307280507029) (lf 1080971124630487086) (lf 8707691955289546227748) (lf 119307280507029)) (node (lf 11585104751533025017898) (lf 864786797509853228) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101305037) (lf 792718755695558664) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345131196) (lf 7231790284410349322248) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8486322024707295297670) (lf 1135017070347386952) (lf 8781532981377116962864) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 9371765740242601426990) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 1130512367651176462) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 9003056017858387312648) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617434119) (lf 3162479) (lf 6789149494732342476814) (lf 2617434119)) (node (lf 131403519221927) (lf 900819991233364022) (lf 8707908146763358076998) (lf 131403519221927)) (node (lf 15906480325) (lf 1144019870683217974) (lf 15906480325) (lf 15906480325)) (node (lf 16040911023) (lf 891809493645049904) (lf 16040911023) (lf 16040911023))) (node (node (lf 401417) (lf 109962102800456) (lf 1153030366190682132) (lf 401417)) (node (lf 9002857884217955877012) (lf 918833290499686452) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1080987069293920328) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 140754334449752) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269899) (lf 105565331415094) (lf 1153040262869221412) (lf 1269899)) (node (lf 9224227824150015983770) (lf 9371756731943835041836) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2089183) (lf 1098963530357309448) (lf 2089183) (lf 2089183)) (node (lf 9445881521099197104318) (lf 8781388844198808289288) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15637717129) (lf 15033073731) (lf 1153040263674527792) (lf 15637717129)) (node (lf 12027736550504384708614) (lf 7896125293534955274286) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 1130504671472320532) (lf 16577781959) (lf 16577781959)) (node (lf 3326257) (lf 1152999579327774732) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1188989884648439812) (lf 3539321) (lf 7231952417295469838350) (lf 1188989884648439812)) (node (lf 132503030849709) (lf 963880281621315656) (lf 8781713147352444665944) (lf 132503030849709)) (node (lf 16040681615) (lf 9371909859828724056118) (lf 16040681615) (lf 16040681615)) (node (lf 141303419363561) (lf 1130522266074546232) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 99516071190675) (lf 139648916750462) (lf 9002803823975835500566) (lf 99516071190675)) (node (lf 101717107859607) (lf 117660630351958) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622395033) (lf 1144037464345657420) (lf 123709622395033) (lf 123709622395033)) (node (lf 7986913369) (lf 1130538762373087342) (lf 7986913369) (lf 7986913369))) (node (node (lf 352291) (lf 112163072270412) (lf 8707745999584586399782) (lf 352291)) (node (lf 516151) (lf 7896107278036934131756) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 1130504670935449612) (lf 1925351) (lf 1925351)) (node (lf 1157563658807279808) (lf 8781442887394336833544) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 11611234443) (lf 138553499082876) (lf 1153029269094957112) (lf 11611234443)) (node (lf 57730333745221) (lf 864791196093300788) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 891797948437413910) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 9076590794773249785868) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1106053) (lf 3342661) (lf 8560117989505461846028) (lf 1106053)) (node (lf 8633859947400709554314) (lf 1135039055815114819) (lf 8560262128882793775160) (lf 8633859947400709554314)) (node (lf 12101532526851584983048) (lf 8855256909476329340980) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 9224444023324234301610) (lf 1062934734277804054) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110511187370117) (lf 3416479) (lf 8781478919489890746382) (lf 110511187370117)) (node (lf 16174686381) (lf 112160387268684) (lf 1153052360986968152) (lf 16174686381)) (node (lf 1974477) (lf 9372026953419035902006) (lf 1974477) (lf 1974477)) (node (lf 16175177961) (lf 1098979474550980664) (lf 16175177961) (lf 16175177961))) (node (node (lf 99516339626117) (lf 810742501865848876) (lf 7305793441184017317910) (lf 99516339626117)) (node (lf 135802505322663) (lf 918844285615964232) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159866572952) (lf 1080981565829988436) (lf 123159866572952) (lf 123159866572952)) (node (lf 7852597337) (lf 140754334679156) (lf 7852597337) (lf 7852597337))) (node (node (lf 1351717) (lf 13087801428) (lf 8707755006783841157158) (lf 1351717)) (node (lf 12953575607) (lf 918828887621337132) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 972862741059141644) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 7305739390291907379208) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3391829) (lf 9002983962463372509196) (lf 872488965)) (node (lf 130303739125901) (lf 131951865561200) (lf 7969885260326791331908) (lf 130303739125901)) (node (lf 119310502109321) (lf 9371846808334429126708) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127590605) (lf 1130533259848810532) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112710479093899) (lf 95668451606574) (lf 1153030365788028942) (lf 112710479093899)) (node (lf 64325255864371) (lf 138553498730620) (lf 1153055660998295662) (lf 64325255864371)) (node (lf 64327135043605) (lf 15033958484) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 1130534361507938372) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782161559) (lf 1144008874291871788) (lf 6789194542823244169252) (lf 118209782161559)) (node (lf 12953526453) (lf 139648446742612) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 9372081028500401651824) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 6789041405042750504968) (lf 2072701) (lf 2072701))) (node (node (lf 10847144912192639614982) (lf 918844288233209928) (lf 7969822198936891752496) (lf 10847144912192639614982)) (node (lf 1153027620231119024) (lf 7379508373079091216430) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443580645) (lf 1130485979371716622) (lf 16443580645) (lf 16443580645)) (node (lf 3162391) (lf 8781541966586139164680) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 7231799294908138962958) (lf 11074183301)) (node (lf 61026184060943) (lf 95667712852014) (lf 9076861041537218084932) (lf 61026184060943)) (node (lf 12249124504285601153092) (lf 1144037462735044660) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 140203907735787) (lf 1062940781927301158) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11745222791) (lf 139648916717694) (lf 9076897040647423164430) (lf 11745222791)) (node (lf 103916265447573) (lf 1144008873822109740) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748119) (lf 1008918480139419720) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513980596) (lf 1130538759688732742) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 119307280490633) (lf 107215270084660) (lf 7969885242734605287460) (lf 119307280490633)) (node (lf 2056381) (lf 1008901985585709100) (lf 2056381) (lf 2056381)) (node (lf 16980353181) (lf 1130511267736879112) (lf 16980353181) (lf 16980353181)) (node (lf 14093884496544902529086) (lf 7231799291609604079624) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416589991) (lf 963882476215304259) (lf 8560181059691454447664) (lf 12416589991)) (node (lf 97926681115943859833552900) (lf 123158188638254) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 1062934733740933134) (lf 7449927719) (lf 7449927719)) (node (lf 3326247) (lf 9003083039456151584776) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208302727) (lf 3375473) (lf 9076545759876487626766) (lf 11208302727)) (node (lf 8781505959783715651726) (lf 1144014371111813174) (lf 9076861042636729712710) (lf 8781505959783715651726)) (node (lf 130305886822541) (lf 9298059833138968330294) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946225) (lf 1130531061630828592) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10134659219) (lf 10469670979) (lf 9076897043945958047764) (lf 10134659219)) (node (lf 65424767508519) (lf 1135006072613863476) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061472918) (lf 9372081006510169096264) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310323415) (lf 1130538761970434152) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 990895282651873428) (lf 123157517459510) (lf 7231916401692590342182) (lf 990895282651873428)) (node (lf 12953559221) (lf 8855256905078282829868) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474265) (lf 140754333794312) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358904033) (lf 7231871349203642138632) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 828759099600830600) (lf 139646433132611) (lf 1153051258790969392) (lf 828759099600830600)) (node (lf 14430036103) (lf 1080959575597416494) (lf 14430036103) (lf 14430036103)) (node (lf 7584161893) (lf 1130531059751780372) (lf 7584161893) (lf 7584161893)) (node (lf 3408183) (lf 7969732107153134878732) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 7305793435686459179020) (lf 1597573)) (node (lf 26941055082509) (lf 1144052854756982908) (lf 9076770962947600744504) (lf 26941055082509)) (node (lf 128106595147973) (lf 918839889180065844) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722466349) (lf 140754333909014) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9814001136676590682123) (lf 3539325) (lf 7305793436785970806798) (lf 9814001136676590682123)) (node (lf 1466419) (lf 1135019266484961356) (lf 9003074085033454960744) (lf 1466419)) (node (lf 15101173961) (lf 963880284305670216) (lf 15101173961) (lf 15101173961)) (node (lf 16175177905) (lf 140754334187576) (lf 16175177905) (lf 16175177905))) (node (node (lf 810733704834072708) (lf 107215270019116) (lf 8560181045397803286550) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 1080973872201597000) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778315) (lf 1135039055815114836) (lf 778315) (lf 778315)) (node (lf 1693418338862825560) (lf 6493884492663606050824) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10773348923200854310916) (lf 15033958563) (lf 8707836071577133973542) (lf 10773348923200854310916)) (node (lf 17114325175) (lf 1080958476085788716) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 1062934733606715404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 1153022668803866632) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 8781713105571002810380) (lf 2483134469)) (node (lf 130304007577741) (lf 105564660236332) (lf 9076689904751377694788) (lf 130304007577741)) (node (lf 15638012041) (lf 9298077846437966217268) (lf 15638012041) (lf 15638012041)) (node (lf 9298240007368016167084) (lf 1130537657895387172) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112711552835717) (lf 12886237336) (lf 9002983963562884136974) (lf 112711552835717)) (node (lf 64325255864357) (lf 1144052854018785404) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974708232082422267924) (lf 123159665180758) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007157) (lf 140754334285892) (lf 2007157) (lf 2007157))) (node (node (lf 963853893275631750) (lf 105564794544174) (lf 8560081973902582349860) (lf 963853893275631750)) (node (lf 864792845495992472) (lf 1144031963566293078) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056395) (lf 698139315229851656) (lf 2056395) (lf 2056395)) (node (lf 14020088513050138345532) (lf 8707502788712033533960) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15503581351) (lf 123158725419080) (lf 9002839867066505691184) (lf 15503581351)) (node (lf 614467) (lf 9371756733043346669614) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 1130494775464869902) (lf 15906676933) (lf 15906676933)) (node (lf 3440927) (lf 8560262102494514708488) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3342691) (lf 6789140487533087719438) (lf 1105927)) (node (lf 91277957943850287122169894) (lf 1135002773810544686) (lf 1153056757691367492) (lf 91277957943850287122169894)) (node (lf 100344827939107644646129676) (lf 900825490804768822) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192058031) (lf 1130538757541249062) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288457229) (lf 107213927710764) (lf 7969786154746709934100) (lf 3288457229)) (node (lf 103915996881045) (lf 95667981287470) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 123158724771912) (lf 119311441649815) (lf 119311441649815)) (node (lf 138554908639412) (lf 1130531064315183192) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 972861642219094152) (lf 123157383241780) (lf 9076689887159191650340) (lf 972861642219094152)) (node (lf 2056383) (lf 864790096044785708) (lf 2056383) (lf 2056383)) (node (lf 778327) (lf 1130522262853320712) (lf 778327) (lf 778327)) (node (lf 141304358953199) (lf 9002686722688942260232) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15637880999) (lf 1080976071694614604) (lf 9076689893756261417008) (lf 15637880999)) (node (lf 1026930679425286276) (lf 900815588623450158) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040927463) (lf 1130537656418992142) (lf 16040927463) (lf 16040927463)) (node (lf 3457325) (lf 1153056753664835592) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355835527) (lf 3359091) (lf 7969786151448175050766) (lf 13355835527)) (node (lf 3288719405) (lf 117660630319190) (lf 1153055658313941062) (lf 3288719405)) (node (lf 1663119) (lf 8855355989767643299894) (lf 1663119) (lf 1663119)) (node (lf 13577312605488510992432) (lf 1130537658700693552) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161207443) (lf 15033663555) (lf 9076536757075279380502) (lf 14161207443)) (node (lf 65424633159703) (lf 963870386285101110) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401685) (lf 1135019264605585484) (lf 5973401685) (lf 5973401685)) (node (lf 1144050111280365782) (lf 1099008061853302892) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 778263) (lf 1135007172595253302) (lf 9076590809066900946982) (lf 778263)) (node (lf 12685058221) (lf 105564659679276) (lf 12685058221) (lf 12685058221)) (node (lf 843843) (lf 738675560435449868) (lf 843843) (lf 843843)) (node (lf 141304224686273) (lf 1153012773199069192) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1044936280432230536) (lf 1135024766928781398) (lf 1153056756349190192) (lf 1044936280432230536)) (node (lf 1646665) (lf 8855401021365870575662) (lf 1646665) (lf 1646665)) (node (lf 16175145191) (lf 140747891441684) (lf 16175145191) (lf 16175145191)) (node (lf 3522871) (lf 6789194529629104635916) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 9076680866765797359628) (lf 1597575)) (node (lf 90671650296583557193433100) (lf 95667981844526) (lf 1153049060304551992) (lf 90671650296583557193433100)) (node (lf 13490512009) (lf 1080969475765698612) (lf 13490512009) (lf 13490512009)) (node (lf 132507057873069) (lf 1130504672546062372) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476787339) (lf 3441023) (lf 9002893891570336563214) (lf 11476787339)) (node (lf 12148170899) (lf 131951596798036) (lf 1153055660595642472) (lf 12148170899)) (node (lf 1728595) (lf 1144024269400817736) (lf 1728595) (lf 1728595)) (node (lf 17248952497) (lf 972885282054144068) (lf 17248952497) (lf 17248952497))) (node (node (lf 5838659603) (lf 123156846370860) (lf 9002983967960930648086) (lf 5838659603)) (node (lf 1515577) (lf 963882480913006668) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 1135030265761988694) (lf 1827037) (lf 1827037)) (node (lf 1693417238545760312) (lf 9002641686692668473352) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 15369347237) (lf 131954281152579) (lf 1153040263003439142) (lf 15369347237)) (node (lf 141300197744817) (lf 8855401020266358947884) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258181) (lf 1098963530625744908) (lf 7047258181) (lf 7047258181)) (node (lf 3490059) (lf 8707745983091911983112) (lf 3490059) (lf 3490059)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 9076897039547911536652) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 123156846280748) (lf 8781623064364780814404) (lf 8707709976289488486564)) (node (lf 1679563) (lf 1080962874132299828) (lf 1679563) (lf 1679563)) (node (lf 9298240007367613317292) (lf 1130500274633703462) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918828891447050372) (lf 112160387203139) (lf 8781695092272004923406) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 105564660269100) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 131956429291632) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566517) (lf 1130531063107223622) (lf 8389566517) (lf 8389566517))) (node (node (lf 963870385950048390) (lf 123156979802158) (lf 9076590807967389319204) (lf 963870385950048390)) (node (lf 516147) (lf 1135039057962696816) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 1130493675550572552) (lf 6241820749) (lf 6241820749)) (node (lf 141304224719037) (lf 1152999579059339272) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 100617059360903) (lf 1080973874818842696) (lf 7969876242132420296752) (lf 100617059360903)) (node (lf 1663171) (lf 7896026214343152943150) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 882783600545136654) (lf 15369543845) (lf 15369543845)) (node (lf 3227941) (lf 9076770936559321677832) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3178861) (lf 9002749776382260445198) (lf 4764803079)) (node (lf 97318524510375) (lf 123157383151668) (lf 9002983994349209714758) (lf 97318524510375)) (node (lf 112713566560397) (lf 123158188703798) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718443) (lf 1130504673351368752) (lf 17114718443) (lf 17114718443))) (node (node (lf 106505) (lf 12886237340) (lf 9002893894868871446548) (lf 106505)) (node (lf 9002857885867424759972) (lf 1135002774078980142) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164759) (lf 8855401035659521736776) (lf 135804116164759) (lf 135804116164759)) (node (lf 8523800679) (lf 1130537661385048152) (lf 8523800679) (lf 8523800679))) (node (node (lf 972878684850651272) (lf 1135006073083625524) (lf 8781623046772594769956) (lf 972878684850651272)) (node (lf 1400987) (lf 1008905284120641580) (lf 1400987) (lf 1400987)) (node (lf 17114603743) (lf 1130533257969762312) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099734106334) (lf 7231862342004387381256) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15637815461) (lf 1135019269370642508) (lf 8781623053369664536624) (lf 15637815461)) (node (lf 12027664485213765386246) (lf 9298059828740921819182) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577847527) (lf 140754333843470) (lf 16577847527) (lf 16577847527)) (node (lf 3178801) (lf 8559928838321111941132) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 9002803819577788989454) (lf 7305658333200028598407)) (node (lf 1369155862660497452) (lf 139650862874750) (lf 9003056061838852423768) (lf 1369155862660497452)) (node (lf 1958111) (lf 1135007169977679926) (lf 1958111) (lf 1958111)) (node (lf 132507192107241) (lf 140754334122032) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1243022085866012676) (lf 138549405122684) (lf 6789194535126662774806) (lf 1243022085866012676)) (node (lf 135802102669491) (lf 109964048957512) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709622509769) (lf 9371909871923351961676) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050110474928310) (lf 1099009161364930670) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1288081174635397134) (lf 109964049014856) (lf 1153022670817132582) (lf 1288081174635397134)) (node (lf 16980091053) (lf 1135012670757371948) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 792718755963994124) (lf 1990885) (lf 1990885)) (node (lf 1157564759124345024) (lf 7969786148149640167432) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 7181017131) (lf 131956429316208) (lf 8781532985775163473976) (lf 7181017131)) (node (lf 57730333745223) (lf 1144037462332391470) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175145161) (lf 1130500273559961622) (lf 16175145161) (lf 16175145161)) (node (lf 3473723) (lf 8560081960708442816524) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335443) (lf 3440973) (lf 9076689873965052117004) (lf 1335443)) (node (lf 90673421238059478307602444) (lf 112160656261196) (lf 1153052358839484472) (lf 90673421238059478307602444)) (node (lf 14564270277) (lf 900818887158333492) (lf 14564270277) (lf 14564270277)) (node (lf 132507057823917) (lf 1130512369127571492) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5167489035) (lf 10940022936) (lf 8560181040999756775438) (lf 5167489035)) (node (lf 16308920467) (lf 1080981568514555990) (lf 9076897092324469669996) (lf 16308920467)) (node (lf 1089988771729391762) (lf 1080976073640771660) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 111830139851395719213236274) (lf 1130531062973005892) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 100615582834835) (lf 1080971124496269356) (lf 9076861016248450646038) (lf 100615582834835)) (node (lf 101717107974297) (lf 1144026466008154188) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810587) (lf 9372081014206750490710) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 5534662808028219293704) (lf 2072827) (lf 2072827))) (node (node (lf 1368103) (lf 139650862964862) (lf 9076897053841562697766) (lf 1368103)) (node (lf 869299194305118384) (lf 1144037462198173740) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564549) (lf 140747891376140) (lf 7852564549) (lf 7852564549)) (node (lf 3391763) (lf 1153029265873731592) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13221568645) (lf 3473755) (lf 9002677718788222386190) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 819750799894036526) (lf 8707908145663846449220) (lf 8707709976289488437388)) (node (lf 1679437) (lf 8855401024664405458996) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 891803996086911014) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1171471) (lf 15033983128) (lf 9076861011850404134926) (lf 1171471)) (node (lf 101716973740197) (lf 963864888726962220) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 1144046259633373296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329169461) (lf 1130534361642156102) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101715094462601) (lf 1135002774548742190) (lf 1153022670682914852) (lf 101715094462601)) (node (lf 1564861) (lf 7379481350381815316524) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 1130500272620437512) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345000124) (lf 7305577260705321746440) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11879637157) (lf 1144024267454660680) (lf 9002893910262034235440) (lf 11879637157)) (node (lf 42336097181701) (lf 900825490267897902) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047274567) (lf 972862741193359374) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 1153049057083326472) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764917767) (lf 3211631) (lf 7231871352502177021966) (lf 4764917767)) (node (lf 96218744414351) (lf 963870386016665654) (lf 9003056051943247773766) (lf 96218744414351)) (node (lf 13758931085) (lf 900819986669961270) (lf 13758931085) (lf 13758931085)) (node (lf 17114718383) (lf 1130512369932877872) (lf 17114718383) (lf 17114718383))) (node (node (lf 1225005487863463944) (lf 109961632350275) (lf 8560262109091584475156) (lf 1225005487863463944)) (node (lf 9002857885867424645268) (lf 98966516170804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 1135030264822464584) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975031351) (lf 1062977065811017832) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 103914386137229) (lf 107215270101046) (lf 9076861023945032040484) (lf 103914386137229)) (node (lf 1548349) (lf 864791195556429868) (lf 1548349) (lf 1548349)) (node (lf 15101321433) (lf 1130537656016338952) (lf 15101321433) (lf 15101321433)) (node (lf 9408965512754617893054) (lf 9002749773083725561864) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12416589961) (lf 15033983060) (lf 9003056039848619868208) (lf 12416589961)) (node (lf 14430052551) (lf 1008918478394589230) (lf 14430052551) (lf 14430052551)) (node (lf 16577781927) (lf 882790749048438804) (lf 16577781927) (lf 16577781927)) (node (lf 3375413) (lf 9002677717688710758412) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10268778631) (lf 3187075) (lf 7305739393590442262542) (lf 10268778631)) (node (lf 12953460911) (lf 123158725328968) (lf 9003074076237361938520) (lf 12953460911)) (node (lf 16040648847) (lf 1080987068085960758) (lf 16040648847) (lf 16040648847)) (node (lf 16175194345) (lf 1130531062167699512) (lf 16175194345) (lf 16175194345))) (node (node (lf 99516339626131) (lf 139648446742595) (lf 9076590800270807924758) (lf 99516339626131)) (node (lf 135802102669479) (lf 15033958556) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687688) (lf 9298239989218691383372) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986913337) (lf 140753461534830) (lf 7986913337) (lf 7986913337))) (node (node (lf 1351843) (lf 112163071557699) (lf 8781532975879558823974) (lf 1351843)) (node (lf 8523341879) (lf 1008916279237083180) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 882790748511567884) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 9002803816279254106120) (lf 3162371) (lf 3162371))) (node (node (lf 15772000427) (lf 139653010448510) (lf 7969885253729721565240) (lf 15772000427)) (node (lf 48933166948361) (lf 7379517383576880857140) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 1130512368188047382) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 1153018271025725452) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p41318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4a189c5dd00d20fb2188c31106920c4aa0ac03927c94e260bc9388a81b05eca0654138b1615fca08c4cf07d9503e005800702594ee60bd81a5277201f2a06c5c100ba069a430c17b01c60b940d387a9823a1f0c16fc8610f510b6e16f834105b5502e2ac83df09bd4ce62ae86510ead4b7e1c893388d9f10842d485f8826b30641b28b4e826304d400981308d931b3c2bb86c88c6f006405392de8c6718dc2ba8632a8131c6429d80a32706184410e940791161f3e43687cea80b1adc35e8caaa80707d412954018b6e0672442c1f50c7e094c44288870fa54ffe2ff8660a7fb024405953fb8d421b1a9fcc6a127ef16cc36353f5871a0c2a9f8d3e127e14fce2b985750cc14fc684090830e0e42229f0d3e10e1a1c2485753e1a1521c2c85c52cf84a61c6c96747cba7c21f2a9f7d3ef204e1c2481153ef8e1a1c2c81653ed8f0221420c7c179005e08540c753eb81ce04329f4c09101914f9e2ac8532a7cb024405b53e38e421c7c3bc46f78d421b2a379c6f30afe1bda9cdc33d2736220a9f0c88711294f7e0c081bd8bbe06f2228c38908a14f7614283a4913b22743fdc33d0ffe1fea9edc2f3112e1fa643d87e894cf1b7436c8a66a7b3175c3a786f0a7af0ecc2d983d0a7ab1bc4377830909c14f4e18084e082d305640b453d1871219829e7c09101694dee0ae815901694de69bc937aa79b060c0fe8022a7970b9c0d3480987120e7a3c0c78110120f629e4c0150b1d4f1e2e683d9875a0f621e4c3b307914f169e287090e0e483a9e2d2210e1a4a229e1c3ad00c20f6a9e0c05500c23ea29dfc29506b94ef637f86fd240d4eee0c085db0b1d4ee696a878ea76f03bc263849ea76b018c05e47b58f6a21ce44087908fb721cc3ed53b38bd6069496a8850a76321fc3eb53af901221fc3c748919122224c41253ad8df639ca9d5c1fb04c14ea625493a7911220a643d8828a58f1c6496353a58766109c9d1c03f079d4e862c787230d4e14ca9cfc049079d4e7600287b310fe1dfa9cdc8930fe54e662f491e090f32224389878b8f1621e21e1c3ab07850f561d683d4a72f1ecc9cac87f10114e4e0bc818e8e571c64395539180ca022a394c7190e514e3e38c83630e554e362e785f8a7171c8c3518532a7130ab42cc8033032102f60fd8097019102e605c800901794e1e390855b0dd61d6a9c1c3650c221cba3a0c7210716155c3b5875b0bae0db429f87410bfe0442286c557270511460fd827b04cd112e225850d08a14e1629d860b258d4e0e390876b27030e2c3ae537fa64e1eba1d4c5430e81044638f873f0e821a842d6858e8217042c0058110874f0ea419f83a68f0b01241e54783800a1e143c1537d812a115405b530184f64c029bdd1d323521c148f05379a6f2469c38191daa6f31c3438091b0a6ef0e443af53758b520f229b9c599031d4d5e1da9356a6e30e3c3ac536f861e0a54087536d899a0fb212fc09704be03229b5c6a106021bd29b4c29d06b945d68b9870122e94d9e386870323294d9614a830ca1774d9485d90b10e1a422a9b2d36521521c0c84053658e0a1c04841475f8e421d7a3f8c8610fe14d8e1d9817f0096008a3d1c8810f45217643f885ca6c311ac238c47109aa14ca9afcdcd1b9614ca9aec5b700960f32402c84510094d6e44087b4a6b31a8437a5357899e104c1f6535581d20d729a9c0e7008e0b4c08647bd899a1bd23c4c7890f79026e0ae809a84af096412b835c906f218441b5351832a008a9a7c47508e6099a9a6c36d16214d2e39081bd0bb6177c3af5349830206f29a3c0ed02594d16073812ca5671504959534388ea39729a0c5850d8d4cfe0fd8266a6770cb499d533d865a0da499dc285073d4c960ac9324a6731c842ae865f0eb94cde0c085e103794cd61b683a4a647056499147a590c21e9242dc87310b54cce29f854116394cc635086c4a65f1c7c3a0532d9102200a416c89310594cae44387caa65320b444988829067211c41953278f1620c298dc15926354c962a2932386d605a2990c805108a1eea98fc54308d120d6401888110694ad62a292b4a637151c98d47598e421d6298ec8031102214a98dc37902d14c6635b83630e594c5e2ff862ea5ff09fc97f5315a60a19c2989c2b72623224444987dea61f07ec131530d8ba217e2985c5a70d8e15fc2fc53098ae61bc2983c5d70de14c16448889310cd21ae44586710f1b1e344355303a57e220a980c369073d4bfe196839ea5730ca495c52fd86a209aa97dc0ad02d14be60c1818506b94bde0fd823aa5eb02fc13552f38e3e0ddc3158742a5e3064c1b782348fc3221c3f052ef876e0ee429952ed82b205940a7809d00f2037a975c4ef093212b2974c49909814b169628674a5cf183410e52e5852a07ec1b7835ca5c70dc4970c10302cd4b7e0b4816506e2043296ec29105e54b6e1928154a5b316cc1e752d78f664b5643f87be90931e044248570a59f4b3c3a552d382460552968c253259f22643eac86d0fa94b361c883890eed4b2e12988670fa3224c3e852c981ce008a963c6710e5e4b1643492c3910e22123d5c8930f554b0644d87b1908e1ec295fc89311214af61a0830ca5770c9c95cc367073d4ade1b78236a56b056405892b386ea05a2958c5850aea0de42a381670e86040c365416782b2059a957c08902ad4ab630383570a65) (ReplayFast.packedGroup 6 0x6929dec703226d4ee62f083eca767174c1f6539f80c2510a978c5ad25e14e161d9939ea707177c9ea537380aa4ee29b3c71927094d2e2e093b2a633164ca4e52fb8b8a50fa3d4c0610f514b9e1b29408a2eb4d9c8ba52b183024d2a956c7252559224e39292b0910f0d94973487f8766534243dc149286921c602894a690df199ca4b486d80aa5112427c3b328452136030941a908f0184a4348458df64ef2421c17926e5210638c93828e831d04286483f8a8a4bea398c7190e6106360bc818c831705e40c5419182f206421e0c3ab07810f1e1d583c6835305ec0d441a182f606821edc3ad07b506960bd81a4834705ec0d147478e361d1a3a6c71b0e991d2638d874890471c6498c472d8e321cb21eec3ad07b91cbe38c872e8e971c6c3a547ff87fa532a072c7ff01c91fbe3ff87ee8feb211c3fa408f908e023a3fec84710451f763fe87dc8f2b1ff43ca4787908a1e1a407c845101d20864368820903321b440c479d90da1e7241ec87b1079205e43d88168fc721ec3f147a1910e1e823cbc8870f2d1dfe443877e903b221c40e469f91261a7a3fbc8930fed1f9644987e4800b21fc002469f90de1a7a41ec8710d3d15c64278570907721342b845159086145241cc83d0a291fe641f85148fef20e428a47f5908214523d0c83b0a290cf63fc833c8f3f1fdc19e47978fea0cf2072c7a101c91dfe3cf80e4811f1e5c04740058efe00123c3c787000950a639985ad2851534e2c2862ea86f0524a1b541380e6504aa24c06128910c4e1da8312a8bf0fe4a2f540182fe50020c7c59d031d4ede1dc93b6a6731c8499c53c780c24f1a1d4c71f07511e161d98784a6030e2498053818e424e029bac3b326e94d5e039935684bf01b412f52b382b24aca999c53d266503ce0ad80f28d5b1c8c35642078306081a3abc7210ead1d6e390875a8ebb1c843ae416382b2058a0b2c15902c905ae0ac816a833b05fc0ce43cb87660f2a1e8c3b307a1181e39286068e7f1c7c39f473d8e3e1cf239dc71f0e750fb61da83ec85430614150449f8772127a3a1c71f0e850f361d983cca6ef15749bb48818bba22029c3c38f270d4cde03a9336a6bb0ecc9ae52f38a864bcaa68c45f0799533e1a8834b061908fe0739434847308e41a1823e89cf16cc27354cd81ea0542a62c515067a5314420542187fa5082a65c0352841532600c80b2a98f106c1da84cd062551a62d79468a5cb0e3497254c5908e1fe23e3c7fd0f8d530e3a786f2a983146426f54bf85c212d409942f585ea0d72a59c5d729654ece0bd82450cd24eca9d1c5bf274552f62df93eca85f50bc2f554bb8a5213a2a5cc55909c518de2a28636904f221c41354218756165ca1054ad875a52b2a5bc5df05fe4d62a5ac0eb0a651cde39b86c8a8f305ec12581a4878b0eac1e241a782f6069aa31c17b0b8251e2a1fc17b28c6092ca1f54b38e9e1bba0dec07103020c240de54518b5a5142a58c02900f952be0628022a95b12e41ed542d82f650b2a55c1430a0552a625f88318a2a20c443d883ca94f1704a2254a58b2e16f433485eaa94717fca50c7330c594dde32f9376a93f0524281549d8cd617aaa33c80300f9136626c9466a9371f1c2b887fd109d5046039941091030ed403984dd07d9212e2b8885f1102212a430c05d10c121664408858a93310dc29954978426166c2229470a92b015c07187a8a8eb050ca3a47a985de12f43d49448a927190ca48c7c70ffa2192a23c5a9288d0f3e1d98045079d1fce44987f30679103e2e9840ea91f0e2c3b483a4a88b05eca22548d8d421bbaa45c5a50bfe19dc31854898562129c07c43d7875a0f5aa43c2e5289152160a3803b0115520e1c592baa8770184a1d9448a8e70184a39543ba8761f1aa40c369046951fe1d983cea763156407584e08f7f4ec43df547d86860982a3dc38706160d041cf47a790fe1e9aa3cc2e5034d51de29484dea8d30ecc0229468a8eb13441808130858f0b1c160835ca8e74b64a1993caa87b50f403e53cb82f64f2aa38c5fd0c250bee17b82fb044151be25a86f2a8db038c08e54118ba60ed420c9410a8d716042c18022a8370eb4177941b289250cea19880ea8d3119c1e6440f8b52103aa33c4d30a654db61da85d108324db2a32c5c50c85518e2e283d8a8c3049c0aa545f80ae4b62a2ec6a506b90c1e181830706b9516e440884b0ae15166049815f06b9515e16686caa8ab05ec02a93cb8b964f2aa15c5ff0c61103e20785f8a5e350ac39981fb25e21b22a23c3b3288d514ea13862ca8a31a8439986c490e7080c1ae480390e6200aa27c15f021d51360169424a89705ec2e582ef034d511e0249446a89305ec2e681a6a88f10941e7544584860692a21c3ad02f617340d383db05c2510625a86f4a87f203ca1981a4a87b1e54a1dc7fd10224f1a96cc3ad0b9212dc1ed422d800e005c96c4221845a08841ae5439a65a202a9d1d3a30f8d50de0038013286b0b340865433908a1f12a18c5d70e9e4f642c28660a85f4e54428542d848a0692a15c733285318bca13c5850d8950961d5859f09460f129d1c7fd10220f62273c3b508224e8a272c4e50a42139aa11c6a10b66163aa10c4a50789140628383df0a014e962d993a4a83f0ecc96c400380a60474001807ca83b0bbca06541b8b9212f41ed541990aa505e03e8793908a)) (q (ReplayFast.packedGroup 6 0x42fc1f99408aa8b4a440708709253e4e949239541013e4794aa590332a8a499c1f9806126964a6c23d9409217d551604f91e508ea5512aa5c0e1085a521487292a30ad654f401c808b0282447c43084b509fd54f6aa592910b7a16fca9e554baa9617342e3953daa7a499aaabc02f041e4e4aaaac035055a0642aa9c06100ca03840a0809f23ca022c012803d0072457c819820f27261ecc96a939528920b840989551896a0f72aa4c05d05ca069aaa0c0e10b2e165492393a5253d54fe4148838aa3b145c271551b824203caa5fd35b10a617aa940c8070f12064211fc1e525210386940809f23ca5474933954922be0384012803f007600e492390e520660fc4252820f2a8d038694080e12a3a499caa4823f252252fc1f783f129aa491aa5fd28101c254749339549047e4a448af94bf0b461684923929f0852507aa5fc23f2522457ca8d953f297e491c073803721ca5534403878903220ab4aa0551b847e4a448af809f23ca0a8ca8d8139027e439416d80330b4e06443d987bb25aa2014951954d248e10a40e894df23324a6caa7c0610b9a50b2aa6c4a50789546e032808b03a210a48cc9247006e0644a7a87b2a97f0194aa687c1101654fc92380372a9e201c3c481912a3607448cc80610b9a5124a5f83daaa3704e409f951aaa7f027c8f284290b52036ca9f554d80ca4cb49ad954f248e10a4aa6808b032204e401990e4aa9f00dc1e284a521ca04e4086554d80ca10a404581e50272546e90d82ad21c908fe8af954d047e546aaa6c09f23ca009401f803b0072491c8729033094a083caa1423f827e0fdc2df8065013e479404581cd23320184383929f047e108c923423faa9a129411f90e4aa9b00dc2cc9543078a200499692d510a6069413885eaaa9355249405545819e42faaa1c3fd2a8d5476a8e8475217d5496334953caa3b027c06a91e481c3447c070816d217d21fe92385a910fd038688f928101c254948cc81cd03a25472a92c08907de550c02e819f2a92457c04f91e52a4a079494885992696547e23d929a81c34a0488f95452066018c01c808b01c2486c0f2832d252211d493384e507ee12e464740e180c600e4048911f013e4794386870b25224a7c95181d10b4e466402e82e52a3e1f0c16f80e1023b1a442fc40e18b02160c2e9802324ce038425c811ca9bf173ca6f551f83425124122951f24cd552e0e89198aa9307640ee951caa8f168c9c993210789551604f80db23c9550e20b9266aa83079490d553b82da447aa91c369073e54861a5823a813f027ca915463807e0f2a04fc09f2a424a0204fc42d03be486c04f90bf00b254ec87281e303aa4a448af93890f664b54a31911f02824a8c2b58506aa7f21fc819553d88e64a6aa9dd521250254ec933806908365212a9dd5212502051c01d81c9233254eca4281df00ca078c0ea921b0622447c948915f108e16643e0935b2a7a0fcc923941f253e0f2c157845f032200bc819553d85ca2972a9dd5212502109c92384312522027c85f805b0b7e0fbc1ec880b10221f1c9ad859703be075490d944922be0c6401b8190aa6f156426f552ba6b60642a92c4eb02260f4c27284b92332486c18882e514bd54860f181df2a3b546c948409f83c64a44a8e92472a56547492381d522be078c94881df243607248cc809f007643949c487b329ea54a2a8ec1df2436078c94895372a4153ce3d287b8813f027c0f19290813f54941d594f30b2e40cc018951d2502051c0a5814121ca486c88f80e3039246640bd805d28c61f049968783013e0f0aa92c0630116078ca929290aa7315ac9515537a74a1c2494f553582060dc4a99c54502cd54b6081837108c6059aa79c47b253616f401c952503aa53cc8af952d2a63491ca97c45f079554b6a93952b87e654a623a9266aa4f00dc2cc85eb10a64cb49ad83c3272610fc1049414aa4b10b4a90552383924662a79c1c9233207548af81df2436548c1f7842329e6491aa91d2a30cc600e4031808b08ea499ca9183f707e64a04923856b08be1252a91d4f529c61ecc88f938902724392a90d51d2501547e23f929aa9e7024401c8597082e10b4933928129ea1c343d98801243607648af803727260f0c10494f2aa3b077ca8dc70d243554663c8878f26b64b540c89393034a069c1b082a903ea0dec3cb87e705e5545e02a94b0a1df17340308245288543b687684b921dd52b602f94acaa2b0c8c1cf551386ba544611386038c06453aa87c29505a95436101858ea77b4ef4893550b848e190aa84c57d0c59541e302914f8126081a875d14f21d5541608f8022aa071c34893550187160e92a7fc707226953f62a294e4a9f714fc39d54f980ba518aa77d4ef226553de17484bb14bd53d69ca93c6a9e710fc05b54f185c21bd2a77c6a1296553b62cf83c4a9d7069ca1983daa9d30cfc18a54e7807e16a41e654e586d6059a877c4bd22b543b687684b721dd538e172943aa9c31294a6854df8cfa17e2a6ec5d12919536e2a28164a29f12e425d914ea9b305942a283caa9af01a49d954d58b5251fa21cc4390135387670e8e1f0a655346a4e8597006a214c99683c4a94f0164a5354cb8b820692a4ec5970bd5525ea199448a90f016ca045443a7aa4f1aa1fc1410a0550d63b983a6a8471584299541b8a820592a04d3c70b9a090c9eac8110f8e) (q (ReplayFast.packedGroup 6 0x330aae0c6bd2b622f5c6338273063246baadcccd11992308c671853710452f3617d82852b7a55e40528bcd0192018c03595c8979b05642aa854106d20e7c1a792ef070e0d2c3b98167020655e405280fb02024ad4ae095c7046e05fc011819700fe572c0f785f90ba2570c2b595b9179a308c63280dd01aa0c647934bcd8ee21b241398bccab731dc436487732b7257345e6cbcd17ae2f3c5e8860b2b6a13bc93f55cd8c7e030c83a55b999a22f5466b80c32b71572e03895c98ad60552ae3c3690a82059c3b887732af2029407d8101256a08cc316857b0b4a008cae2c07f03e1570e27c83e7024a1392ae0c5850b1210ec011957109020f9c24f55bf844e0d74150957d8aee55f2adec2fb050a15041b481672b770e9c0a495b6ab7313bc83755b78aaa15b2adac6b50d6e307a661c72b0e5a182c29c8cc285f70da4ada8a812b6e09ec52183810186287453f8159256a55e42a0816714f208bc17d8a850aa218fcadd87710e962a0c44a853b0c164b0cadc55bb950229e49978a830c164a7423d90c085f70da4390838b0aae1dac110875b07461aa407482c105f60a82adbca7f2b6a28741b4959d150a15441c28a81256a29e4adb8771150614ec30595b911064afc3a595850c7e29745218321260156e639486b514f556deace8a85074a0e24521863f018609cc83d847b23d156d62468a7eab67188c99755b18a72208aad7c89525861ad439455ad8c1656ae98a874aab53207422655a7a7161b2aad2d5931045568e44a92c3104556861cf959f869608daacec38b0ed60e92acdc5390d6a1cb259bc611166d5666981872cab2f1c4cacac78b112d564e9819584ab2320a4254558f877a13b491d558d87120e92ac5c38904cd56262a094e4ab0f1b7c3a4558586fe560e36d8748ab030a443f95531aa62111a446c83311351ff63fe888caaff42a40b69114aafb1614316557b83560982abcc541264555de2a08168aaeb0e1c19183a2a1e70e3417a826a9e9343cc7a4806100be3d127a4d0f31ed201747a450f380a6015402b90f2a75f01541fc85cd00fa4ebc1ed54d78b46555a20ec41d29ad49162d385a9248955ce073813d00820432ab8c041021e05640b08532a59301ac964556f8b9a0692ab6c7f72ad7209425850bf81d20a82302c60506b908fe85f847b047d55a612987d50f3d559e2ab875aa8cf00b4a10d4672849200e01494b110065082a76c4a729d953ae25a82e129d555962db841f079d558e2c286caaac3117c3c2555f8fe61f2410e555b80520ffcaa65559855a062aaa9c67f0d9d552e21585f8aa8b0fbc2fc55418d4a0a82a27c041289d54f602283caaa5f1034a3f55298b32555aa65c5b700960f428f2c20706b918163028206a17f479485f52a3805a01f2948c5850aea1b2a923c5990b7a19a4a5f9556a1cb133c20693b8a067014c013807c9f8716dc025947e847f027c11f9032899311ac070c4c9098614ca04fc0e12522027c7e190e507de1004923929b808a54ba07cc0f90321486e12d80c8a1cb479485f90e52a51479604f80d11f85466612594caa2bf102c1e750e5813e3f0c02b929b01c24a442de953d004a01140218041248e457c8728597285e027c7e18057282e0384948929b254619a48f286630b2e1f143dd95551086486c104839d051a071c12094cb233154f694d809f1f86015c07092910b7a0f6404f8fc300ae20443ca807d013e3f0c015802d22be491c2db845f07a1038604f8fc301c203748f255398b5210841e7541f8092507aa98c8210ff150b62e3942ca53f0abc94f551f8b4e17e2070c09f1f86038406b9032a9e7168c1e1529f8b420642933c295061d03e6a7980f890ff1294aa340e1a536072c8cc85c7013e3f0c02a81d722be00ac43f81a5049642fc23a926701c250f288fd4f50f1d21fe04f8fc300561f143c9807d01c221fc93340e1813e3f0c07083f5008a491a43fc09f1f8611d406890be847f027c06b8fc281c3027c7e183ef07ea21fa04fc0e1223e027c933806900724a7c90d814b0836022a04fd29f2436027c2df823e813f4a7c90d823f223e00e4070842d013e0fcca98409f81c2027c8f2951f00ce466403190bf294e10b43e2880f009e4a7c90d814b07b612d4a9c8504aa3f447c01c80e1253e486c0a5808b085a038288fd29f243607348cc809f23ca54f488f805d03ca4a442e081d922be40cc017820f10861ecc96a9445217e0694122951eaa7b40cc94f921b013e47940ec81e5039a457c94891990b321704aab87b325aa529c85f80e1085a554ca94553b82824e42a92c38725754a7e94f806500c654ea94fc0e12a72038494f84312a4a556485f5525813e4794a92919901c24a7c218953d08ea11eca429267253643940308245034a1f0c3e287f1101e0f7425a85050282447c172831b055a07748af552583a24a7e07092910e124a7c95193a5248e10b42b5954124ce0fcca92805f2a955506aa2919901c2178423a93572a7754ec85f5525aa8a46640339291254603842b5842d0e124a7c9d292472a82027c8f2953d2ab652148728475006a499ca92942fa85e0f62aadd2a301c215acaad90beaa4b198ca92849524ce557621f83d928720f0aaadc0e1085a55660b6954ba23e0504283531d87864c742f55545a5220384384929f274a491c04f91e52a8a013c034806324ce) (ReplayFast.packedGroup 6 0x1c49a24a5d84e23072521ca3106d6056433185412af2059c0208a4315061c7c3b8873f265e16b423286310bfe1804adb93e50aaa12040708502948755e404e836b0a82059c0ac83650c1a09d453d888b0f9e58344438a4303e60e2452e8a850e421dac2ab835d07461d6c16082f72c6f1aa485f4a7bab3629ea52ec3890aa2220c95f958514ba09fc4bd5635ab362c22b19c367074558c638995950e911d3608d874d25834b040bb4a8194fe1234540562f870e25eab16c7f30f920862b15c55d270158a638d871919cd589e1459434ac4b142439756238c7e1d1ab10c1ab04c5587e1a1833f068206ac131874f06190ad61488319056958761b583a2ac371dbc14583a6ac3316d42d88742ac2f0e2413f83a4ac2b0e2414183a4ac270e1c19083a2ac2318e4b07c3d3090158360fa82710439582e308853b0e6158261bc932e908314ec4205607a6fa569aad4d32b0fc256a2105c33b04160ad2b00c4ef0d6a1c4aaf2c49909de1302ad4c21d06760adaac1c8290959187e0db93f48c2f187c30b858e999b15346665515870e5452287d5ab0ce2143cad4886892f70c841cf42b985220c6415c497783260a5c16a42fb8512523a047c2fb011e29a46488af7191a4ad41ba897b12ee1504974816701ea040c6069583192a580464784f92bc9580664584990d7e14dc27784ad10522224ad8558386ea15040b380f512ee25ec97492b51916323429b96010efe325c1c285512b06579464796058932580aaf2c1252bc9580e27786d9095a22443a4560186ea15040b380f5256a322c646853709d613e4b008c8f104a1264ac184acac0313e4647854f12f625dc95f882d160e313caf88c97070a3332af8c53f06ee155c3b1838f265e1d6c3ae861b2be157fe3b38557105a2c1c627838f0ca21d7299dc3772675533608994ccabfb064c16a55fb8baa17e2afcc63f0e9557be36895eeabeb16bca3f55f385221afc15c55eb8a7e2c42adfc5512b094b862a092e0a73b1ff4223408f85f6023c9ce8a68ab07059c64681030d7a30329cecc8d0d7a4e72047c2fb14d2023c9cec32b18194ba62a0939c960f13ac27c8c8f191a153c08d86dd25d11dfe2ab87630ad9023e04782fb191a0bec64882fb14d22c1c148877f192a0ddc4bd89770a7e2bdc9ced2b302ce010405280fb00451dfe3bf83170a720ae23f5c1490ad91dfe07a8af706ea57e2047c2fb19220bec5838a6915ee4ad46458c8d0a6e57ecac18bbf06fa0c5c2a08167018603d40818149028a04ec60682910f5e323c04785530ada0ae464a8763192e0f9c2a886db00ee1dfc0cf82f085730d8caf5408f85f60c5c5838a692b062efc57b80c32bf615040b38103181a0a443d78c8f05c204ec0a2814901ea4acc04e8c8d256a322c0ac804f002625d44bc837d041201b403785550ada1234afa8c930bca09cc27284e10da2125c295849b0542023c0b782b9112a1d2464b87630ea2325436495bf0442182c8f142b98fc24b0c15c95b1030e32540f58763072608823bfc7e70fd24b0c44b95b10e9257ca047c29106fa0bcc3f387eb0fda1f843bf879d0f620adc15c80df02ee0cd401588430a1e023c9ce47af86fa153c08d86dd02ee0bcc3f487aea67714fc99d5583ab0657ee1ba8af6ab07560c0a28af72bf332442a08166ab070df418b8af7192215040b38c8d01ea040c0a48c0d2b6e0a4413c81ad2bea17940f5818705721f7c3f192bf111256c464a8763192e1544ac155f585220df4afa82b706c632543b18c970aa257de36d87492b2a1c42afac7e10fc621dc44487112b621b6caf9cc950ec6325a583c2fb160e29a2af8c5d7022157be09384e2ab9b1954131533b8eda56ca666c6d90e912c1e1928c4e85f72c1c17d83692676333429f8771265e1cfcaba958d0c46573427c95ed18d22f646728cdb0de62c4c139811b0dba059caee813d21fd57b6286838b0aae1d6c2eb9358999b0bec583933b06d23334142959c999b0bec583933b199a0da4589854102ce03d408183692aea31a4613829119aa339c35f83630a720c64af5c2b70fc622243964ccd86d21dac3b98ce5138626fc6738b13256a55e42a08cd5199a027405580a502ce1ad429c860b01ea03ec39480231112222c4148821089a144c25684eb09de336caf4c1252bcf0cb4af2c07f02a94cee1b48ce107164ceaaf1d2c50e51578619683a2abbf0e2c1b48765074a577698d8547045e4cbaad2c10305b12c1ead28663160e2c34aedd2b5092957660c995d70e6608daaebc19305ad56361b4827b2b19569658382fb0aa20da45868cdd256a0a246678cc70a6e2f343b78cdf0d6a56941cf834b070e318cac28895258656c43948c210c1257560c98236ab4b0c8c1948c632b4a3082ae9c0f502cd574614495cf865a50d2ae6c53f2b6d2c1e17d8b072b970cb4ade55c78aa613e42b655c189d61c4aadec285074d2f3619683a6960f2f3417d832d0ee62c3c9808551070a2c1c3a5863f15952c1e3b88b11112a4b0cade8485160d56f629d860b0e521ad45844bcd85f62f34adcc32d2601330e0368022979b0bec1968bcc974f2f5c5d38bcf1766564cad84c1d8c7e56aa5e6c36905f60a141cf83872b7a15040b381030ee21b243b992b50aa20e145e686390e96225496195b91986309460e8c1f2b6a14e430587289987570466995b506c6)))) (q (q (ReplayFast.packedGroup 6 0x2d840808485191a322c29b93e526fa2dfc60686bd01ea1c7c0c48c970aa20e145b581590a66125c4ba856b0eda580c6498c8f0c1e09d452e95ab177e18e424084d307ca135404f8b85189e0c6436d9220813f50a4a8f809f22361c0c380920892eb1c7c2a081590a662d8407d83790ada1cfc27c938b093d06265bf854102b2155c0c4837926362d843b1932f0e7e04042d6960683132dac4ba8b7f0a8206224bac55704ea09bc6498bbf10971d9c34fc653170106266068c950d6e1c642ab874516d60d844ba897918ca15b43b384851926322c3069367014614ecb0592e71106222c19d81f503ee1f3c410878d177e087c226867526ee062428985bd0da2191434f884a98cb303464a86b70aae2dac1b0856b191a1b2429c8c650926322caff88832c1531965b58c930c1a4b1c8f6863917020a32631c6d10619317e375964e984f1b248f64c258356533c1314c23824a0552610c5ab03392f661c786f4974f1b64af24b8187221d723d7c32b0f5d2dfe2a092e2961f040c5b047af867a023c58787ae96c30de40b34b0786f22c1c98d4b0f981a14fc57b837902ce04040a48c8d16c22c3c6494b618a7e1db4adb4b0f86f24c6c2428c8b0a7e1dfc64b8551070a1af40b380f5013a05645b583610e3e0c5c13a93e5016e183c04995ab14ba56a431c8bbf112a43cc3a486db189d2c1e23283a88f5f0c9419e808f15ee12345b58c0d189e0a441be8c93192a183438c83650a820c5c35b938f1106222444587e5105a1fcc3f1879d0f1a2c1c0f981f504160adc5df80f502ce19c419f8639159602fc3d792ed191e044c2a982f30ada1b443af87769597099c50ec1c704d50cf60478a1d15960cf2586c38b0ed6595a56dc53f2c891e7e148831901861eba19ec32d067a2e04b138b7e867b0cb419e879f161e586c586836b06ce2b6a586caeb18422c3408181670a8a337c5e98cc7162307d413792e6961f33743cfc32d2c4e308c1b392e1161d0cf65b0833d0ee61dac3b88ce5070a15443cf8b0f06c20a8c1b58aeb2a2a2e9c5888c648f3f2d8419e87730ed633942a883850ee258a467189b5136e0d84196826d072e0e6c13f8bd503ea2c3cb1d92e702b21504abc8c65199233440b3883f014e56c407d80231106048c0d887f3051e0c2a19ecb6106c20cb41d3826d051609fc5ea80c3070207d4587836b0a8255e43f5957519a2059c04e8ce518ca03d438d85510522557c3f9833d0f3e18243ef87b10faa332c0bb824d19c60b9435f82b696fb03ec5bdc49d01e52d861968cdd05160e9c3b48ce1070a15445b0836b16192d861b08aeb2a2a2f4c6318b1183ea58ea565ca1d011e2b2c586836b16222dfc66f8275065a2bacb248bd319c22c4e1c081f5018618fc5bd4b11961a2dfc667860d06ca09d4acd888b0f9e2c2c5e981f52c1a4b9c04e9325198d2c2e1b58aeb87124bfa565ca1d011e2d84565838b0ed614343f596570c722bac588860d15b621ae13a86b710d64e3a575c76b06da14fc39f877f161213e4af64acb811e28745b08acb16260dac2a0957902ce040c6138cd5013a03d45758c6905220d8433183190d7a0adc3f188892b362df46734aeb86c22c24a8a8ce70c1a566c44587cf2c1a09fc5ec4acb811e28745b083850aa22b2c1918b0915d62c2c1b5854102ce5454081826d0d920d9430695b50e56220c44592bf0f1a1d2433184850cea18cc3819218961728740478b6115962bac1b283230aa20e14b1a8883257e1d24b2986d10db22c2c0938b8583560c42575cb0915d62c42584c36d0ee255d2575c36b2aea54543b8826d04fe0e145eb965503ea18fc06192d09597023c50e8b610cc62b2c13a8aeb06d61504abc816718be027407a810317fe2c245be8c669707030cb0682530fa21f225bec771184a332a584c3610c1a14e435f872f1112222c3f187cf110e583419d8bb3056e0e2418b8b8495972b2c0478a1d16c218345be83650aa22874ac288952586566c39586b716120dac0b38103183d2df61b285510a6a564c3974acba666023c50e8b6117061dc45be863f011e287466993132cae0e24565531386da198c2428a8099a71dc4665836d0cc655e40b38103184b11945404b838aa20e14588836b02ce334c07a8103184a0d8414886db06321af4989874896fb023c50e8b7d17054cce2a095ea99970db49974b8396c209d42a883852b561824306860f26662e0c1b5934c970759145888bd702ce15545c1838902922e1613f839e970715441c2856d0ee25934ad588990c1a332a5bec08f143a2d840fa827101860e145bdc2530faa2264b264b6195720dac2a0816716f6040c5a887eb170a2e0caba95e116c20e2459f80c30c7e1d34ae38b7c8e9b15441c286df0e992e0e2a88771170656c444192bf2c9a561431f8b61167e09fca8a47eb8a820dac0b3838b0ed6155c3f583a2acaf0d9c19483a2a237446c0b690b4ab07560c444565599ce59445eb565396262b2cb28c63f2c99593e093830eac9b0e142a8874a99971e3424286710c1e332ab25c5570ad959261c587650745591e21e809aaac7040c0b14a818ee21cfc9978a438b5a558c3184a1d811e2a045218a1cac8b1dc4997564381c21202b20c35d058203a4086563f8a761cbab1ec1f52abd58ee38d86db052222743a4563981d61a9e353849e9487290c53f4a7b85fa) (q (ReplayFast.packedGroup 6 0xf471448e58b3600940ac821127261ecc3db885d10b623944998d9291cb17f4333864310de171497647d9a6b61f62431c863009600fc69a48639a8a00f470c47a78c82233c01288631c921e9c2ce93930f6621741ab834d048203646c9934f0bfa199c32185c51b05218e1ab834d0c82099c120815b02ba4d8c06c8d9311ca4d3c2fe86671b06171402b864307b2203c43148e59afe0fd497647a781b235ba320c6411b52057406787a7019234b23d3c0d90c8336a41a283570476233c4728e3b1c92147c29385310a5a4ab40128d6f1a5616749c987b325aa19046b9869b80aa50b2320c5fd0cce35bc2ce802527264d6c42987b30f4e05e4006800f068a0d4c8728d8b0baa073c9a48d7b0c8235fc1d5931310921a6c2c785a70be6365c16b82af16b14c4e2e28d8308ea24260698d688c8335ec6b78179001a003c1a28353009216a46b582d50b1e0ab434d8909167221242e186411b361b8c5ae50e58b7a17ac1f7840107f6100c6bf8d831b0e012487293b9266e35ac6b684b505c2014ca364da9868a0d5c11d88cf11ca38ec7248da902b2533c6b48247156136a628f8531119e00fc234834506ae08ec4728e3b1c9205746d4818f0f6e216c43780cf019236d26d4c03f02ba38642228b41048e03246d44e3b9c92364c71d803f01b2356297fc159157538ee6c9853102b2147c23489331d4936b623a935e91cb0d141ab823b0a62056c0ac851f02ba4d8c23488e51d4a364c22282131575239628f853102ba056c9b18469119e0d141ab823b007a05740ad936311ca50ac10981591267111455d48e58cce17f401e815d02b64d8c6bf8d2b0b3623946b981c51b1616f497f48e5848a171c02a88d3a9260692467c34506ae08ec0ad834d02ba38ec6d6817f030e4d8c4728023076a233c4698213269a364c6bf8d831ae64d041318667048a362c49e81dd0bee34ac1fa893291a70d5c0ac834d1b1e3bacac982631c8e091446948cf868a0d5c11d8dad02ba056c0bf88cf004536b671d834506ae08ec0ad834d02ba4e3c6d682630302008c72488cf82b2233a6d6ce492666533c298815b0a4e05746d6818100460ed42404e499c924c4c6c74e49841e084c7124dad9b5a091c1218e489b5b14c4293851f0a5a36b4122935ea99f0574064538f9c760d141ab823b0a62056c1a6851f02ba39a46bb8e6b1c264e3c10a84690766008c0c082631c6a4ccc12580c91b6138ee1a28357047614c40ad851f02ba38ec7348d7711ca384c9c784690766008c0c08e3508e6063c72e87b30b9a018496a81a508f6030c6d8538f9c2608540ad815d2bd6111472c83b3004606042bd83cd084610840f548e59aee39a4298815b02b2147c0ae817f26c6008c2348e59088a239271dc34506ae08ec298815b069a147c0ae938f299e11ec13095ed02fe4d8c0118469076a38ec6b98d691afe360c02c940907e60fd46c581dd1a5538ee1098e3b266557b61a6834506ae08ec9c7847b04c2533c298815b0a3e0574aff82132bda4ccc01183b308d238eeaf584451c76090c6da55ff9ae635a46b7824304224ccaaf6c34506ae08eca6781590426232a3c0c3ef0f0157ae0ad815d1222244c01154cf868a0d5c11d815b02ba533c0118d8f02fe38941078159119556d6ada84731d7156d62e680612b69533e1a2835704764e3c7238d8f07660ed47508eb90062173403094cf1c4a083c2d193930f664b54adad44508f6371aa67d4cf1dbe0774ab154cf9c8e0ed475c80610b9a0ecc75083f3299e203c1ec54cf80c217340ae87c5294e06946e3824101914e3e0ad815d0302008c9c78d8f299e3894ac9c1c32ac703646aa54cf82b2083c467538f8a3e14c41d98469076a4d34108859d12264e3c6bf8d83006e533c6c5866b0b7e0fcca5fd4bf1085533e28f8531076611a41088913271e35fc01b83b51b0616742ed83450cfe247c30589250e86547c0e883ef272634aca5dc7bb00ae505a9c7c3b3088a4e3c74d81d1285703646a2538f84220ecc335891f0d023ab29a6c3b5076605649a68213119d4d366bf8d831ade166c0e181c51a56362c016840100ae19ac2df94190bd54d066c98d8f0b260d141ab823b1aee056c1a6815d1ae6098c1229333042235bc0bf9363004635fc1da8d8300c20fcc9a5533382b60574482890100454c4e1088d6ea5ff05740ad93631afe009401e8d2b080217ac42a879300fa034c02b8d6925db11d46c152e183560c940f752c18306060413050f3868e05a2673d31b00822d82672c2d315ed3386100826699bf187430a858e8d871b04361858e99bb15fc2b986ca99a716cca0f947f015a05aa10fc5290a46138a10dc21f066a086a668c55929761202667c43708d1332633d942a998f06c4188431581d206ac18a4c8b86f21cfa19ec4c50a65023e19e808f14d1319e1c292c0811f0cf40478c9098cb151cb044b618a8e2d825c0c55d0eb52dae08182da961f16b49a0862e95ef16d40ce4a5d8a8e2c3a3d7c3250362079a24bc55907ce1202134c65f04cb09a41a58264813f0dc4ab1408f8f5e0cf4047809f15ed06262a78385093214dc35e9602813f2dac5bf8c0d06c215040c48c97070a154404f8c950d6e125c44192bf0e921b64647855309f215b44bac48d0eed125e395960b0c1a322c2498c92813f150404f855f0ac656da04fd31b0a82) (ReplayFast.packedGroup 6 0x16ec2ea85d31a723524122806129ae394696b81a49c7f01346c580d91aa133960238ce49beb120c0474dd18866023a6b5c47b04c124264848d6b009924ce6a483f31a8921c643883ef009a19046e8840107f624cc6df8d7e926737d423a8dbf126537d66df8e909ba321c41f7804d0c8234ac0678d2d08ea35241f98d451b7f16bc8194da580a2014c6df93571b4935b62d78d6c9ad711ec6b54d9f883e40ca6cdc5850c6921c64388d9381ba01326b5c0d301b235a2438cd6b10e23534209808e9ad7013469589091a92033c6968d6b1a8a364c6ac4d9780c24d2a6c9c5bd0bca056c0ae94a510a24e541ec83d500be12d4698812f026e4b8406449099a5624240264d6b9a560134320835702b60d140ae9363046a34d49238d590bfe35ac33c8d649ad716bc22e863090e30134320835702b60d140ae88711ad634ac6a285af26c608d469a92471ab217fc3838d5d1aca1ccc33c862e9adb11746644d6b809a190438387011ada35ac06c8d969adb03646cd4d6ba8a203646cf48718c821c1c380887114f735746b294511ac121c6320804d0e021c1c38684eb005a21c46b58801265a4b5442994a514f652746e88d6d2626364c7604dd180aa09cc0d24a7b809a190438688711ad64cb442994a50e021c1c2df8a7a9b27149c2968ebd1d8a3b2471f874f0d424e0a53dc6411ada29ea438c02d0e021c1c2cb87910f264cb442a83c5294a13bc6c988710b7e170453d83b51ba219e47848df51e0937462cb8a7b076a3942438c79310aa52946c9878f272a52746bd866310e229ea6c9cefb1dfe514477b48718bb217fc1da879310aa52943c792d50f224cb42cb8e5110e201540d2824108fe19846ea874f1ba135ee02b83da9adb11cc23a8d930196372a6b5c02d0ffe50946b580d71af535ae06c81591ad6365c166810b027601f40298d6c9ceb11cc6a44e7185a6043a728c02d289a0f0c21f8a7b1ca211cc77b4e518b5a37d477d94a31e1137d62d686a128a23bfc72885ff277529ee7628ec928a23b02467c3b3076a10ca026c04d119e399432087011ce21c1c53d4ab98b5a1bda026c8cf1cca2ae40268e610c8239d41f78df51a7a100472c903388ba0f226fac03f1cb20fcc72e93431b620214819816d1be940ce0ad84cf025d39d6730934125d939b62cb85991cb2012c7094a7b9cda514473a404d9572009473088cf1aee19042c885af0b6216b472c90e5009a399469e84011a7a384c0ac81f103d6052453d810b1bea0a8c0c887bb0f2640ca872ce6d1c2639641a2815906a600ec6ed82dd094e0acc56f4ab99cc2233c732864125fe39640ae815b21ca008c6bb83b51cba39841f993411571439632092ff1cb2233c7328d77269a0fcc72e847521c94d360bf818103d64d06216808ea5ff16bc20f8acf88ba0f32467cd7702ba056c56788cf00460ecc72c8031076a39742c38ea50c8216941ab83450d0e392473083f125fe08d470986310b4610fc1e188070f2a4d049898d3ca68310bc047531380ae01f297fc3b51cba0ecc72c8e6107e200c42c585f9085e34f402b81db038a395471a807d28e61e3c73892d5272a4e7a467cacf1d4a19044678e491cc1233e6bb817f1c2600bc1a28357046a16245678ea50c82169446785f70c6210fc1f7817f1c26108420a8e591cba168c97f88010785233e2d288cea5ff060471a80610b9a056c96a9395295a0f6c6fa84b5026e4ab617094489d4b056c0ae946a9adf15f431a4acf9ade396401286410b4a0d5c1a28ea51cc22b3c33b85ff255a34f401e803b046a384c6ed86310b46129421f83c7100e1e240f295551ca92b3e56792ed9a7a4ab606b8d76959f3a947308d6f1cb200ec6ed84a503a239ac1ab8159069a38d413194cf1b62092c5674ea59aee0d5c1a68ea50b9e175413194cf21cb03346d84ea58c8239262d286872a9535be32085a5009600fc0248d6f084a3924467c8cf0bf139266ed8d3d0b7617542e985d11c6a39747388055292a37d46d484b503ce050ca0782e1289238ee3e28e29901e0f726d4c15b069a0d4c097813702860c326b7c03f1a7a00947308d6f0baa174c2e88e351cba39c425b93ae9adf1a1c36748cf8d0a39d2320c8cf0c8235dc6b78e59007e2ae26b7c6411aee39a44678d6f042a384c01e8ab89adf147c29883bb08d219046bb8e69088a0d141ab823b25fd2ae606b8d3c8c83233c012834506ae08ec3208d8f1ade3a846d48d55007a00ec7248e251bd238a455c842f085a3b7c76884a52a852ae675c80cf1b8e0d5c0ac834d299e11ec1318ab907e6074476f4e298c82363c23a80cf1b8d36a632080d91b1d35ce23a8dc69adf363c01f95629267033c6da490988f61e9e0678d2c8c830d141ab823b119e190448480db004a34ac01f803d007635fc7248d6f1266362c3d385cf085e19fca8f47a79ad635bc6bf834506a61e9a499c59b0cd6210c9ad885308e6360c1f985bf0bd5242606c864108f62422472c44508020f0a42bc5cf2aa51e9e6cb82dd094e0acc5aa46418c82233c01287a710ae218c108859d27261ecc42e88e51ab200fc75248e584820d5c1a685fd0cce190c2e288e5007e4d3c74848e586ae0d349a78d4890af0d141ab823b04820d3413385310a3e0eec23488e5126617f43338d731a5621bc42b934f10ba51946a44d73807a036c6b749339ab2))) (q (ReplayFast.packedGroup 6 0x355420f8ed10f7a0234712815d02b64d8c013840b1d72015c2108edf0b7e0fbc03e878f25aa4e546bd94ad096a381c03580711b8e391ca5394491cd20b840e9815702611ef60468e250096001420f8ed108423b7c0ad81590e0e39c4777408d800a108c6aa8027011a37a402480050846355401384211dbe107c76887bd0e0e3bba3dec08d1bd200142108edf083e3b440ad8159021e0b342b7c70d1d01023600284231aaa108476f859908163ae402b85bf083e3b441f78d2929621e3c383870d0e024e547778e811de635eca5684b52a3252dc72340058ade001c0028ea1011e02346e3806f00c63ae46aa83fb29aa3b7a07cc5a1056603e2046c08f000a3a842b7816d1c0e01940398eb91aaa0fec76f953927190016047856f000e005c1a6835311ba355420083f5005a0ffc76f8eb91da2174c6dd80731ca238942d180050d2a0784a8f8e8106163bbc37f85f91de615dc3de40058ade005c0038dbb1c8e38940398e0700de371c0278357068a39a411b824325da363c0469557000a1eca976c56f000e4bb2728c56f00de371c0eb80d31cd123762b7806300ca371c0b68e068adf394476f856f1b1e190446e8ea104b603346e3425b82ba11d40648eb904b616fc1f98e4700c24d7a46ece511dbe056c0ac815d07664d34011939f271e3b449ea84731d720fdc46e53d59b8e0604723835702b20d34775826b049623429c7d38f1aaa15bc32081df1d02394476f93a50e123bba9cfd38f1aaa15bc320934d03be3a047288edf02ba056c9b18e250766008c0c08e470b82363c0178475299e3ae4120806126be06941fb87c11da24d6c9d2929f1ddd4e3e7288edf02ba056c1d9934d0046060472385c10ade190402a938f1b8e11d475c83fb26bd4e3e2b7938d8196363a9afc15d26bd4d360ae8e511dbe00fc6aa856f0c82363c9a68eb90b7e0fec02b80cb1b8e4d7e064824104b60f649ea8e46a69b00fc6aa856f1b1e11d40658dc68d6716cc359456f9ca23b7c8728ea10ade00e46aa92f18802023a2b7ce511dbe4bc475c84731dd616f41da90e51d42165c0ad815902ba02cc6dd802308ea0824723817f1b8e389402c824b006e15ba999d2d727254bc67288edf25e2023a872c04521c94bc61fd83f31aaa3a8401c90e588be4dea819c357068a05640ae80b50172010c11b4e51a06639446aa5033a06654e475090e51cd24ccc6f492f11c4a168c9a68e47039e3a04aaa87b3272a034c6e3847508f63ae477580570b8a4d029a6c357206643941a292f1046e38947348055269a200496a942d2b6a3baa9a6d5391d4200b40ac934d1d720fd4a79843f01714d3623a80d31b8d4d061fa83d8a5e354e4750802d02b605740bf804325e14cce87295391d4200b41ab815b068a057402092ed046e05fc978c1c50046391c1da80551d720fd4a1e52ed82b2057405950e5aa723a8401681cb03ae07847238e251d02015487287b30f764b5440293cb1de64bb413c93e901a2371a976d5391d42168c016815902ba02cc05c8041087e37a4a79955b07ea3b449b68eb8a1cb168c0ac815d272655541048de9008202ca819cd8f1ca2035c6aa4eff87ea023a728c357068a05640ae81dd03c6013411b8039016536ee0ad815d030201d4011456f9ca24e4a08ac049021d00160bd92d5034a06842b781150009362e2c985ea9b072b3c0348db507e636ea6bfc44516812426484943a9aef35241fb893325fe35326b4c9331aa117ee02685fb1aee035c0668d3d00c636c22fdc0dd01b6035469580631ad101361a28159069a17ec02680891afe07641cf8a1a9aff17ec026808902b2286c02684830c820d141a683a50d1617ec95d851f009a02241ab823502b218cc5408a24809b013406d804d011e35fca678d829aff19042fd8acf06ae0d346c5826704c611d46bf4d8b8c8217ec5678357069a11ec23982611aff07446bf4d8381aa35a26bfcd7f1b160fcc6c14efb87fa023a77bcefb1dee0fcc1fe8eb09df73a4474d83f71d2d3bde77b8eb4959f16bc01f8423159d3bde1f88ecc9d930d5c1a6815d01923b0623f82629c7f0fcc047490987de24226c9cd650e663572484c5a50cee4e32438c4751b8517ee43885fb1c7d1ace20f83c88bf7364c1ab8909068a17ec11a86b302fe056c0ae83b526a13af675285f89b270d141ab85fb046a24241a694cf038a098a59cc345069a0e7a359c5310a4e12022fdc6410d66364c2fd47a78b4a18c42be85f88d671a1c2d2845d0c6215f436745fb809a242432085a50d0e34ac75e86330c5e17ec0ae815b0b12161c01186b30f4e19049788d648f4f533c3d346b39a8a35641ab834d1d821acc6968267048e2ce2359c43f08ea35242e281cf038a35046ae859f00620eac1a283531a6a0b5c0bc820f055e555c5ad87b30f76212440286b3078d2ce66ae834506a607140e78d351a820b5c10782af16713b066a28d5d0b3e35641ab8345069a0d4c69c8263048a533c69680591d82011c0ed8d2f05b23b246a04ec19a7234d4aab92d728593af66a28d5906ae0d3475e81c504c6076c0e28d39048a35943998d4102fe35146ae8ec1008e06646978ec9894e3b161588ba89d831a1c0ad815d00464ccc13a893c9d7b35647608ebd039e35946a087331aba39243858d4c9d8334d41078d5906ae05641a68d3904c609145584ebd9a6a) (q (ReplayFast.packedGroup 6 0x39269ec1cf0bf634b469e85310a4e356412384811a8254e46a285d51a9a0d141a983b51b761054020951f1a5e0b546ae84a51d8936b643880bb1b1e21fc46e8d4d1a7a17ec0028d511b8e356433485bd1bf635241da8dbb1b5a01046a28d2f07fa53826fdc5310a4e583a6e3c0bb1b1e35444388da50bf6001423288dd1a9a149c1a685ff0bb619ec33093490e0e35742d68cc90c5a08cc39981f105fe1d6a438c0bb1b1e21fc69688dd1a9a34f40028d3900b221c46a48dc71aa20fdca044dc78176363c00288dd1a9a21fc6968d3900b221c46a48d3d0bf654e46a283f1281121c669c85fb1a7a36b42398d451ab2371c4388d509b8f165c1fe934a9b4b36942fd4db184821e0c6b2487f91ba02ec6c78d4d0bf600140ac846501ca11d487280b9004a01040218d491a8a08246978d3507e221fa6d1c32d03cd363e2fd8e351b1d360e2d18db091bb368c6c180691c6a23726e1c08b029607a26d1c0bb1a7a360c23a80d51a59360e05d80051b8e368c6c185fb28d224cc0474d839c6a368c6e38005159e03940268d8300ca370c0b68dfc9b07018c6c1808e9b87019404783f302da37ea6d1cda3017600146a88e3501ca013403180651b8605b47014dc7885a371a71ac00700720132712c0611bbd36c601b8db09bd3018497d4dc79bd202ec2fd83ef083e371c6a24e07a9da0acc9404dc7800a11940ac80e5017200940208043041234bc69a8e192a8e1eec25388051aba16b46b287331b8d37a6216866307de368c05d800502b217ec6a48d510b7e43942328de91a8a02e4021949d041234d4429935b1c31368e2158da29b8f00dca79843f28a5368e00285a51c0e57ec2fd80051b46371a70cc0370b464e4a6e3c0051b8e001470385a51d79381e34380049bd305640ae80b31bb7189405a4db5802e4f226d8c3c326424e4a05dc005017603942fd48dd9b1e013205dc0bb000a001c026804501ba396446e83f507fe397473085d31c91237606e88dd1b6a397246ec007009a010406e8ddb0086384c0228e59004a001405d80571bd239540e78e3511ba173c33b82411bbd237671a8e6b11ba4bec6d84de99ae6505c3dd4ddf8b9a510a6e3c0070a62149c72485cf090223761ab834d04c6533a33bc00d001e16941a2851f0bfe19dc2c7866111ba18b4057862e9b6b02ec320c5d30c8200126b9c5a32aa921c62e986418b4a1a1c20a85f8817700142fd80bb07de51a4320887107f610046da8e9090e302ec2fd800507de51a43208e9b07ea21c475a4d5582fe010c01140bb81760374732487181a621c2694c5af008a34a205dc5fb00f2001405d83b51ae60094016802b005236ec6d68d549ae717ec05d8d73076a371c6dd80451cb236d606984751b69371e2fd80bb1ae636940028dad1d9239640698db49b5b16bc8af4da5800a368e00380e49ae735cc2fd80791b1e010c0f54d8f81ca00126b9c0bb076a17ec6dd80411b1e034c6b984751b45363e23a80d11b6135ce23985e101a635cc6c785bd0cd22154a688793094a01f423a8da49b1f363c6b994a51b61363e1e980bf1ae652949a14d738a62149c28f852d1b59355670c8ddf0b6208cc0ce82c903dd02ee2fd80dd017534a623383d08177397402b800502b2057405d800501ca16fc0ac80431c2634a40228e591cda16fcaae4d2981720824421939707b102ee012802d005639647098467046602ea46ec8dd0f06044246ec527069a0d4c29686ad0e661d6a401c59707851ef62e6886c8f0717fc3a786790cc1190673284011cb115be205845d26b914561ce8776894308bc23280b888873ad41fa8e9a852716bc1e4425b824e05420bac15d243505ce0ac88da81cb11949bd40a182b223b2046c1591449001600280a11aaa105c75c842f1dbe16fc2168ed107de056c0468801272a52b43808e071de61c340328e81060204fc096408d800a02846aa842f1dbe10b4768808d1d42096c71285a3006e0fbc0ad81592a9a37a401d8109028a15ba050c0a11d72015c0468ea104b6389401b800507de01f400280e51da210ac76f80a11d7216fc02b808d0f7a3a82072c0a11d72015c0468ea104b6389401b800507de149c29684eb01ca381c270807d000a01e4050808d09d610cc75c8ea107de0d1428f87910f1e4cb49ca944d28be52b47778ef30b8a169c35094dd1dd61b143a7932e81cb001403c80a1011a13ac21980d11b8e01ac07280a11d72015c00283ef0396391c2e6935e81cb096c0028357068a056411b804d090602e2050c08d1d42096c7128037000a0fbc320807d0c82200c6f4825b1c4a001420a8edf08263b440468ea10b4600dc0bc83ab07de34a41ad853102b6149c2968791265a4d6c1e283c30322210c29b84a105460d84ab88d8f041a110c0508783052611d46e3817301ca05c428a417382e605d4a624803800a105476f84131da2023475083ef100619060288d7284b700143208eb9082a096a3dec8dd0f1d19060028e511da210ac12dcedf0f7a00f46aa8007008619046c7808d1d42032c12d8dc69ca31ef400380430c82001401e83d3011a13ac0eb84328f7b0234750800507de1ef476f842f082a355475c802d00ae071403e911f1c8d1ef600287bd1aaa10b476881d90add1ef606b87bc91bb4e549a047bd800a05640ae8d8f090602d2046c08d21ca363a046c0050846) (ReplayFast.packedGroup 6 0x50262098480a8034bbc08853f583320b529eac18705ad4f263689376a78b1c8438f8d24a77319449a0539f8ec24b7a9cbc10505a94e3e31083a8a71b04941f184e4a6f70ef42255363830a3baa661c72503fe0d72175c2eb0499093e661824ea6bf18340fa8218a6af030c5f9534d830e07b29a5c0c317bd4d0e0c981e8a68315743ae424986760924178533faa6a3272990c0c7295d4c4e0f4806703e14bee3f7888ea5db4fa400393e4a5d31b1416b52c58d8a0b62960c0ff020e008a735c5f7050239aa922c5b50d893b467308b890e5e3b42764c35106860d5c764521b82362a728ccc35106860b5a88fc2990d5943964f989f70b1d3bce3068b889ddf10ec3034eeb852e008a736c6e91cd93b7e07f80229da333ac4208b8c9d8b059c76281689d934be4a86835c9d8b010405b4ebd82d2059c02093e49d73064c0f54eb58d5e1caa752c06d03d53a861c8933e9d230a641ae4e818aee15cc37a42bf86de0afa73ad2d7032139c62ae8756857f08dc15f835c8e5f14e4306872e9cdb1b8c2c74e6b835602240f7464d8c221932734c6b51a19399630592c51cc3182cb1f464d81460872324c6490c9a163a72ec10306e205aa72ac37102cd39460fd82369c8f0dfcafb480387e6200a33bc5cd0ced362e2e08d8a9c6b015403e4e0787f24c4a105c361041518de004863699a716cc6694e03870657e2697c27d1a5d03de2d080f698bf015c9a04933871e317a3d7c07f0f5d05d60ba89329bfb0dc4ad24dfb86ee57726efc36f2bad374620195169b8f00ccaac4dbb80aa466241ec05928891c7638e883c9a9315446a44d3d86fe34f26d8c03729e51e0e2eb87829b5b0184ab74da98b4a49126d2c36d2c91367e1ff944c9b2700d4a764d8f86ca582a3bfc53f0efd361e024952e9af7199c2e282470bfa190a6bbd3c50df61c0c380920c907f056441f48638b62218a3dcc2c50f711e962d987a49adb0ed46dd4adb86da2b6a645c547191535a621494e69acb01d49dc46278096500230cc71f02b20de43a186270c3214cc24d858e9ac306bc9874d59a6ba51a411a4d5582d2339c05b4d49870a1d226a0c1ab27e934f62a695869a73155c1c7875a99a70f242a28cd29a6b177426983ec9a630dd49744d2f835e193c9874d2d8efa4b7a695cd891b0e14ca661d2bf0e8e0bb43f94a7b8ede4cd2484c38d2af523761a883412ba9233e13182670122330a43fc06d27bd1d661c886530eb1218e02182330339200e01685970b7e01f43c8878f265a4e541e284ef1af51ee607495408f4b01241e84689806e168c1e24677a95a50ccaa445fb82b605746aa4531899a1bca293c5ad28a50fa639981c78ad61dd20bac3fb08023a4207bc2b3032100be05d8005005e1a346b2402f81ee17ec6a8800502ea001c6bb8d49005e0fa402785bb0a4d05d607b8d49005e15cc2fd8d51000a05d449983f7100505d601780bb01ee35240ba81c70b760fa4293c80b07b10fa6017857d0ae617ec6a88005265a4d6c34486770c61071e03081c71a7105d601780f70afa15cc2c0857f0a62149c0ba83e9277612021f4c0f71a9205d4696805b1a8214c42938d39090203dc017857d0ae617ec6a880050bae35849e587c1265a4d6c33b8d6d0c6235a434441759a8200bc75280f71a9216ec2fd8d51017605740648175048234e403081a51bbe1f0449983f326b6012443193891a5d03de01783e9005e17746b085e10bf635443d2887f0e023532017c02f0bf603dc6b48d511a8a0ff46a693570f4b34c423a816d1a5903de01783ef1b7e0012017c0bb000a242453d822f045619dc6958d350f721e946b2802f1aba233c3999426805f17ec6a8802f0e0e1bec3848d4d1ac23504a3a88dd1a6234bc15980e301ed1a2622e868894f734f42fd8d51000a3534383870114f534f66ac8d2f1a7a35046b285fb1aa202ec002856b073a1df4399808f1aba107c2ca8d45006a381c0e98d349a7b17ec6a88d3d000935662fd8d51000a23746a08d3d8e123574a148d6491bb237405d49098bf6354405d80050b2216bc2d885ad1a8a34d46ae80371c0e34bc38487071a82353446ec1491aca05641ce8a1a919f02ec00285ad0e6618bc3168209045610fc22e8d351b06351243fc4cf1b51200e6cf8d4c8d13351421f8465100600c469546778bf6354405d8005041208bc1158d2b1a6a00bc421464188ba18b22fdc0bb000a169434486770b9e5514002887f0cee173c3208d490bf634e40308db11bbd21fe6b086770c8235242fd8d39000a21fc6a082e7121121fe0f080ba8cef17ec3208d49017614c429384810cee07846b08d390b9a01840ad834d06a6350418693cb0f8a203c1ee84b5097a34c4438c06b026d19de32085310a4e120405d85fb1a72352400286890b4a05742e88677019201ac69885f907de0784a718d408cef17443208d490bf634e4030800501761a242d282412a8a377a2fdc1cb01750396239826a817721fc05d8d8f06ae0d3407282671cea02ec6c786771aa221fc1a680e52582369446e8d4d0bf60f4c1fb8871008a3742438c15b02ba008c467808e8cef001443f8357069a0394133867b0bfe098405d8d8f0bf6119446e8d4d0b4a0714a9c8473291618b469a8d451a92082401b83f12a8e128c6c940e590fe237405d8d8f0bf600144388dad0d0e17540e28d3d0cee))))) (q (q (q (ReplayFast.packedGroup 6 0x221212ad317070e55d4b2b836b04aa2b8a336d4070435095698b957506d61ac430683a704da09fc569863f07060954b7f889510d21d1c381866ca62f1ac451b9317154d58ce08d96a6a62f09d498b8365144a0dac1908a61049e585c525531786ca28941b583a3074e0e1c1c4826d14c2093c5254ef3864e58ca127c63f0e3618340fa824f10ce19c212ac255262e48723efc12500c60552358c6b1050a0e9c1968aa48d63348438d8b9b16620dac552832d15d655d46848bf326ae1ac463f95dd0a7207d42a887df1886027cb119535013a1abc77996488fbf07d41b286bf052219343f9971719f21f7c3d687d30a8a05dc126816705ca5c22b96cd252b623432b51c5ad2e5908361b0820d055e0a94b51572d8ab21b2c2c2938b086e18c2b8ac60d2e2945c61259170ae573334adf8c78ae5302b40b2549b82f6526c0d15727a636339c6aa93e519c15c9602293e4ae473ddc7bc83f71ee95c86b4694e081e7127407983550a654e862ee93a0ae3f12641de84a8ae3b11ac9c5571b865a586ab8cc37d070a320ab8bc1f506c21e5ab8ac6b70e555c4e2169484ae230d8c398570f8ae616c4b07570d8b6a583ab85c63f04e64c5698a940eae1303d415b56918ab25a42b83c00900320432b82cb6119ce0432b81c27f050a180ab80d5b1194d5b26961872b05574cac3cb82ab04314c5e98b85ff2d915bfe0fa83650e324cac3cb82a526bd593e5b98cb9196e32ec5e3828d2c9d5a067798cfb173a183c6904ef3ad02182c7795681ad022e6ab7ec65f2dbd02be0ca80aeadf70ddc1ae56f9ad9a2f1a613c6b7184d5bde2d986caadeb01b49f456f38036005406456f18dba13bc3894edf86760a3c76f824ca7bb0da49ee56ef8bd246a2ac0c37b2b015bb635e8d0aadd71ad461a56e98aba163c736865b0ebd02be0578234adcf1aac24e82a0adcb4c0cadf56e3982a0c6462b56e1853a0c32b6fc27903560e3498756dd88c64bba14fc723053e0d72b6dc019001602d2b6ccc812b6231cab6bc63f0e995b5623d8698ada70d8c73056d1832a02140f856cf82fe06040f456cd84e632dab65c03901695b262b98660ad8f0a6c18756c58b82069ab61cd2517ea3204a078d20ad831bac9bb56bfad3246c2b5ec27f071225eab5dc6a10de150ae1c7942a8d770e1c19083a08d6309d4ada8bf28ae31ac435d8570ad73174c2c756b7893212aaa64d2bf1c05513e02094c9289d5ad61c18cbaad671a8466e86f0ad63182430783a916315776aee8bb906fe2fdab57c1130da22e12b56c90906a23502b55c29b1a812c3e8d78b0f23555aa619d82a5042d5a9e1bf86df27b634f2b52c27f074d5a8e3fd888f0e55095631f921e84a3095419c8250ad4316ac11c55a3ab4656fab4fc5a70d8d5a760618bf4ad37006c00680b4aa5f5a64a978c82ad331b6c36e8d18ad2f0e241418a7aad2b1b6cacb56938b320642b48c48107be1252b47c60109015a360088007016d5a2e00e800f01654e5e0cc9396ad132a542798a7ead0f18441de968588961ff4420568390ba190a768ced119f15a063088cf8acff08040538438acfb1194319567b96e609d465b487d8c1a59223f7c7ef10f959e62ef86f4acef0804b235675830606041315665a6425992443c36504ea18344439673a80e1caab38c55b0ebd59be8d59127042a3fbab36c5b10c5d21ce3928872acd7196432e858eacd315f431756678172591ab32c26519c206dc0114e918e463a42b31c04100860b6ab30c43d1d89564eac98c8aacbf1a8498486c4911b223425f53f5893a14ca083c371020e4fd2b2ec0a30c1e14dc2874edf833e0c2a31bc37102b21514a9a883f0c6e3b7c72a49c99392273401153d58d5e4f52b2dd2c32b355966441959aacab0b542da82d8ac9f18fcb2793f323d1594e40e88270892144c254564f8c1a18fc8f3931723d159261b2821d280e1cc2b05d60b178d5916692864d19f94cfe326933eac7f0d94acd5635813a4c92b14c0a30c22086ab11cdfd0692595ab07c1e903e2019c9a446038c060d72b04c5432c11582e1378b72ac1318843a156078b624c5a127c3830fa2093aad2c38b2b49580e2ea9348abff4fa400393fcabf71dbc1d152d18c7e0e0c9688e02abf30e0cafbc63f04a557b62f486748c9b0d946c794070c9957ae2ee86f0abbb0dec1c18c8289831b7424c84ef02361302aebc5df0de156d6139826f173556963b493b8a62702941179313004553b62e794ecab270b345b0558783f609e411b450f84e60e0c31f850eaa97195caa5557b8bca07b2ab7d3e9000e4f3aab1c5511c8d55762a3931b045e1d0aaadc22905a95566031806704c1187e091861eaaab567c1d0540f86f6503a2edc5db0cc155362ae875d0eb6195c736554b8cb61b0aaa3c76f074d551636d9224a08341741749040aa8707a434283a69ddf185c777858eaa5f1b6463c551988fe1392a8bc295061554366ed8234aa0b0dbc08380ab02c553ce9d38728a9db17443af54e78de6412aa70c0390115535e2e886f0a9a3002406454c58bd219caa57c49f0a65528e1c18ccca8eb0b0c1ae546d80ca04caa35c0390469514e1c583a2a8a301ac05e544d850a4aeaa22c1f103d2019c9ef5443815608d2a19c559071e1baca14542b8dd61d7aa14c6510ebd509e0919504a82f1b6c8d8540f8db6588a101c2031ddd) (q (ReplayFast.packedGroup 6 0x93c3ab86c9201a11ec8644b8184a6093c1c58b8084a7094c96f824ea0b317a404743038b6a1b1a129c253060607840ef832b065a4164b4e886b0d6e1b240688fcca0b31b2482c900d219211ec95350598d920a348068fcd252e035c65b90390cca08bc950500da01a5bb4622500d8d6e5baa181c2530752093ca68828d1fba0c0c0618bc69fbb0dd408181931326058c5b582d52a0a029435086c5030a0a5414b857300461bd443fc07f024a0532181c24f0752534443f908d2dc61b8c18181d72d3e416486482af18290c0e12783a904a65344146887f13264234b7183030112576a181c24f07520dd40ac8721071e4be4aa6819703da07241818f370442035c7ee487f88f621fa12fc25f060d21fe127855d0752094ca68828d0eba0e3c43f96e322ee4ad423a8495240a0fbc0448061278e3e3c40880d70f2a403403e8229005644fa129ca71049e0a14aa28321064e556c2ad93810c7228dc5528a5704a62a9aaadc24f07160ea41b587212ab605642eb86f50b0a1aa41ae9507040e5c1c0b1555bac56093aaa2c24f075253461b594529cd35bcc734858ea887018ca68808aa84f01fc9f4540781da0d729eec0c3126921c675a88708c0b006414d8604a62b0654a214305815604040b140ed860a03b21d4caff0752093c869c38b27b93ad600c8013019139a66da801d019121ae0618baa8f971574239938087530ea457f46b183d2079c04485f88c7b0abc15690d287530ea41278a25065a3692076c0ed0a210ea61d48afe8a231aa415043a9944a093c1c5965715c62ccc560824f07162cc412986392681094e306886a849f093c65d824f04a6572c5544253849e32ec1278b9f0752094c6918275155229746238361263602745b080f518ca182464586af06f255d464182912e322bac5fb81f52c1a030caaf87c90f9a14443d587d10fc605dc12682e5056d0ea61278cbb0c7a572c1d4463d84a60dac1278d251a462e7c13a860d0752343429c8e690c7a07d45758bf68c7b3494b2296352c910ea61278aa884a72cd4127c253049e0ea431e8c8b18ca37ec5b085ad0d62297460a87cb18ae1b2c36d86a11d6a47bc0a280dd1f9d2e0e06382648f970ea431e824f26360294129898f1326339c5b086b101f6008c63282331bf61eba1d4c253196e093cb3d8b730c7a05641bc8547191631945b0931b07521abc07a809d0f96315c1bf86b114ba30541b096e32b525a8c44a972a8f97093c31e931b013a322c63285ad04a632dc5b983790752151c0ac967b0e3e1ac452e8c1506c22e0c1c683850d960a741ae96a303e632bc10e87cb19992e0e5b9967b196e2f1cb5a81f52c1a1f243e880c32bed1ac61298a708c7b094c57f43a98c12183c1d48c9c84a7094cae5824f06da094c5758253065a093c1b682532aea5774358931b013a31943048c8b14ba18f41d3826d17063374b5d8eb52e162eaa75ac3192a892e0e5b28bb9180a18fc0fa836117051ac6127836d04a618f4575836d15825ac4aba8af12e162b4a129c63d049e0db4129958d144a31946fd8609074a292c1c3970b14c1094e31e825304ea28da129c24f0c7a0db451296172636027463286090d62564c38d8a4b146e295c1c1825306422982358c36d074e0e8c13683870712292c5128a610c7e319430493148cdb0d84aaf463d849e0db438d8aa52aea31fc1bf832d06da55d463f83a7074609b41c48b3117e631946fd931b14ba18245cd809d1886094e0fa83610522557a127c24f1972093c5388253064a0cac62b8c152dca5c02129c24f197219b4127863d15fe4ad41298eb50d614c5e2d686cc9d6b2bfc95a8c9d0c1614ec653898f13263ad406d80d501ba4c5c33495af2c994c5e95a849501123cdc78d8fbf015610ac99080fb255d3ad613c92b523ce12540448f8301a2035c83d8fff015608cc99081f101f610ac9574253978e3274b6696b50c7e094a31ec24f0cda1ac475a863d16e6315c98b8c9d269b5b94420531795fe54d45b9860d0c7a263c4c996e3262d43ce2a281012e513b4608f96aa8c7b59ec5b983650c7a32744208e65111617940d584950f9e02249a696288c7b59ec1c28b730aa2263c4c98aff2a6a30540d5860d071a0b84ad586390c7a3b44b3f826b06a20d0c6a0883f284d3b4612094070a8a11948798ed0a80f18341b2919b034611d43e29269101e01841ee8ccd26065c5298bce8f243a1194768900d019a4232768c4370a8a056423c84650a660594075810126413ad6127967b2c9d1ac61278a708cdb32dc127c66d049e0cb4553424f8cda093cac686b10642577475a92b5065a292c545863f04e614ec305850f26ce19c4066833525953ad61968a248e8f1adc723466dab7a093a12ac1032ab6027a129c5512b59093e98b832d262e1ac41d3826d049e2e741c28b3306d655d41d1838917ea18fc0fa80c304a61f5444c96c2849f0e9c13693170d62093c1c2855115820dac1d18b8d07122d1c31f80c31c06225444c92c30faa56c41298b57066a54d49b38ed0849f4c5c35882550e8e093c1c4965707460dac571424f8c1a0d941d3826d280e0dac1d183492cba093c5d58103013e588c16a809d1d6a061c336565d980a2ee463995352cba31b2a03c36515a6093c578474784aa1ac41b283a704da09fcaee8747049e2f94442d6e52b611d1e5dc96d90186) (ReplayFast.packedGroup 6 0xecc2db858e806307740e18e4503b2075439283590a5e0d6c292834f0a3a05fc1da84111d3e28fc77393a1298e16442da81971d9e3b942519425078200c421f8d8d282a105c1308dc504862f3a51fc1dd038607540ec83b51cfe1c94391834f06aa05fc368830d147e163cbadc5b50dfe3b92babc24308fe371251fce4505ce0d641a785d904c63b8c1228bb3011228fa208c3b51c8a39fc39283590a5e1c8c1ad8525069e14741aa817f0b6e10449d0858f1dce0c342ec82e704c63b8c1228bb287d31c94297835b0a4a14740bf83e9076a5d5c2db93a12eb55d5e3928359069e1c84bab8e391cf21704a52949d1d0a198c2ec934f0cc15d5e1da87250a5e1c8c1ad85250a3a05fcbab93a10b1e1764bb487031d555da6a5287031df95d5e2d885b52eae1704bb3c7091c995d5e98c87091de10fa61ac834f2eae5d9c6b5878307d239ec71c847b290e36ca3c1c5bf0b8239021f4c7250e424c641f485d70cc2198ca4e8ea30f063aba1f4c70926321c84381823f1e061c3476c83e91e155d9e392872302fe0ecc2db858f0bae5d6abb2ce392ec71c0c727575baeb65d8638687011d155d6ebad8e7d1d164e94bafc6fb1d115d6e384975b2ebb1c0c76c575ba74a1c0c7815757aeae39ec75f94a50e121c3474a8ec3274a3acababc5bf2eae3a1498c87091dda3be4390870d1daa0fa478057578b7e19a4a5285eb0b2a5d5c8778e3caeaf43bcbab5759959e3b4ababce391c9a1c349d28e42aeab3adc74f83f51aa55d4e7e1848f29955d462e6883d2e9f4b5c70c570186da5c023ecc7d904ed5d361089392ae975d2c1f983f720215d2e80783fd20315d261088fe6ae8f1594070574586d6058a161c2c3217d5d0e02f84bd07b95cee1b482890749506601685bf28325272b9cd7392e763eb2ba0c353069a0c2ab9fc47b250d5cf68ee91d107e2470ab9dd23107fe496ab9cd7391f720fd491e573987e20fe47cf573780c20914a1687bf8f7e09dab9ac06301154f0e2e693c2ae6749241f89268ae631714424572fa72a0f72b95d18b07e24602b94cf7307e23dd2b85cb8f0c2233b2aaac3692aa95c261b396a307455c1e8a883f122891cf61b6873cae031dc439f56ff8a8205aab7cc36d0ee20e92b76c28506d25452b3bc36d0ede4e3ab1dc38519994e1e3b29386913b1c6c0fa889d1c05560ead886bf2b0558161c281769ddf3bbc20083fb236955761bb955c8983153c2604e6b864a39aa1f4c68b07d1200e02b88029c0f00ac703521b86fa486a768c3251da103de01980f68cb30314b3b42038cb2080a1abc357017618241a2823a8c33151c30c4a818a7e2a02467d675119d57662a6960486ff0dfcb1d550586de5762a80c37f17610a7e0ad829ea15b133cb665063aa02418c856824520dd5406a82950122d55bae1b2872cadc30cfc187551b81fa546ab6cc39306b94d2e2ac84e08a4314849a556cd80e60fb2b61c5e10b1d3bbe8dc83f5238d07fe2c781ff1ddd5ad6b2a965d9f2659747d756b19ef23dcc1f98f74ad5715cc1f656a786e61d0ab51c349067e0b5aa3bd47709015a7600c800b016d59ee0bf967aacff151c3a1480986ce2022aeac36f05120c9c1cf834b2ba94b069608166acab595491983f524a159ee0c18236acc759547c9965d87e63e82b2ac3fb0802489ab27d66327c9591630480baaa371274a8d5517824e545ab15d35d07921e142d982daac47151c98d80911aa958362d385ab05ad581e1938778a207440c90782ef22e52bbe36d8aee85330a5c14c4d9b8aee366a14cc355053252ba9b1c37126c60b6416b817f258156f60bf95bcabef0f34006858eabbb15ec2c48634aa370a5ca8d4d6f8ae635baaedc009000e0322adec18103cd56be0a58506ab5b0e3c37196e0ab5340cc026555f8b661b12aadc3ed0afe127aaa6c06b00da545aaa2c26f17893bae1b8815925f23bac1ae534386564d0aa82c24704864642a80c24b23ad53262bf94018ae61b12974c17f030a16342bd92e8a7bb3fd410a912c90c3171c430535789e62dba9a5c52909014b1616c86a1254f5954962521b8a9e046c0bb4fdd8b1615e436546578cae583255cc17702263b7a435c3e509d1195ea6487c88c07380c9818e6088fb0a44b8b43a9824606dc1884255813a11a2129c15904a9093e129826d0752093c96f96f906d65402129c603075221ac5388a5d04a60ea44358c8b18ca16b40ac824f0aba1c842a392ef25be2ae43ab86570cb611f483d93dd0b1e11b49c5447d88fa4e2c734486b849e157496f825307523f7419f837110d61d727eec2530c0629c4127855d07523f743ad87570692486c195810305aa064cb0395352d02479a90dc24f0aba1d5c96f886b88f621ac83d4fdd84a6180c538824f25be0ea47ee907b10d60344a9a8f83184f022424a486bad3a309c4354fdd84a6180c538824f25be0ea4779832b02063f740b1953525d93bce364900d23d92e0690d8a608c07094c1d4836b2a02093a12ac5472801094e12a83a904a6093c6fd92df051909561d48253191631941bc824f0e420e2c1d1827f050a0de40ac832116c24c6c3dc860284a70ea4127825317020dc47798a7106564b8c28b875b06920e4412a828c9de70e2c7794b81849e4b7c12983a9049e2e0414692b5254e4d5cb4e886b0aba0d8c3ab863926ce4d2a953c24f0aba))) (q (ReplayFast.packedGroup 6 0x3f0c1aa834f061636241f98e790e461c7c39087090de250047544d8986aa0d3c18587230e3e1c8473d87090de25004761441b806200040ec8d89083636bc6f18d930e0639ea6c9c3f31b25378e76383f31d5536be9d28daf1d16374e3848f029b5f1c0cbaf441b88365d847594d8983b20f54018800107de075401e85250a5601a46c484e307da15cc1a783ef068e0e7c23a8daf1b260ff4700816d1b8136be1a3851d079a0f3c242816915fd369e1228bb69b273aac3818e789b1300c400081d903aa0d3c0348347073e14741f7948502ce2bfc2b58bb39d1e1c0c78543d580020fbc0ec81c3069e0d541ea8881061a2f3c5d943e9aec20fa25d9c1d900020fbc1ea888100620fa41ea800107de07644409761006128fe24993e30d310f560ea81c303b2000401883ef07aa3f0c1a3834f06aa10440a084d1061a0e7c5d983f31cf6390451f8ec697670d1c1a7839f06aa0c347558e3d1cf228fe1738a5a87ab0d3c1aa83d5061a28fc1aa834f061a0fbc1ac8347082216dc20d8e7b1cbe390476382e7159e0f3c1cf8ebb047636141098b5e88370fdc1f4d75d1cf90f561ea841107820fa472f83f71cc5104620883f307ee3a62208ceb307fa3a521f4c5730bae0fa41ac834f04c60fbc1a383f307ee390c76a8e99048a2b3c1e79759073e08ec6c4821316790fa66d78e7a87ab0fbca1f405f8e421bca018c00103b207540e181dd0e4239fc7228e6700623adc03085cd00be0f5417082e71dce0fa42eb8ee3285a1f1440795510de50fa6391872107820fa437c43d59cfe1c8c38f872108220f549838ee70dfe491477243d59cce39141ac834f04c63b8c12283d48823391475b803d06b20d3c1aa830d08221bb42eb82631dc6399c12283ef068e0d3c1cf8bc509e254ec76744118e461c841e086ef07d33a7c26883f11d9d017e0ee81c31c8a00c475b81d503b239fc1a783550616381442382e50f861fc473f8723068e0d3c38f839f0636316c15186b706063b92018c1d503ba399c0e18e4503b2017c0188e451cfe38141728355069e0c2c1ac83e91c8a39fc70282e506aa0d3c18583590835017e0ee81c31c8a076473f800107de07541ac834f06aa2204773830d05ce017c208841b84c20f561a3834f07a9104602f81dd038639140ec8e7f00020fbc4408ee705ce0d541a7830d03aa0d641f4c34708fe098c1eac39f1761017e0ea81dd1cce070c7228031848a017a000c1dd000200c41ea8eb6806300040ee8031038653d472243d58002077401892d503b239fc0e18e4503aa399c1ea8e050e461c8423a8dc50486016441e81a1279616ec1708dd31dcd0f5602e884705ca50b475b81a100bf5d5c771400180624e5496a81d903aa070c1a7835508220004185805f0b82529c1ea83e900ba5524a168db31d0a39f4a56847f1cf50fa639185250e4214ac6fc8da707d2383423a8dff09c2018437c942d0bae38221f4ce0105ce51cc20d43d5a94e17041ea8df91b4e0fa470682e72892106e0d18dff048a11fc70443e9a98e4f1c6ff43d58b825524a0e8e8b298e4f1c73d405f8386000401893951be60f543c18e4100be0f621eac001038637cc0ec8e3906aa0d3c18585250a560f542ee8e4f07d2390c27184bb05d253dc0448c6087d3106c04743d5876a1c94391817f0b1e16d4bb3412f8de2393a000c1c303aa0764018841107d2214c99680010b7617041ea87828003070c0ea81d90062104496a87230e42000409794a7034e0b845d98d930bba374e26e86f89b274e5496a942d034e0b846c987230e42374c37c85d7278e3afa6e9c4b509a20f6c6d7c70d1d65364e39187211d0a175c37c84b509ba0f6c73d4bb380624b54a1681d9176636cc742847f29ea39ea5d9c03125aa50b49ca93cb1ba63bf423f93c71d8d04be00081c300624e5409783d91c8104be0e181d91c7204bcbb143d583860ed401e87250e4605fc1e0858f1c7a16d40cd8e4d1b26376409c93ea80032ecc000812f882e2202000cbb30002070c0ea81d9006210441f48853265a4b5409780612eca0f546d7824508f63afa6d7c347069e0e7c8ba43d586b21c8c1a787210482098c0d185d705c20f0437c8e9509a23acc3ff94251bc63b0c09c9352825f070c0ea8031272a0d641a78e4100b636bc097847b04c504be720976900b636bc0328eb507aa04babb4c089011d45d65df808914812ece0e181d9176645d2bb2d4a700c236f28bacec122ea5d8a1eac4b507a945d603087031d8d3b0673d80611c712ece0e181d917660d3c1aa830d179e45d45e78ec1255a3a2a760cbcf05ce1c3476c4bb3838607640ea803108224b545d99765294e374c3818db297670d541a781c303b20c340ea83592ed23b0420b8bb2aed3070c0ea81d900621044bb48e4f048a11fc77e576986aa0d3c0e181d9061a2f3c956c7030e0239f2208d2d5082238da5e7c4cf147f050409844119cae53e46fb87210e0639cc3868e63298e134472f92ad0de500c60ec81d503ba1c7c0188e671cae1c2473785b50e064cc4739403190a220040ec81d5038607741a7835507d239fc72280311d6e10443689473109a0b9c1868ecf1c0a05041a3834f073e296a208c1dd038607540ec885107d220040188eb708223894722441183ba3b9c0188eb7038639143918721048a3b8ca1d82e1260d0f06392872302fe) (q (ReplayFast.packedGroup 6 0x23946b18daf083636ee26886ee9b5f173403087230e421bbca7586f091cb352c69d82e728760fbc2fc86911acd21363928723076a5ae2401c04304524f9236fc0010bca07bc02f87230e3e1c3438492450e3e1c8476b8f070d2e071a2c9c70d0e123b5a206c5b70e461c7c362422b8e12357a097c703047d017e00180011a8638e40978e79078208ac73d85d30bb207bc73f8e850b260f042ec8e850ba639fc039804b076605fc02f885110aa4b543c98dbb1b66103473e8dd11bba039c011809101ae35f2206c40d1f851a3638f86fb29923a2202fc3c10ba639fc6ba805e845704bc73c83c1045639fc0eb85ef0b633624747422b825e39e41e080011a8638e402a85e507f607bc11594bd00bf362c741805f0d1a3a3a115c66300be3a0c3328e851d1e175c745871f0e42071c956412f9c7204bc73d822b1cfe165c0008d4307ea173402a942f0002350c4018e7d0e3e1c8433181c71d1d08ae0008d43025e39ec1fa8e3903ae395c11585cf0b6108ae72b8e39045616c68778e84845705ec33e8e8e82f71c94390866104823892097c7250e4605fc1da812f1cfe16acb5c412f9c72000c0008d43025e3a2c2e583b50bca10040f7817b0bb23a14115949d0b27198c332805f1d0508ae42892d51b7611d46d9417b8e4a1c8c0bf858f033608aa097c7230e4213742ee86ee800700041a7835506161b7c0eb80031a8638e473f80550b8205ec74585930b6239e434e87230e425274331805f260e04bc741469d90aa1e4c2dd45b18002350c0eb8e7f0b260154392852f06b6149428e817f076616dc9d08e7b297a0f042eb8e85009600046a181d71cfe164c391871f0d3a3a242d8819306051a762e085950e0e17ac73e866525fe3a0a2d8c627068e1c7c1aa8ce52589164e20083fb1cf239ec2ee83c082f700040018d431c7201546fc86df03ae39fca0e87c50f2605ec2c983ef08023f0c73c45938df63a2467294b11bb908ae391871f0df60c0c744417b8dbe075c0018e7f1c7237e4a0e87c1265a00046a1822b04523a0c6be80271cf235d42c98e391bf2507496a88510da2170442685eb08e604be3328e84804f009c2c988e480071b7c0eb80010e4a1c8c0bf80030da204bc6d78e4500aa51543e087c50f26378c74f83ab005a01f4baa83b51bda0a8c6fb817b032e374c2c7417b8b9605ec57b819d1dca16442d8869d1dc2516c2fe84731dc537de0218d8d019637ce23a8dc49bdb51543e187f105ce0c6a6f1c1d70e461c7c2db8dd98dfe1b147724dd383ae08a46c680cb1b8a11d423d85e29b5f1c0c001405f8e4a1c7c02f4da79d663a6476a85d9078104be0eb80010e06354a02fc22b2cd9000e36f81d706aa0d3c18580010e461c84001805f2bd6358a02fc3b50e4a14bc391835b0a4a1474390817f00be39146f98e4f00a617749d083c10df216d471e84cd1c9a16ec721812f0f21017e02a805f0bba3b9c70694f90f8a1e4c2dd8eab1b5e35d61f78fc28b771004951405f80aa0ed439287230e4205fc1e0858f0b6a017c6e986f9099a1c8c29287210a561bc4271405f80be1c8c3908ee71d3e3b9437c802d00fa13343c88ecf025f4cb46cf405f8e461c8402f8ee71d3e1be41ff84cd1d9d017e3918721080610047558e99099a1be2001c6df03ae0d541a7830b0002017c1e080032eaa04bc16fc3fb08023a52097c0011b4e352a001cf490e461c8400186f11ac5000e16f8003025d0b7e39187210de23832001c2e50006211ca7c8eb680071c8c39087c30f8a0b7c3c9800300fa12d401686f91d5504be3918721025d017e0008f490dbe075c1aa834f06161c842dd805f1c8a34ec7208e4f07f635d43c7939528de0f6a6bac3fb01ae01f46ba802904523764672976680bf00047a486df03ae017c2eb8ee71ac6383476383fb29f21f143c98daf81ae01f43848d9d00523c0c1148ce51bd9017e0008f490dbe075c1aa834f0616178c02f82e51c0a15cc391871f0e121b14705405f8b76075c00081a70f861f1416f8793101e017c25a8daf1d6e37fc6a5800307de10047e18e949b5f00041ed83ef1b4e0fec7e197549b4f0fbc0008d5307e63f0c6a34c7d9d9e0fec6a746df86aa0d3c18580010a4a14ac0f780310dbe16ec2f785cf0ba613a463e8d891e1531f67a4834f06aa0c2c6d38c7d06b20d3c13187211cbe390475f82e7048a2ef263ec359069e098c3908daf1be6392c17484bd177a31f431f8c7a9b5f1c849e582e70f8a203cba18e09177a09146fb4bbd976e1b645de4da786b20d3c13183550616395c71c8df91cf63a1417784bd1b4d259675783f51acd1b7e0bf8355069e0c2c00081ef0b5600c439287230782163c0f785250a560ed42748355069e0c2c6d786df1bc625946b18ec707ea3aaa4b2c72112ca0b9c1778df89bc734ec72083f51c7936be1da8355069e0c2c1f785f7109a362472985250a560ed427487211e160b9c4b2c9730db225926c4c347069e1c7c39089ad873e1dda426ce391bf239ec4268e8a8dbf149429583b509d20d541a7830b0e42258c4d689c30dbe3a2c72782e51c19106e1ea8d4f1d660fd474c43d587aa351c1fc8e9487ab0fc41ff8d4a80631c8c39094d680031c8c1a7872106aa070c0ec800100620f54185841b2bd636241aa834f06161494390852b09c21bca6c9ce7d07ee39ea6c4c3ef298e) (ReplayFast.packedGroup 6 0x3182097c12f1dc11a765d98ee88d1b1c7c39085158d2e1452320c6fb1d85189e2e88dae8bb34e542ec46138d2e071a2ecc5bf18bd0bfe39187210bbe0bfc37845b78e4a1c8412e85da8b633ba437d8f06838f1c7c39081c68b2b3bc476985938dfa08fa2b7ceab047e11146ce45318e4a1c7c343862c881b15ac38f87210d221dd216fc2df1a960fcc6a3431b8e3e1c843ba42cb8d160e920e9c7c30fe20c6a0e2c5fd0cca184a001c6fb1abd00060e281d3000606fc72f80dd000107160008003038206fc0e2817f045616d416580dd1cae1c2473743c18b263a243838e7c86072a0c53c8611146108ae3928723076a5b0a000c1d3000607040e280010e4a1c8c0bf8d531a86352c1da85e10456163a0e9c1d30002000c0e28d530382350c391871f06061c243628d5e8607000c0e2800103a6354c0e08d43045716d411541d383a6000c0df81c50597037473342c9873e4f8a0e9c00303a60f042ef82c90e121c0c2068f028593000c0e983c10bbe07043468e8a83a7074c00181c1037e0b2416583fb00ae50643318d891e0d0b2e391871f24890b260e98ea9000606fc72d83fb0b7e015c1ec8811101e1e5442a807d01ae4c640148d811d463784169886283a7000c0e081d30e1239e20e9c00303820fec2df8057037e4fb40e9417b8e461c840bd41d38b7e527438486630b6105ee2ef86ee81b31c8c390830280971bec72640038096000c0e98e370002037469d405f8e461c84af5404b81b2214496a80010006074c0258d3f00be0b2c6af86fb0e0e358c6a7817b05c20c04a068d3282f71c8c3908531260e352caa78d5a81b3000400181d30096017c38f872101b2351c1658d5f0e0e353c6b3856b2c0e05ea06cc0010006074c0258d3f00be170406c8d5f0e0e353c39187210df6358c6b382c907e6352c181c5dd099a1bba164c7230e3e1c84a4e94a50cc6356c3bb8321260d036616580028097017c06c804b07f601549d1404b81b24b5442887c50f26017c00181d300960b2416580550b763aa43838e9885931c8c38f86df06063f0c164840b1cbd0c0e2b78ec30e0e3aca164cfc307de102c4728eba8097017c00181db03a60d1c28e817f05960c0c1d9804b0b6e0f040bd841f25fe5594164832726ba05ac31385950bb211cc2eb8ec30df63b1a2ecc66b06b20d3c1318a3f0c82091456a45958e4a14bc1ad85250a3a3bc475d93a10df608fa181c003059603643e2879300aa017c2dd871f0e423a5475486fb1d5e3aac2b5853106421de206cc05500be000c0e980d9080610041fd8303059617640cd869d1cb63a54a1685948d3b0ecc02a817f0c4e529ca16864108e6258a320c7250a5e0d6c292851d1df23afc9d086fb1df9189e392852f06b6149428e8e5f1cde4e849d645d98bb205ec72d45d9a85a05ec74a859588e63a9a0bdc62700960d641a3817a8607398ca168da681b3000c0e9805f01b203742e080551cb60b2c737869d0b290b2e391871f0dbd036602f800303a6036418185c10b2a0b2c73745958e3e1c842ca87070bd6398c33181c71ced0b2e2db87230e3e0b2c366430390a20c0c06b8d78860716dc8af94f51cbd036602a942d00be529c1e0830310a2036432085d91192258e23d8dbc9193017c02a94bd060519062db8d9522be53d475f430380aa50b41e085b70096017c00181db03a6000439287230e3e239432085d71dda4bfc22e8ed50c6a1c1c75c83031df119064728055285a529c1e085b70e4a1c7c4b185d9119208fc33d864092c70f042f1856f1dd923963358d8a91931bec1e087230e3e178c23d8dcf0dbf0b2c181405f9192000c0ed80011aa639140e98e6700be1b7c75b405fa1de521c02f8ee29193000c0ed80011aa6074c7338d752eaa1b7e23a80d31b8905eeab292ff0475017e23d8dc4800705ec36f805f00061c94391872102fe239446483b50b1e16d4772896309ba1bba4b1c6ff1dcd23260bd86df11ca0f04722805f00023adcbaa8daf1dce5d6c46448e591ca1b7c0bd8e45000207bc00185810ae623242ee85d712c6035c6c649639dc63adc0008043045206744b18dc51bd20fbc1e7975492c708a402183470a3a05fc035809125824ff2464c6df02f6017c77387230e3e37620bdc05f000600041a38525069e0d54295817f03ae16ac426817b0bde17442f8830d119225cc26f8d890742258c5348723068e1c7c1aa813d254d25ce1a3834f0e4236241d0897318d231844d6c6d91e1525ce3908c970db63c2a4b1cc4f06323032464c17f0b5621347e18d8912ca3b2a0bdc17f0b5621340eb88e500be000c39287230782163c0bd8e95005a23241f785f90d223b2a464ce5f02261c8c39089630da21bbc378812701a623246a4855118cd258e7208ec7116b51543e287931c6905ee6e8802d07ea22d40bd8355069e0c343908973135a17dc4e186db12c526b66c48e5292e70b9c4b986d91ba505ee7398e4f0b9a26b42fb817b21de3bf24d6c5f926e63c2c122867d1df922d66e883f50e460d1c1a7871f0e421bbc37884b5024e0b846e988b50bee26b47294dd3a92e4f0a6e8ceaf177b1a446c448e58dbe017c001800102fe354c0eb85ab109a352c5de83c111c92ef669d85cd00c234fc1ac834f0e420d542e885cf061a358c1318d5b27960b9c12287c5177a203caa848e5909a352c69d87230e42)))) (q (q (ReplayFast.packedGroup 6 0x5c6f1808b0f7e45043ed88430f664e541ee825f08c20ecc1f992351bc612d43eb923b097a442409f870323e51f6e1d990910066435409c816d22111efe12f83f30b7e378c1d981d5038646dc8bd866b04861efc41e47d78b160ecc3d9885d0fae45ec0e491b71af648dca59923c8faf1ecc96a85810b1653c4a24447984ee37741d983b51dee118412f8de30042005c91990a924e6016c2cd847923a6077c0ea81c9240e454c8c680370b9a1f5c9c987b325aa4e54aa4944907ba445417084b5026d1f5e1d99233006e166c00783b7077200741048215204602dc231853308ee49d41258dad0f824d6c0c8929f05463f7493b447984ee035485442778fb609dc23d927484ef0ecc3ed846124e61f5c6f18ddd076a3bdc12f83ef0b02162c2e282770cce474c93d81df03aa07246ca920722a6463424a806108f24bbc2319023031e1ecc96a939528924f2c1ee82e1288249e213bc4610fb649cc2fe825f0b8a1f5c6f18017003a2664064824104fe190c8e988651b021f748c6827703863ae23edc017003a032412f83f307661f6c437c47b246d1f6e12084610766097c1f992350b7e1f5c6f186650bfa1f6c8bd806111a51f6e1d992350392070c8db91410422247cac3836913311f5e2438663002e378c230825f0fae1a0434b87db07e6474c93a92730b8a17f46c0918d0386454c75c8e190f661edc42e885b0c8621bc12093e9204536062e28d888fb70ecc6f1825f246646dc91b92350b7e17f43ed81c31b1245ea3edc01d0fb65054b658375276a08da3edc3b3236e036c80847d788c2378c1d987db0fae36040ea923d04be0fcc811915324e608547254d8188c25b523ebc4610fad1f6e6f194150faf0a1cb6a446187de18243eb846108ca1f6a6bac981077a261a230cd7508c21a1c345927a88c30edc7068461077218243eb8de31aea3ac429984791b0242a406690229d63161c2bc871f068e0d640008ecf0c5e078c11a4d759c1a118412f83b507660fccba58d7508f203348484e0d8c121f5c1f787db8fb62164345927b04be0fcc1d9923c9bbb0ed41d984111d9d21662c385790c5a1c7c6ee47db8af21a1c2988ddc8faf378c1da83b31dee078c05d425f9bc60ed43eb9183039247140e1914703a249441d992270fb61edc42d825f0b463acc75883ef10b238349298211123e08e47778df7892a36546fb4eef876a3acc75883b7077210fc23194711dde14ca706c3ef076a378c3eb91830392471412f8eb31d62377423280db2031377624a8d951bb91f6e1da83b3244e168c01b800f003a1f6a12fc3b50766489c6f187d72306074492881c3228e168c01b81c9238a003c00e825f0fb754a4421974d203208247ca425f876a496c1da8de30766489c3eb9183039a47fc0e491c50386451c0e89251001e005c3318e0d20321edc3ed885b0b463acc7588581003a1a04345925524a608440e28277087e1c0c1208247016e5b2c92c9349213a0dd412f4e0d8f6e216c1da83b3244e496c340868b24aa21bc92947d7876a378c1f78017001e1f5c8a38f491f4647fc04583b503be47141d99227027e443402e925b0d021a2c92a8e0d24a53e8e7a483b50fae3e8c8e2869724b53e8e18b83b5228e067c1d9922704da07a433185a3006e19fc343925524a6091410887d92e993d261da8eb31d62161c2c085790b163d2492d8d9521c93e5605b846524a53d261da85e91b024942777c47724a91f5e3eb83b51bc6077492881d5238a07647598eb107de216406a899901b642741d390191b2a125423c96dc90b30ed47598eb10cd219ac92a925b24a6365424a847708c24bba3ebcde303ba07541da92510b821f5c1da91c50cc60ecc913800f003a496c340868b24aa494c12285fd090e190c05b885f2032216443747d7876a198c8e292510b82082492d86810d16495492982450bfa09dcb4187d685f70da417d4eb9a2a608449394eab841e4092725c44512253836108974f2859382e8db83f5238937e62e497429bc70ecc1da8de31bda0fbc2c085790bf20ecc1da8de31bda1a44b9c4dedacaa0fe420183ff2451378e6f18e0b0d2237b46fc4e0b87660ed4b9c4e098ab614ca6f6c3b5076637b46ffc3f107ee3e526fcc3b5076659724e6c5870b0215e42c590e5139a182c4fe494b894e0acc4a54de38af216041f78de307660ed4b3185f91f5d378e2bc858107de0ed46fc83f11bc537e61d983b507de16042bc8f911f260fdc2fc8f949bef003c00e95b70a8202d26f6cf911bd30ff47d14de387fa17e47d14ddd8b0e15e46ee4de188ca08bc05b4dddab6e14fc3164dd988f63eca6e8d6952b0936f62bc858b0d89369e36c823e9b3b15542994d95876e0ee42b185690a6535d61d98d749b174b5c94f4d8980c20914a49942c9b030fbc2c085790bf135e618f95169aeb3a6474b92ee9a6715ac92645618ace15849774c698e42155c9774c67894e0f1a17cd1db097a43ea17ac2f905e9317e2b9857d0c61068e1738245034529e60298a78950716642f54a79805601f2534c2a30d8d28fe1b59614946328c406e80d51e5928c683780d11eed270e77796b092e716b439993fa92c7119492e48e58b3a5d32464c3a7073e0db43ba43c5806e0f12428c53f2e01213e2ee884e8fe312e470747c39d1e1c3477446df8a4a14ac26f8d3b1ac6352c6a782e7096e) (q (ReplayFast.packedGroup 6 0x54544b586f10db647ac87380dd02063f2c0a28912804323c445f89df00b6161c2bc8021002e003c1db83b9003a195c4e4891b13fa36f43ba862d139a1ad48718721020612542ae95712062036c06b8d7b01123dea48dc99311e222fc4ef836b02b21604010858b003a1c7c2a3931b14ba35543b289531fba557450186bd0e865454113896b0de20a8436d831906ba0e54910465793ee264c47888bf06d64c94a9a92b50a8a02744a98fdd12360d844de89fd09461d943a1854b1406182432b8aeb127126f64fb899311e24ad448d8275117e277ca9a89530d7a3f74992809d0b0e15e4393860d110e18bc8f181f5137925ee1b5897a9b131b6c11f4d818d8e1adc9504d7b93260a1413f891b162224e26bac6bd25d527be2a3837918ca4e3c4f74a1386ee56ca4f7c6231aa9274635b91ae937b09fc49c49b78ede26ce3118cca935b4c0cb2649a78c46394202dc05b117d258e1bc816a929b3984305888b1042112a02dc05b1325252ea8f81ec91d31dec127405b80b60a2c4a580f500b623a4a8a836b11e123a62c0858b12d623a4145832d074e1da450186f10db6244a474c8e905164ae2474c3670652162c474494b81ea2d84478491393fa15e42c589530d8e1adc18c922080b7016c47848e986924a9a02dc0f506d6059c2a2849501ea2d841b581670a8a27342c385790c5a27f44ef97450b16016c36286b5085a3f04007801d016e037414291e280b703d402d89b313260224196815691bb12f488b44a38e3e05642a392ee85bb23746ef42b3852a0c741c3830a82130acc97784a312260ecc75681590042003c08482dc89470ecc75681591db6128c474491385664bbc1a28159069a244c0a483a311b524f627e808e92270ecc756815905bb37bc25388e885670d541a3800112260acc16e893d000238cc1d98eaf129637c249ec0011c660ed476583b3028e05244b28e8f055e023c27d894c85bb0b740a482d685671c7c39085810b160acc49e86ef1e161ad450986d913dd24f61598913127a13dc38f86b513f924f638f893d0d6a26f2159c3b31d5e167c159896307de24f24b1c3b31d5e0004719803725020f124adc6ef13592536390895b0b02162c37789ad129924f61da8ecb0766005c007808b12c90ace0008e330042003c15182b3123f04346f8491387663abc3668edd0946277a487c3b707723c147838532920b269c4db85870af20edc1dc89bd0c5a182c0028ef50a65219643280d701ba3fe2432cf7b01b63c5242cc0cd01a23c523eecf2f01ae3f623edc1590a8231a2366c4890d991f663ec89d10c22247a3ecc60b0c1a244a3ebc489011d1b3602d808e85f30be48e240cf8aa6138202dc7db0fb2378c1f785810af2016c0f187d70fb9016e02d80cf07e20ecc1fb87db1d3e0ed477b8d950d991f6602d84f3130d09de8e4912b042a3fca12fc3692b41033e6f180cf07de15e42c081d103ba17e433f86870d22198c12f81e300b60ed41d997072e7a5ccc935972b04221efc12287d884bf033c1f785810af20ed41d985f90d2248c2067c3b3076a3bdc0678e9504be264c6ca923084bf033c1da83b3001e0fbc00b8de300b6022c914832d0e1a097a067cde307de005c007808b076a016c1fe88592292016c1fe8de30af2003c0e181d510ca067406782772a6a236a13bc90f076a003c00e8981016e028c80d40cf876a471c8c2836715d60ed400b800f003a032484f8243120a09d4067893d04ee406a432c3b500b60ff48e3886512c6035484f499987124eaa4b1c017003a032423d8389261d21961da805b07fa35d406d901a90b30ed402d83fd10ca48046f18859230a07248e38d7b1332406c4b18d759aea02c446d4963876a003c00e8963121d35ee1da805b07fa378c432920110b2461400781c9238e0ecc77b801d1af6360410489638422258c05b4d8183920ed41fe8eb7074e365448d8581002e4c04b7693489af70ed46f1901b13330ed40e480db238d219602d83fd1bc60ed40a290db094a0cb44c34859833e00dc2d1818700b60c5c43287bb100a13cc1e381e9087e0ed402d83fd1d6e0ecc77b83ef001e007442c925d088a406c05b82871bed21661f7868f10b1219601b85a3076a016c1fe929f0322497c1518fdc8fbb50d42fc47db80b613cc4ef47d783ca378a366c3b30d9a0fc41fb92428d9b0ed41d9923107fa498a230c5410ad9097e1d9825f07e20fdc8fa425f876a0ecc90083fd23e1016e3eb8de300b607748ae825f0fb6018436687d708c20ecc91e92830f7e11e43d990b325aa50b4b9f47db8fae378c02d81d1232d1b366f1805b03ca07440f1825f234e45ac03086cd0f664b549ca944927960b848ed916b0b9a01842c0858b2aa21bd2366c3b31bc6016c0f191b703ba44b401b846123aa166c0f291a70fae15e42c58e19031e4a7c0c882091fea4764151968b18ca1b323ebc05b07de16042bc811c8f7f084470c447984225d4213bc487016d016e13b825f1bc60fbc2bc83b5002e003c1d9801d011611e41f9909100b608243df914103aa06748db80cf2e9602dca96968a8f7f016c10484610766097c23c83f3246a09dc8488ddd076a3bdc6f1800f076e0ee400e8211042a46dcba581c9016e45ec231853308ee48dc33285fd04965194a488dac80b7097c1d9827708f20fcc848805b08c248d42df800f07de) (ReplayFast.packedGroup 6 0x13440c894dd0b323ba2060ce8f000238cc0338d6700560d3c390835501820b84099822d1ca60c2c09580731d9651243e0935b253e3c1ca6e86772d263ba2116c1b1018104ce1a78355061a01c418740c19d1e019c6b387250e46149429580c100ea01c47658e0f02663c2c27482e9097a31840da896507f636d42d48ee882671c8c39095d681830304785813300be3b2a099c0c11e16394c74780671ace1c9439085cd02661f146d695490482383c0358dd710da092c73b8f010bae1a0c33041339ca617340608f0b1d1e000471980671ace00ac39187210f26381c76e81331e0e4a7c3d992d51b5a5524707806b09a2375c37c824b0bae3c02099c71f0e42597a060ce53009e3a3c0008e3300ce359c01582e727961f049ad929f1e0e03040398ecb026650ea060ce8f000238cc0338d670056394c02793cb0f824d6c94f8f070f8a1e4c1738e0f14f204cc76583e7018104ce11689648183383c729804f000238cc015817906b20d3c0378dd708e63c04135824b125a2edc08b80c10f0d019e74783590a4a0d3c1aa852b026639dc1d0806300ce01a40328dd704c2394c7658e0f0616090c17289391e1613a425e8bb687430e842f5869d03a2236e391834f0e420d54186830b0ba236ea459c7230e3e22ca34ec5eb0e461c7c34e88b38b4e1b1234ec0311e163a3c37f8f068bd73a3c2f58677800238cc38f82a3055e1b2478345eb9dd20e8434e94c71d9616fc0008e330b3204cc73b871f0cee4e94757803707e606443dd935b100a214c1e185eb263210fc33185271de919de7748e8f0e123c1a1d0c3a11ca607443e18edc87433b7474781330742383c4598ecb108e19dc3e0935b128d22ce1a78355033e0c2c02f819f0002149429584e3276607a21d0cedd1d1e0e84440891287433a3c0998e771dba22cc3e0935b033e0d1c1a783a106b23b2c48f88db1e02098c1228bbf128f000471983f707e23ba47579539159e36840c78ef492730004391872129ae511248fcedd1d1e244e3828f0a91b7175c6d785d707ee0fc477495531d5d22ce4598ecb0b9a018441e942d1bae11ec78048b391023c2c2e581a3107a3c0423f8dd682673a3c0f18ee91166244c0f18ee90392394c46d8e8f000238cc1a78355290a37c49c487b325aa53e470781412a76002c01f8eaf07e63b2ca6384cf061a04ca489c1e31dd2072472988db1d1e0004719834706aa004c003807f00d201947658e0f07e6211c75787c1045a4d6c16b9389123d236e46d891303c63ba2489ce8f122622ca492c03b00ca04e40454913800238cc7478723068e1c7c3908355122637c416a93890f664b54a7c87091c1e3c1c5d984d127f6246e2b986ee92273a3c01d94852a7601a470794e31d95236e0e48e5291671c3476e46578bae36ba11dc00f047608dc04893508bf734a4b7b87428b17003c2fd804c8b03040cafe456189f6137a010c829103d003e46d800f1272268c32b88db12260084007898d0e8a056445985810b162dfc37789471fba261c36c86bd1e0615849554913916613e401048db801e236a459c00f1165243e35a85392bb123ee2ab875691471ad4aec489d84e60e0c60e47db8eea572a1dac38707691f6618e93648d9b41ec8b891e88d770e2413d930e8af34a948cf824523d5110e14586ba876f1d949c043b5863a499a1d9c27f0c4105d61948b6a801f003c010417387062272084c14b027e1392017c38905060e7a00ec36b2a29003e366856b001d005e1ac88fa801f1b342b2810915b618241b6871f003a1b342af92ef069a0e8c366800f09fa228a007c0bb03c2005c007808f005e052c045402f876a0ecc0178175088504262bc858b0d8a1554084401d86d6059c36685790b1600741c4961d28ae157c084401d82e60ed400b83b7003a155406484808ea74c0c42041098212243a0b9c021091a05ca381c3bd2499161e7cf896b1f59159e2cb8037263911de3b2933482e711dc32b891b0b0e05cc01087210fb6155c2b38565001e007405987d88acf14fc4898345265d128e251856725321bfc90b45678df61c2491244a3a4464aac381929682e7249423b86570ea605cc2b384a311b505ce390817325dd161e48d89250b0e15e4317863108ca4c6c46d496b87e63efa492c96b123611dc32b85870af224940108adb090a18c23ecc5870af218bc1db83b30fb124962c385790c5e5a2c39083b7076600842ab85650fb34bbc23480050fb22824492860f13ad2606196862092d724e423b495f850a18824a9d4f50f661efa49cc7db0041246e23b8657004224e4142891a927305cc2b28c6892370da4ace49138a7e31a2482c2750ce123ee00082368adf26640e6930088ef16042c386610cae15e423b80210ad612242b284850ade1c7c9778345265e3324ac681728adf15942b585870b0215e41da83b30c5a241447d92ef0ade17e4489456f80020d1c1aa8581002e003c2c583b30116052c0a3814109f22bacac381671a821bbcb4589a31302257c36d856e91f7161c2bc862d000a05640b9958d0fb223ea489c2df2ea923c60008359068e09ec11b44a38ea6128c3be48bf84f6266232bc6cd004118861b5839e87731884632405b863a0e8a010c993117e00845e68021049e0a2c4c9402180421a5c4c988f1117e277c010876f13fa1ad43b48a031b7a0dac02d85810b16))) (q (ReplayFast.packedGroup 6 0x4d3c19093368bc339cc3808e628b9300040cf81eb011e16c42e485e12b5e398a2f0c71f07ee0ff438087071cbe396c7398e6f00be0c749fc45c98ad6398c1fb83fd0e02397c72d8e7300d200fc02f8325011516c638f872112ea4f8a2cdc68d00a5165623a8dc087431c8c38f955e861f073469f4309800234dc1088d568183000418480c11c4d0c26108820f1b210c0e0008359068e08d4a348016860309b400081ea845b018c9f4418b8cd6166c01b8211297d019e0e780668183084c6b8406780a600043928359068e0d3c38f872100ce174c0608691081a11d436787770bf209ac1ce81e50b4a08dc0c58301011e08b41ff8a30845b000471e8e1b1d4e08b47514301800234ec69b8d5b1aae08b6122866704222d220c5ce631cb634fc099c3ff011d03062e9847f0cfa19843bb827f04c1019e029840d00020d64029806703c20d1c390871f0e4a030411b81e50e461a443ba8777090a0c9c196969f26ea106c181859481831694342862f0c5a119411a40678a4a14ac018822d0602103427040538266030477480531d96019c0c5830f06123b72187c06700a63b2c0608ee902660c3c0008e3306b20d1c28e8721288e078473b95391b4208d40b5820f158d0c3e0f289648317030477480531d96019c292852b061e0e8417f8031045a394c18085cd031613821d0c30f01823ba40298ecb00ce14942958f0b0b920e840e784df1ca6062e0298ecb00c204cc0608ee900ce000471981e503c2359c4b28e77005616a4a2383cf1be23684107818b078b5cbc3d9418b800238cc391871f01ee062c5348f0687433c2c09980c11dd2014c76580670742383c1848edd039e07947298d67292a527c6f8430987f20c221d0c13301823ba40298ecb00ce073c72986db28921f049ad83a11dba0fe44a38d66874352ac033430f81823ba40298ecb00ce12d41168f0b096e12f476e94ab1c1d08b63918721038b1744377413381823ba403381c5001e019c0298ecb01823ba409987250e461c841168f010b9e078473b830f0b1e26fc25a87230e42256a187c0011c6616a42d28eaf12a63bd2116c0c11dd2014c765806703c243bc73b413381823ba40298ecb00ce04cc780822d10221f1c0e78e5300c250b40f08e76845b4f0c0e2c1cf1ca504ce0608ee900a63b2c0998066834b00dc996935b078a1afc0c841338b9e1c9439081cf1ca6173403093c310221f1c0d282410cfe1982060c0c11dba08b40298ecb01823b741fb80670e420bfc7298daf0ae604cc37982e106021fc46e9413380a63b2c0e28f0101823b741fb80011c6616646cb8e770b7e019c25a93c303be04cc0158d66838b014c76580c11dba1c8c29287210a5607147299383018208b476e41c5845a0fdc32b40c180a63b2c0008e330b32179403383590e460d1c38f872101820bfc72981c51ace0c3c1f98eaf274a077c5678f071cee3bd411b866b04220e8498382e128921f049ad818d0d6e1af45c843a1800238cc73b8ef504220d641a382371ca60d3c78082630d3209145a4430f838a359c03380c105fe394c0008e330b32014c7658daf0bae3c046cb830e838b014c06c8eca8267000471987250e3e202c407935b10aa210c54182090cc619943178ef48183014c76580c11ace03661fd808e81833c2c04780531d9617941f980c11d5d014e00787250e4603640298ee90ba604ca060d3a50b61014e0608edd01b2000471985990bc237c41d087b710b6014c78584731e0217ac22f81c51b4117ae2f286b30b6107160008e330b3210fc22e8ef5042a07122f0c0011c66166406c80c11dba361c2d787851dea10fc2f08da1042a063c3db885b038a11cc78045e1aac20362298c5b304550e860008e3300661c8c38f819101ee0a8c9fb8f0681b30364047430f83be39da06cceaf01823b7403380d91dd210046b38069029653846d081df01b639da06cc06701b2359c23a81e11bae034c73b40d983ca019a060c0c11d5e014c78580670e023ba406c83ff061307946b340d9801e014c78587011dd2174c03387250e4603642c789af03c2121473b8473091a14c478089b50cce3bd206cc5a70dfa3c1a060c0530182174c06c422d8e023c2a06cc0d91e1503060298f0b018203663808ee88183003c39287230b5257dc243840e80a7023c00780531dd2036476e85dd0e4a1c8c0608d6707fe3abc099c5a90d9e121cafb40c180ce014c0f28ee880a72204707806701b23b740298d67039a394c2e0805d011e0ff47578473159e11d47808ef51bae17f4332824b11a5014e4408e0f00ce036476e80011c6600ac029840300fa1e3c96a82ff00be394c17096c480cf019c74780c100623c2c37f88b31e0d0306747871f0e423ba43848bb32cbe3c1a033c133045a3b2c6b280671dd21f0c5d984cd1db9019e0998181045a3b2c11585e101823a3c0008e3300ce359c015834f06aa169c2d48f071d5e4a7c3dd88051b3e3b749b690ad061d08b600781330302019c74780011c661c941ac8723068e0d541168ee90baa163c2d385a90b4a58340e58f0712ca3bd473b8237055e08445a8422d9d1e000471980671ace00ac1fd8599045a383c53c879126b619dc0c8422d82660c245d9413385c23a3c0008e3300ce359c015834f0e420d54729830d0616220476594490f821f149ad8793253e381c7838edd0cee) (q (ReplayFast.packedGroup 6 0x23c208816d0b290bf638682fd00020d541a382d50e3e1b2217ed41f1df639e211ec0011c2e1c3471041d380060f04025c04b03a6078c11e42df9cfa0abc76b426b84d60b7c5a9860b16b10b7e308860d185909ae6178b5b0c1e312211ec04b00a6074c001823d04d6353c6a1869300021c8c1a3834f0e3e0d540e582df1abe5a7ca8f82d50ba2174ca0f830d07aa1b7a16fcd4f0e16350a135cd431166072c6af88db00621bfc6b1423d8096014c206804b03a6000c0e58001047a388413582df05fa38ba135c0011c22385c1ac834f06aa0ffc1fc8e1b1c3e11d423985a9060621346d5826b1c560c34718824b05ce24aa17ec0011c22015470b852f0a4a147429594671c3616a417e8e1d28e6189c71842fd8002384470b834f06aa0c0c426830d1c620b9c4b0423d8096074c0298003039600ac11e82df05fa0c0c18483011d160bfc727430180560bf4181830906aa0d3c1868001068e0b5c1808e7d1c860abc1738bfe8603174c382830086133a2472688b51e050c0e1a7835511020c2c018430180561a4c7448e3900aa0c043c8807c8603003c2d087250e461c7c996935b284a4e4c73c82090b5203042c78e83136a18344dc42fd80560bf473e8ed71d6652ec94f42fd80560bf473d8e391d8250f217ec02b05fa3b0c72082ffa53e1ed471a42fd8056015c70387910f1e4d6c9ca929f25b239343138f0285bf22cc025423d809608f420d95390a5e149428e852b05be035c69542df87f2035c6c2423d8096074c0298693081e11d411e83ff01a236e211ec0d11b81074e025805300062ef20e3c71f0e421a443bb40c18b4a1a14317404b8006014c0258347069e0e7c2d84067800207c2025c05300ce023c6a9804b1d6e354c1fc86131d9d019e0018067018207240008e231cfe39149c8800b007600fc6f38e9f1ae61ecc96a9395038e51b40e98ee7279601843828eb7179e3b3a0e9c4b51102134475b8ecf07e24f0a0e3ce45069e0d54170830d2892220475b40c18002388c0018e7f068e0d3c1aa8e0501820a8c16b82d5283e3a7c0e485a3006e0c2c722805d03221ecc96a93cb108e3b9c02f8eb68183019c0008e23000639fc06082ad1bce00ec045803b00260432060c067000607247028e7f069e0d541858e4505ca294a033c053000600047118e7f068e0d5434b806708e63b8c0e381d301820b5c16a941f0272072474f8e051c8a168c01b85c71cea55220e9c0011c4639fc1568de7027238140b68df281833b3c1a3851d03a604e46f3816701823a7c2528ade83a739fc70281c91c8a0b942e381d32a91019e34b81c71d6e00047118e7f068e14741aa8ecf00ce04e416a8de702ce0ab40608e9f07e2129460f40c18002388c1ac8347007e2b3c1e58ee108be363411e82151565019e7678eb70002388c73f83470a4a0d3c1aa852b1c0a13840a8808f09720fc40e48e9f06163914a0f82e505ae3b941578c028007014c38f872100ce000c16f85151d6e03046a985250e4214ac73382fd05fe04fc0a581451c0a13846f380e3039a391419287a90de63b9a17fc0630002388ca70808b039a363401f8e45041e3a7c0308e190f664b54a16847b1dc50bf673380d51b890b7e001806700a603046a984751b8a077c06a8e6681831c7c39080dd0a2a399a025c0d11be5000e0338001061e09b416f800300f207aa001c00300ce0c3c16f8301011e014c187847305fa012c060832d0b61030603483470a3a53840b480c114361dcc51340c186b209b41a38001046a1c7c390877515821a2c06042fd80d209b40008359068e14740e3856b02961a2c9f194e1046e03049918ac0809719a43358ed51dda0ff45678ea68007014c187826d011e0c0c16f800106b20d3c00182fd07ee0e84131804b1ac6393c7188ed91dfa052c2cd82450ad62d1a025c0530006023c18782df04da0c0c17e83f70742019c390804b0de60bfc2688c7d0822019409f803f01150bfe292852b09c2071c2b586630d1656bc17f404b80a6000c047830f05be09b418182fd07ee0e84033804b0ad60c849f142ff9a76356c1849736809709b41ac834f04c60fdc63e8e4305fe3b54122804a87431c8c29287210a561a040e38ed9260e4f4ca5942fd8e461494390852b1a963b1c17e8681260e52cc0e393d285fb0e84720826d06b214941a787210a56098c75f824500961bcc516813f02961382025c3211679000e029830f04da023c18182df0f0600041ac834f0e42000c02582fd1c3e16641d085c90d021a2c1318ebf1d7617f41228b4d12061b6c369949a8b93071c3808eb28743000470f871f0422083c75d8d850d1659f217ec6d1061e014c292852b07ee0bf417f81c70ad6052c1d042ff8002388410882fe86070d1c00b83030d16071c208459b8a4a14ac10882ff038e15ac1d0c68b0a0a0304274806529c10bfebac841085fb0fcc1fb8053061e0b7c02585e90df60bf40e386812e6e3be41d08ea685fb14bc292851d0a56104476b85b3079e036c695404b9c820fcc71e83a100950b7e187826d00a60bfc0e682fd05be358c001808e85bf014c187826d05fa073417f82df011d0bf617f83590a4a0d3c2958d65269e4cdc17e832109c615ac9f142df87f60b7c76383a10c81000e16f83a100050c3e03380530b36172471b830f05fe0d641a785e10ad64f8c04783fb1cbe) (ReplayFast.packedGroup 6 0x3241c585830b1a1bc44558181018622cc13788a49167416c83c82ef2085216e42d804d0712005400d80c901820e1c2bd858d1166242c13780c30d9641da459c58d009a0e2c1c385830de2216c1c480150036032406080c3116622d4139826f2e36247245ac6db20f122ce2bd858d12421b1c36d826f23d5216e0268389127e160c2bd818102fe0cb4b0d86b08d9b0e2445342478c721b34123824520d11c960fa939a8183030448386bd1229030634c804d0d5e21441c48387071627fc4b389350182253a2e0ca0f12ae25bc49f85678aa20d84148817281830d842a881f506fd01362bd858d009a1c8438f834725761b1c392885b074a1dd4331869900060fbc38f8589030205fc7178e4d1cde083c1088d991de25774060843f08ce3b9475485c10acd216e0268347074a1c9495d857b009a1c7c2c487730c5e216c24288a890b715ec2c6871f0d8e1a647784725a57615ec2c6804d0e3e1b1c2c489210e4a3c1c48b87730c5e2474778860b090a244228fc3272d9d04764548921123a182c488404d809a0db408e8327073d04760268183030a0db41ae851f017618243a1857b0b1a1b2a026c57b0b1a0474459804d06ce0dac363800d02fe006c34c885a809b060c0c2804c9167060c0c288b3009b01341ae48b386d6232a454c8a9140a183c4e948a98c2218344e7485b8166216a44fc42f0bf1216e42d8215042644d242dcfe904223fea42cd1ed0422458a42ad13d2356083c8044853830205fc6d1411d81764be41b5800d003602cc4298865023a5b3c196889e823b160c2bd842f03ca04741d348538b1215ec31784872bb90136006801500360564059804c909f060c0c283692cf659141ae484386d200340c1817f00360a24a86967a900b0dd405b47f18b1215ec95a83750c5a59ea3eed36128ed1f0e47b860d11951eee42c87dc8f6f11cc27247b59196028c4704793a1da43ac8a3478384fa269a3a0c1590e3e0de497c46c3801a006c0599533016d1a66361869912ad1b0e35b86c28e4b241c35b89208df322a435b88c48dbf043c0a646c38d7a278a34ec33f06151a6635a89488c0f0dac97c45238c2a1a643ae85170a464cbc1a186068d330cfc1a5932f0a36181a349c30f26e1172637385c88d1b194c3af468381462b1a33fc67f24121bf490c467f8dfe1c1493f46778c561dd2335cdff1f2119a60008359002e08d433c83088023004400380b48ccb046c18c86dd06fa4b7232bc7190a721e82324c4490a2612aa320c4f3077a14dc25945df8bbe31622f0c6bd2bb1177e53185df190e1fac63f45df94c631d42ef836b12da0e1463f85410ee2059c5bf8c8501ea301c29c86bf2b6257644418c7b257e352436884852b86178231bc38904fe4aea2efca63065a0dac1d1838b190e0e9c142863706d631fc24285df1502321231bcc7f16fe298a313c59b0eb5186637386e103150aae15597108c2f0f7c9a5461383f6029406296468bd7155c3b5838b0eb5178618185df96ce31bc2a08b1110822eec44192bf2c9a18e462c836b07123b1475e827f19c117262ad87568b87155c29f875b0b361d722dbc5412c9508c601580552666069a112c22504620d72174c2e905ca45ba2d8d0ff05ce43c2043c0870102008a2d0c0910082003a2cdc5d7265e17fc08841a38b86068a2ccc0451a520f442d98742801f003c9644595801e4b022c7c00f26c507fe00781fe8a63003c7754515801e5ba220dc00f2cc91046007966a881b003caa543e9801e18da1eac00f0c910f0600793128743003c9904355801e3b22187c00f1cd90c2600788ce8607003c6984301801e185a17fc00f0c310bf60078cde85bf003c36142d5801e57c2164c00f279908ae00793ba83a7003c3a04111801e04420c5c00f0b1d008e007802280a70eb4b98404b8eea093a001c0530096184c029804b0ad6000c1a3834f0591019e29c95828097012c001872503a6060403383e90782213c17e406785aa074c0c0804b0006014c00080671c423a6417e822b03161e4442983e91102380453c8d4f0392398ca5284731da9062e0008e21006e166438f932d26b636c470c819105be16b476982110c1e18440c58e6280cf074c025800300ce0bf639185250e4214ac9c183e883171a5c67140678096000c00080670e1a385a033c1d305aa012c001805300ce0604115870d1cf21a5c01b818b0b221c7c67185b71d0a16f4383949d263a3a2442985ad26b63a0c3088e188317198c2db8e850cca1c1c74185ad1d11019e0e982d50096000c02987250e420bf472b806705fe062c33186690bb63a120c5ce571cf20c043408e850b7a1a2c0c58e8286031c9439085db17aa3a1412385bd248e36cca938d7c85ff0d641a7934e80cf179403342fd8e1a012a16ac0030096074c16a86af07810b560c082d51cfa364c74483fd045616cc73c42d58e1a0bf416a81810002388476b859905fe104474c822b08e600dc23a85ad1daa370476985bd0cca17f4181885f26b65d341804303aa160c060e48e6285ff003c0c087250e4616cc2c785df07d10bf60c0840307f6100476b8eb30a623a6216ac1811a9e357c1fb83fd1a9614c46a341d380961794001800103a607b211ed3031a91074e025800300020d1c38f835503a608f449282d50d9108f611e82fd1cfa390c70094f90f824d6c9c48de5283e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1448e40a182b20dac4674015802a02d44cd80b5002a27e400a80b50b1215ec13f82850c5e248442d80a1070e0e2c46288f716fe1702050c0b5002a09fc14289210af61624317800d00360284507876b119e0dac24280b30f6a22a481a40a1927e16242c1857b0b1a1d1431f86611cd2030c6e6860711ed005600a80a1016a16242c1857b0b1a14c449787c3256a18b44be860b131e22bc73480c316fe1b1c34c90bc8a6309e400ac0a1016a1f0c00a890d0c1a15ec2c4862f0b1a14c46c089428a631b0c4574015814202d43be87c301420a3405a857b0b1218bc3bb890d0c1a02d42bd800d030600542c6801b0e420e4429886c712861adc452903111a3121405b48a5814612144be47c391ae028605a80a106d20dac1cd827f0af61624317800d003602cc2c1858d1cd21f0c86080cd2069028613f80a090b705643e18004814322942c485830af6163473488d10186028442d876b1baa233a42dc5890b061984061890125f2056442d8dca8143030c2c6857b0b12160c73480a1119e4be433089ff0c7e3732468c93511a2056497c89018912000a452c397049e16342bd85890b060e24734838b114a0e5c05a82850c5e003400d89271202183486080cd090a02dc81a492781864314860863f0c1a249a361c37102061b0c04f48b386e222ca494c1972b0d247e0d68b82922f150c3a1403d83de00f40f449158d161ccc29349138b0a18c2488c0e301f1242e23a8264920f1844b42490384fa4bda47ec3792cfd23b62d385a50e75238619186f291b700b41ff942091a7057ca27441b871a106a3f8c0b50fe108960008224915700d463348a787f237fa2bcc2710af1148e3b085228d1b0e4434647d9870e1f62430c5512c090d561a58354868f177c5794017868e005a427c0011c29083610a820c878302ac1e042538e3e094a19bc3371dbd210e1b68a808c0b056c302441bacea106a2cac3710b2907fe1ea81fe85330d4c14c466986c25c5228ac38f0a29189e2d2970e8b870cccb54457986ca4d7a124c37b04910d66195939686ab0d641aa447f870e29ea233c55b076f0db41c587650c4e0eda165c761271d091e3b185c2803f02d412388ab0302060c13682cb003e0cfc1b495cd125d007e006801f04da15e423f88a708ce563223fc47f11a6572a2bcc92f115e09b4b3d86250cd209b44c785790a822dfc1c681670d3203d44cd897d1286257429d82b88cd3060c0bf8235001a006c6ed967a88cf0e24334884e8597091c455826d0fe2235c46887f108cd091e4558247059619ee246898e859709044308994848f09b41b4967b108609040c0826d05965bcc1238685072a5b3a123c67b048d0b2e13682ca908709b405a87f11085091e1368247218a090c8ce48d38ee624d2467c183030a1c841c5835c9087210c13988f291971c7cb7d447f909e23c40c086bb108619e451f446784820604006818302fe1aec4278369133223c40018235279e0fbc21f846708fe06040bf88cb1c4a38446c18e3c9197387c6c18e94918f0e441ae48b386564ba2455c26d009a2432452c5890b060e2c9e84741852258ca05ac741016a263a3c1c3770f051d0605a801b0e8223b43b7967706da151c4d98ec48e8302d4452874107125bcc2c48583071619842bd858d126a093c87289ff01860e5c139863f20e9213e1c4827b109d229605a88ec90c309cc49740b5816a1d04455876d0ee21d8c4ca899f11662dfc452894313061af42a88861071a257418c8e47116b17a43eb48618b12160c49796f30cc2218406190c2916722ac3b888ae915722cc455432f859a0cba459c0b506f214fc00d8dfb090a3552455c0b5191614fc006801f115656241d3887b2b6d22ae05a88ab191522962bd858d114922ae2bd858d115e22965bf86ca913f0dcc3654861932a24bc31f899e816b235c2468485016a21842c4857b15b60a143184861830605fc1b68235009902d6006801b090a02d242dc8d111e618fc47e4853827e052c271484b8e665a8a366c4c3093d1ac63b385830b1a4ce45ec93b88cfb155c42545b18ec6322a2bcc1810306573228fc54712c50ba64ca82751219030643090cc809b0304193804c825b04b417485b121ed0ba617782e922c904b68d882e921fd01360bf804d067e03040c282d70af6163436295bd0182147c2c1857b2c36227a060c04d070e0e24096892b071625c448586cd0e4e03042c1857b030216340bf86c70af20e5433e86b1114919f62bc877312cd15e61b2818102fe47b48d08859048a26b4395412d8d9a1c9c060804d07120e1c1c585830af6163437886c7025a15e449483190db648841ca92aa8af304b42bd858d0d9a1c9c42986c7018201342c6838b070e160c37881810db64aac2bc83950cfa5b3a096c12d009a0e241c5892704de2502429c12d0d9a1c9c060804d07120e1c1c585890b0615ec2c686610de21b1c4298927128209c450548538b1215ec393862f10a6240449d860d1b11214e0c086db0af104b63668727018201341c3838b0b0615ec2c686f10d8e47ac0c0916d002a007c17782e721fa46bc196812c8d9b01341c483870716060400a817f00361b344ac892712e2250442d8853065a0324061826f209a416c83582e520860ab409c903c90b701341c588c68d9b013442d86cd10b6229600f804d070e005409683890036) (ReplayFast.packedGroup 6 0x1ed424484ed1376237c58389a48ff31c6c446840711d615443fc853710b51fe6203806f2af202741d583b1075e1fe4410844910b712144e347b5880e1ed447587b5116e01bc3b8888d0912237c47c84ed0a72216a45bc06f0ed623fa3dac06f111a1504a7280f5116e1ed42a788048f6b22dc446840709121ed44d548b780de1dac3b88407091227b445b8a108f6b13cc3da48b189de216a3d0c06f111a0eac1d894e501ea12ac2cdc8e7104901be03789a1070a22c2037c88d080e262c244897909da0eac1d883ad075e24844ce87630b36153c24692df090a265c498897f0bd224440618537102a1e847498e9d00de36da490c88d080e262c244897909da153c28548e787620ebc38d854d0fed2236446898491b31d8c96f48b9890a2762446c8e7111a101c24489e70ed61fac28185b6911b101c4ed8489111a26a245bc9bb111b0e1444648b1880e262c244888d12f122a62aa8922914b17a4387485b8e360ec41d683af0a9a1b64a5440218a6e112401084aa880f101c27c8485116e101c27c88b910b6101c27583ab0762229429b88a9105612ac07a95890dee23e2454c85b080e13e41d583af1042112404e95791141229629b885b080e13ac1d583b1075e2b6c42886090d5e22a237bc3ab07621bda42dc40709f222c239dcdbf0d661cea3e1c3ab07620ebc29d8920880f154c24287c30a8215b442d94e512461dac07a840713aa27642a888051389101eabc809d0ee60eac1d883af114a1c6429d84491036101c4628926880f14ec244808f0c16101a452c489011e2294503485b890a25fc3e188b116fe2514246899711b2267429d885a91b3265c3e188b116fe251424489790a8212141d583ad26360de44c285990d7a13cc91392390bd20f94a8f923290b70d8c42d47c391b2154c24287c30912237c471848d11ea101c304860b15b623e2203c5e907560eb41d78447103e207440b8869080e0374af649278ee61dac50649238a7e1dc42b649218c1654c23e1c5350ada1f0c3b888d88f871f0c47c491daab614ca488c5e907560eb4202490da9da17e2484c763160d240e001853291ef1e14a9e96fe911b13c444648cf8a7e233a479c3ab076256c435f93a891af13cc04748cf8eda15b2462c5510fed23061e583c9000e5aaa459d53f095522964f285e907560eb429b84f3114a101440b881e915f0eac1d883af0a6e13b4454c447004212a2452c3ab075e111c224860f013a4acc49142478722091a44fc54106ea4acc28a8166911b0ec41d686d9199a1534446485b87560ebc305939d1cc1216614a831f1265213628c934a90731dccb9d48058e320eac1d883af0a721ad4ab647f18fee59623e1c53b11c51ed64c589db0ed6142c2a889f08e5b1dac2b646f98df219ea285c5390a151be699388972c751bde35a85390951142e1d583b1075e1c6435a9591107112ce1b393be895f12bc28584b28d871574a1446b1850e065c2f981f08d3307ec1a0829b046e240c021802287eb1a6492183f524c51a6620083fb24611a4e311876118c91a261c68c248cf7142c28486d9097d18d61bc85472e4d18be33993052c9901be03793b28c3314fc3a1460780c20fc496c94390d1110a601f842929a9170613c89088b431a1c986459b8a7e36fc997873b067e0dcc2d986f72acd16561c6827f064230922c6c3792c4516261ba81688b070d2497e457b8bfe5a3a1dbc03900c64f3c0bf94e08487090c02c81a0801b00341db4467801a119a28ac00d0b4110460068692810f0034043440d801a18621f4c00d0b35091e00682468477003411d400f801a003a1eac00d10990f06006859483ff00340ff4253801a094a1d0c00d0a290c3e0068410860700342064301801a0fa217fc00d07a90bf600683c085d300341d042df801a0c3a16ac00d0601074e00682fe8317003417e4183801a0b7a0c0c00d05a905fe0068302823b00340e94111801a044205ac00d0315008e006802280bb0174a25404da8ba1cfa00fc033122100561c192ce801b060c0c08183009a007c0068767002a263a006c015001a15ec2c687f1016a1df445986c70d320ba42bd85890c5e003408e91e2809b060c2c1804c803f15ec05a858d11661b1c006858902fe1a648b191ed003e082442c820f254240e423286348b07005433d45318aa237420c0c015115d01360c18015016a1ddc026411d890a0472026c57b0b1200340c187f1016a18bc00a804d23ce0474242898e809b00340c187f105d200562bd800d009a02d42c687f103020c9c363832d0412007c00a869923d900562bd858d0d8e00340268395002a1be47374181801a01341b4967b030205fcaa14185913e1cea0c1c8d7001a01341b4817f030608dc0c284652d350616006818302fe520402640a183ea57e200ac15906ea4be2006c00d05160052006c98f016a266c457800d16fe235a006c01512860d8c35b800d09f2260c4c4853900361ac44cf401bab3258ea006c9430d6e006c1b1801511ae1214006897d01ea14ec4c1872d111220a497589890aa61a5c2b6401b8a82235a006c541001a006c0b388052835005600a8995002a23cc00a80b5140a27cc29888c12b1203d40508a0b0a8206040c28b7f13c2255429c86b72b36220c44492bf10524bac4f5855309f215b4adf8d49073a0e5c631896c8a6302d400a8a0506ca)) (q (ReplayFast.packedGroup 6 0xa0444692e0924f0cfc9a0430586ea0c12438ccaf16522fb438c85231a0a14e41c080c310e22e541b281f50d6a19346798545264a43cca9a94e5013a029c61e80fb2c92008c3068d152b4a34642a8959b06fe220c63c87d10fe60e1c1918123066d21c65f680c30a46341435a891900960a2400e8c790de65a6483c91eb10e21b24194809f2dea04b2490c0ad264924661c58911865a257a47ac0b911ea3ffa34fc7690d3d23fe353853291f32bbc59748f5962e028c55f48f382060542477c10101565d12291c523154123ae39193688ae3064c95b4021804215c241dc021107522f6010945a90930084424478780421e1a291ca9d14de22f42918a23115e4ad45518a35070a15444758883257e56fc6a4874b14be1b4431c859491d70d94acd8a928a4722f45378a9d11d6148c51148eb94462a7c54e8a6f117a2a244578aa311d628d41b282751cca17a42448a7c91d72a2429d827b260223ac95f95bf0b6e297a475c88310460c9c52a48bd953a29bc5248a23115e030c5518551117a123454f48bd84e618fc1988015151207d445e444d8c161132473c1f504de0872471c275157d237e31f83318c1609cc9b38671066a0cc4965472f86ca1cba46ac2850b6d23365b883652b363292462d53d0f0a506a45ed2b5146922e614295549167208c57048b1a29e0d72457d5890a82056439085570a1a17ac23696390a651afe9888d4885731afc29c82b891432d8428a931a88ef0e2c23b469985aa1a62402c547136d16de1c3897a8b5f4b0c334459b8ed64b7a291c773147d113e04e821a87630e3c37583b0875f0eac05a43ad8b660f221d5c49b223d01be3238522804301bc1d68a010042277427789e911de0eac2cd89fa875701bc4c8806f13ba008427989b1117a23bc27583ab12a2040c19492ae875716dc04e806f13ba14e447783ad14020eac1d788230b5e222c07a882129ca15144e595a5089d16de03789dd0a7222f4477809f2e8a254407a85ae888f1df412743b18aba111a1d6c06f117a0eb44fd880513210eb60378021075a26c427989dc875b228403788ef19161abc63283790a8e22f43a2802107560eb44c892e313ba4c6c5b0957509de34a407a80fb12d25acc4f483b10db616dc91783e30159228603788af13f623bc01089dd09de22f44f48b6114ba228407a80fb12a21ed435e85b707612286037802113ba13cc4d884ef13d222f41c28551115e27ec47784eb26362d8452e80f501f6254435e83b10b6e4ad4056808112320f8c0aa836109ca0c5c3688749112a1f8445082b70dca0a444b448a180de27744a886bd004213cc4d888ef06f2151c27583ab075a17ec219922d0dee1b2a1d8c3ab07622284ab548af8e8a01bc3938779117a201603788ef004213ac1d883af13ba13bc4f48551100a195c07a889529ca56fc6a485190a2e57bc4b4444f889e182c4fa48a187620ebc38d88c4911b0214768807f0045216e25d922e8ff30f9c05647c388be0f42203c101004505c61bc840719a605c428f47b5824a1ed2040c0810f6b02b498d47a18e3e05642a384370a66127424d837907be0f941f381d319a602b428f931f020616b436540ad814e02b401143e98e9e0fa23adc40d08661bde2d385a511f919ee1f3934a8ca301149eb45af87560ec435f95b1274e12c2285c1f50029101e024941f2bea23f2010c06f1322101c010806f117a15444ee836b0e360eac28589fb16c2297407a89510b5e59dc4fa86bd095e209495f965115d624da2d7c06f07560ec41d789dd0b6e22ca285c55100de142c4ee41719a5223f2010c407004201bc0b889fb13d22804037859b8a8e119c4c844478eb61d7c328877c82e301bc500817100de111cad289f4888f01bc223853913b9111e03789dd00de1bdc35a882911125bac39489190c164ad44e5400d8aba0032010c021080f01bc4774021880e111c2cd806f139626442a3806f29ca4c8c4ee80f5013a00822cdc1710b361e8433d806f07560ebcba2809d1396112403785af13b9166e3d0810300de166a3d0c06f13f519ee037853b139516de03789dd0a6e272a2d7c81f10521bda223c407088e01bc4fd806f2a6a166e4a889dd0a7223ca223c40702e259dc2a292e316c203d403783ab075a093c4ee89510eca280435e867b1161101e03788bc87a30de42a385990a3e01243d283d10b5e23f20b8c99100df01bc2038489088e05c44f888eb0f6a166a0b8c7a1088e01bc446817111fe1504abc94e5013a03d445c802187560ec41d7802082e301bc203848902e216dc3dac7eb0a0516de037811d111a122446f88f9090a569447188f50c1622bc35f88d5161a22820b8c06f023a14342ab87a10f6a0eb42db856d11f214f438c95a508f61f2c47188f5213a05c43e147a1888e1ed4446848909d6166c27689c10b6e237a2cdc4470f6a101c4f885b711d5111e242885b0ff22234244859b1222111c4d288e309da15043d0444790b61fe42a6871b0f6a01bc1d583af11ce1f0c40d844708921824308809d2af223d4466836905125484b9d491180de0eac1d789d511f255e404e844911ce206a2cdc7f9111a12242cd88b789da023a2cdc06f10a21abc44683ab0762166c254485b8ff201bc44683ab075a14d429b853910b6121447189d529ca214407a86af0cf712bc412882d0cf5216e44685390a6e) (q (ReplayFast.packedGroup 6 0x257c8ec49698a5a25a24bec06d00c607ba4bdc5732a1125e6296896a92eb244c0aa497182b64d524b7d33727be13924b6ceb52bb604324b5c52b2dce0d724b4c49b2dce330c05a45c989f6185a181c303191631942e4861b0305259e46382e892cb026429949638ba613924b0c6eb0621257e86784a7236d25261bb851909361cfc4a4932e92b716ac2fc48c782b64fd221cc4390152008a32dc72103f6231a0b5c3750046148c080816a87d30494090895a8757186c94888fc8607151c1ba83030cb623f419883e9075504ae0f694cb086504a6095812900452576a028c190d6a30424adc52326351bb628c951c887310e401146e58dda1b946da495983f609e411a44ad8d6a12b24aac00128e9178e16488ca8b0f0e0ca8043f587ea161a21cc2c908710fae0fd827912a906d61f581b50bc5255e19888fc8d5b126c35642398012043428f40ab8156065411c495586ea4c524a9c521269525460528912929f126ca054913824a244a291c0a50a45252631486ca8a031404274458986ea146424e858902ce02ac086494799423264ad88c0e928b322c47e86230ef524de0fd827d046924c627d938c925f0a24aa348f1abd2008a45fc1ad05d222fa17ac2f503720b54478492d87ce139248ec92903fd244e090802291c7048407d815090ff029443f802290c713ec011808718451c0e1e587028b030dd42c0474b8416091c3b88b290a97082c12388632e36082c2a58c8b048e151c665886325c6093c3a588b3890a290a3a5c2470416218c2a5824f16c2159e6fd83a70aaa0524491454b8416091c1b6886315d6218c123856706460e1c10585472646339c97188b30e961dbc3b2877116c203ec0ac836d0e3e238c0118093012a23ac1ae849f051e14cc2a58d15187a2fb45ca8d1906c205ca471c07f024606c4185831103da071614e81c48acf22cc10582470ede1d943b8854710c64b8c1b68aeb0acd2336762809306ba1ee485f88fd0aee244a2b3cd15187a2fb45ca8d190ace31e2459c24710c65bb4105824710c6151c3b787650ee24b8c1b68aeb0de60cb41428d15187a2fb463c831904e65afa431c863091a2a72431c20b048e151c4318ccb19164c8c5b0815906da584c3dc88b32c2e182454f8aa31492154444e48b386da1c7c23b838b2e05218e10582470ee22a723acc2df0eb1001e009800702191fae00c80e923c91d2e57b886311f9091e57e8caf091a091c459820b195e32c45378b7f0e9632d4242820b195e091c5378551070a2d8407d8b7126360de40ac853f0e3e1634762968d1936025430795ab0c721554244891d09011d2e3b189090b62290c632424784164ad4657933b16c203d46588c9b14de2dfc6098ca5048e1af44988cb50aa20e141de84f3095e209495f874b0e92594431c893f2dbe2f12123ca6f16fe304c99d8cb116c20de43b185b103021dfc1238dfb18ca337462a84fd02921fac2d685f906325bbc047471789e61af438b44b1896223f23c3c01307d915c63c387c48a4702ac011421d8146183c10e43318c52186c05a420b8a460cc4136820b0ae2238c5cc82751199238e2b8820b0662148c1b48aeb04da2fc413988cd9a360cb4a1a8d168ae332cc105c33104da148c2b8892d0416573c29183310ae224b4105826d119a0e24196862111c52336497837f865a589a105cafd116624dc06a820b064a19f465a88cd11061eac95f88612d5e3522105cb7f126e22cc33e8b71196a304c62a83650d6e0c642a895bf06fe22543f0820a927f32d436d8c5492770e34b1048b391662dc249bd54516e124b6291893706d22bac2b883310a4624dcae8892d165609cc568492dab960cb45bf817f125a1b2403f80d501ba3ccc44f95c8926f24dc2b883310a46035406e8afd16fe0c140bf892d0d92004c03f82e91e6524de19887eb091a15c6198826d0a4632bc2b8893707120cb43108b28926f2e541378bec925f24bc5f78275168924be139826f172d238e4718b2a8ae32ca42918caf066256e45f6826d003a31e468292b5126e09cc68a82fb065a346431086b52b7e0d2c44a92c30e5256c4304857118791b0e0fd87210722194c1ae930f0d8623d618386a92cf122ce13a8cb08fd72f141398cb0866322cc2468331165a0cc468d88b3125e2e6429188f50fd60dac68f8b1315d62fc249ac1f50c7e030c00a492f9166123429188f506d22bac1988d1b0a4622cc47a892f1a3e2fc431f848912823362497c76b2b9523d61988cb291670cc468b48718aee534a41cc53d0ac6123c481459b80ca04da198c871090a21c449a8331071220e458b859b16560a0c3b9973b11e9166e29d860b0b362cbc1c285512b5618e431b88b311064afc3a486d10b2a23e241cc935125e0cc6438848510e224d4198893b15a22cbc58b80c3107124ee4388523126a2dfc364958902022dfc4968937091a12241e5893b127e33d46838cd709e60ef44a1cd33247124fe2a8893f17ba331431f89418bd218ba49fc60b113a578c2f48bd0927733dc6208d1d19b60d8c49cc5e91cc920e646f848d16550cc61c5850d115e18e45688b1701860cc45888b2b10722afa49bc5390a7633a249ac935091a21c2258c6af096124d657e852310e212145bf8cb11826326c1b18e650bd224c62448c8e90e32ca46578871125f2c2c291492d8d6e1ad4619492b8be6) (ReplayFast.packedGroup 6 0x22b42a0837502ce03d4959809d02b214dc27983bd08960bdc30486190d5e12bc41292bf2ca2352452086d1135e4b940fb430394d6286c959809d14e60c0c280ca750c1612240478a6d089b14ec35a937b0ffa1ca2181c5570e4215041ba8167256605643bf87630912319428186290c360c0c4a484c9081a55cc274444b999a22444eb4315ac761b6427888970f16229217bc5e9077a13cc225881b103e4afc40b88291a9259342028409095e1b5c369863b00ae1ae4714883a85e301bc1788a7314d628bc13a8365116a399217ac6b525d50bc6535806f14ea29cc50d931b013a28bc13a860f0912023caf68869103a4dec5364283877a13cc8e1856b236d069629b85e0811b175414f406f94e20694545808d144a01bc5538283146e0bec554853b05e22984adf88952586208c52b8a950d6a1ca430495d485e30dac1418a3705f62aa4144853b070e54941cf8a5706c61adc411801b11062a743d592bf0b123524b2686d10c720bc452581fb0d761a6417a42f181862184089850085070bc41418b11149501be5388a2506d602340d2871f2d2e1dbc402858d2636151c5b08a4b13de31946458a37013a0e040fa80c30126025430e861504de01bc530899d0f720d741c58aa90db626e45c094e680df1dbc6328609100a28dc38f836b070e01bc259835d1552295c147871b0cd90bc617b82f114ad0bde1b39525291e276453042f186ca1c6435b8d8f1106223c95f87e505e229841be95bf0522199455487fb153a07d434f8a4a85e71b442ca42f18b6e28920fbcb6119ce0e34b8293eb062906965458a71034a093c0468aa503ee292c5128249154e182c29d8249154e4c0418b83690096196c9bb865f051e1b4417b86bb14c22a540cf837d0d6a0bc497d8728849307ec1c488cb2636339c5b080e9117e148a0fbc36904e607dc5538719057a2aa41c5855d050a58bc95d839f14c2295c18b837b06c65b4c1489367110618e43f2875f0da209243f942bd8a76182c46f80cd0a1d07de13982850eca2aa41c1863f06d258bc530940f0db6225444b88990fc21fa43c5878d0ce219cc30485e914fe07dc1a4834b072a08dc5129505030e030c2a88b6111fa295c00a80f50d5e0c6419a82bc83ef0da4b178a61073e4aec18b8a5705220bcc512811311fa2e0435785892b82185a0d2ca8b154a29c451b89df049e06940258aa5151628dc3078a7113be093c0d28aa90aa209d41c295ab0c7228941c4827f0c69069613a80a3048222ec3a28765154e0d949738e61129a4d9c732833b03ee222444585e90b7a179c9bb87cf104219143689629089a217c28981a50e3a22f24efcaa5151628dc3078a711496093c0518b11154e1d9444e8aa893bb14443af49db8686080476249d9a69a2aa24ebc4ef2d6d22be457957902b2155429984612d3a4bb4b21849e915f0e241d283a31d7a287244ec89d0a12143a3acc46b09b119ae1bb86290b4e1d0a325c3770c5224a2302d6b51bda19aa208c0a31429062e3b585eb0aae143439081590a8222bc230846d0679060e0ac83750cb501be632861d0d26151c037837902b21c841c781830eb2062a11cc093016d060e3b0806f030615cc3258410831710443258605031623aca838239040d106e32a841a8d8709f4361475980de1d843ac861d265d2756b858d0e93a708044e345c38b865c5a4e7d3eb2d8e04324c7cce7131d27363078cbc8a03156428049cb835607b24e4d69d0219271e1c693be837706ec13249c592e204324e0c54718ca317c0c141b7800206da34fc55b0d3d09ee18e827a937f57b404749bd8d92478a4ddcb610e3e0dac0ac8387096625c4b8249b98e3e15644d5938b0a66060c17f83e50a41110e3b7836d088526de3078b36936b1844693447d87061c6c23e44678a8e119a4d9c60b0c1e28ea4d0c60b0c1e2da24bbca85077a2a6a4aad6612d2123ce0518ab0898f131c4d040f382b603ca10ec2750439113629d844c876f0edca0a48ab806a52222fbc28b0bed0b3e16789548fbb0ca4479436f86de25da2c0c32b0b01028613880a08f6b04843da44b3870e12ca2d0c5a50b4117060fd85c084f709ec404459f8b3e22aa2b7c5590fb90bf613d856e841b1c6410642bf84660bf207cc017057d00ce01980f8834b167c0d2425386f2094a4d8c6b515f5060e1b981830e7d140628084e2935f1b6c52d49ad9742182c5d1451f8a3e2f2413a8b3c8a3f09cc1378b748087067402380430a3d26ae2ac95a6933b4c6c5b0968d268906de0fd81b692d725ac4cd4357817626741ab45f7811217dc2c549a98ba6137a4d3d4c90d0a583a4d2cd7724ed016e1c3805a93470a141b4962e926f4d746ac8236853f1bdc2fc41c19a5e07ec0e081ad126e561c291829f05a9262e4c584e49343131418896e6933f244c2e440bd817a4fa411a43dd8b9a0f7234cc38711d519de8388f7901963fda2c5c32d03dd06de0db86990b160d72312c6250ced267630490328d330a740dc869893371c847044999824e1eda4cbc5a52d410f861f085d109c926562ad942a932715dc98449918082043a4c7d3eb16c126360ca946a9317126c37841fd8ab250ac3759518813707f404d47b78ab250ac37587b693134d244ad49878eca19824adc1ef12b6079a4c2c1ef03ce16aca6f498389ca126c9ec497f86ba25ac28884e292bf)))) (q (q (ReplayFast.packedGroup 6 0x1af4b8f48b58c222732457c3b10ef122b609392da8c9320744138648914f183468148a3864a272a448c43713550b2e1bc82ca90f3231c056485f870a0e045e541fd824e07f241dc10f02b652d2327c50f0d521bbc32782628c8b09d43224817902e56c444192bf1a7a528c5da481797c6205c638483187061782412c6eb103f0c945c2481b8db21b7457a48178d7a0c641634725ab620dec14887248ffb4ca426047f18f561f4455c87f28fdf21e4b7547e1a58a06fc18647d78d6a006a3a9c1a10fba1c760a6842d09fd1b5e145801c8c0b02e432c410786e20cac08380012a1d041e1958371052a3b44302861f020e008a369c9ad17151afe04481548c0b05744e941a1813e54d4b4e968d026d015602a8e75034106ee2ac843712cd06b6b5a86051bda229c6f440838c9e06ea03bc1ad010601da35dd23b097a4422270c98b09c1016e1b3805a8d731c842ae94988d3b16148a7467184de500a28ac51502a919be97696908cdb5324a8f46458c7e142a31dc6ab054118d62b993488c3b1ad456f461b83c60e9a30bc6d9127d185614587748bcf03d448745bda56a2d5201cc03927f91656475849e878319943f796f085570d8c38c96c8823f047cb6342a786c61c6496182aa854b07d43068719054e0a9410683c0854f1c64b1682a72ce608622c4c34129d10f3602483cc8a274034911450f86960d44192830a89ef126441884c089a30d0434e42b78db61afc15b441189e63242082c4fb020910161ca81e6878309c4b1e43098ab2231a021c3790a8e586402142f7877a47ca17ac4c126fe486a163c6d92b2e528a117ccdd2919089e0a684d102ad07de30e86ca820b0cac95740fd8982329a07cc11302a902f607e8105004501be2a392e318ca290c645401780de07dc24680bd143e005c05e8a27044e288411782c71452182c15e80f92b1a285a163ca21144e154c1b68adb124612246df808f0bd20ef49218e490b9e585c925863f142d08be29b8227017a289c3b88a290d6a182c3948883257e0af450b964d1a9256fc31c86d10b2a2862113c0bd144e28ac08e876b1452182c86980f8802b09cc00a40bd817a1224047848903162a441b595892af22a3402080030bd208cc5228389044e18dc0864227ad3a07ec4b840bd817a5624abc8541002e12d4244808f058e089c0478003045d089e17a958d044e2aac52785e90465089e2a9854108c2062cac4957902b21c7c56d88511bf6132411383a71376564ca1b93452d66252427442f58a82122446295892af201041b58ebd2d3a043417a8aab153218cc4d983bd24910bd62a984610a82056438f8adb138213242bd42c7811e5624abc8041013a0dac2a081590ee2000c17a822f81ea010404e836b02b20bdc0528309152e0b1c11743098a760ef422684f30d6a182c257882510524afc4448d492b7e208c3688a6314b21f641da807107810bde17b8a97146617a413a83651cc90bde1de844d120e182c51c42f581ea2aac54c88c305ee17a44d98233149e0b1e1c4930103f65902119c63f04e618ba05ec18b15362ab4abc809d002e154c1638489011e23144bb830908c2563452880c304e60bd4ac6836b2b1255e456d88511bf608cc1d3906d286e02f2184d579013a062c3b882f5955e182c22642c783162ab454d9579013a0dac2a080170aa63af47628a3d012a183c13a82c708c213ac27b808f12ee17a49bd881f103a205c43484052c2219ba163c18b155a28f43079579013a1dc4557844d0fad04be2a686d92bca4ca4acd4017891a144c00b8a8f04162a1c0978a1f2b1203d413dc385121d04be00b8a910316287a074c6b706c6006a00bc017144e144c00b820b025e03a207cc6330172104481a40e98a26005c07c80e90a6a082c5158a21145214341c585eb0d6a182c31c86d10e5222243c59601062e0e9c1d1826d06be4d9a07cc20b144e04bc07c422f857a291a097ca210a6e28a430586b50e52220c95f963a81f31dac51540178a82005c074c5550a1e15b200bd58901ea062c289820b0b12005c54b8aab070a14dc45140178a261504abc958903161554097804106d605640748285002e08bc1c4930103f603e44e2422f850a082c0c5958901ea162436c822f2a4a1bcc098823f0c162994527811b04e643fa117c2852b1255e44b68007041608bc24494e0845f12242b5808f09e228c2074c5130a8255e4ac4818b0aaa04bc113822f041603d42c4804106d6056436c80e907124c0417a810d0a460c2413d82c72ab2530c6b180dd1ce50bd6480897081d3144c105818b2b1203d42c486d90a8255e42aa812f044e08bc69480e92a4a1bcc244856b011e13c4ac791db04e6291a074c5552af25624020836b0a82056408680eb01d22404299835d08760e1c1ca86270c5904be10580f50b1201041b581590c663b14b4e8093012a043414c812f13660bd4555412f825e54943798da6825f0e5c1ce8e9106ba0b3c16b86c51d0653242d386ef025d16265568aaf153614ec30586b529e64baa289c5551246143e24485028a0355e44288adb0b5a1dc429f836d0e3e3b143188093012a16142ff88ae85eb14ec1c2963b05e22254519882705e912b624c84ac860712643f842f18ea633320fbc1f7091a01ba0fbc06f05e229cc5358a1b25660274280830314ee29cc5358a1b0912023c536871f070a) (q (ReplayFast.packedGroup 6 0x153406181a507061b6427786bd0bc258ec37c8895112e209c3c584af0e1e0fcc6fa4123822e046c091958901ea07e41658be903122f8a165c11b022e048c0fc958901ea15041b580c307ea55d4220836b0e8a0a8c25a86c90de61b6416586bd1d7a431a220cd0f2dae31da1fac0c30236045c09181f92b1203ecabc809d0a820dac0ac83f51d8a3af404a84411a1e2e44677860f1139110615186c9096a1b6427786bd218e373c85786a728450fd6ac480f52af202740bf804f059605f468742cb870613bc35e95d90a6e235440b41f985461dc41294123822e046c2a681231a422fd431f8273070a030c3a695ab19022354b40412396c203d407d812317be06245f2412396c203d406181230a9a06941658cf90c8a2e220d2cd090c8a2e32091c0c307062d8407a931b013a148c027812319d633e431f807b2ca213bc1e085e107de226437c87d5287609cc128412387062d8407a81a50186342431f874d11aa31ca08bc11b0a9a045c091849303f10b1e3b683b883f3046c2a6811702464ad438d8cb9178e2dcc1c28379263658241378ca7013a58ec35784ef058e225499585c282474ad4242851f178e2dcc49a8cb6822f046c08b83f5091a2d8407a8c9d0312329a08bc11b0546048c08b8ca10e8a32ac2448c95118a0ef43bb86c912ba49320b5c86f2121045e98d8b6101ea045a08cd0bf2db1045e04e854d070a045c0b580c32ca2226c3d88177023207e2165c537106107e61c2811702d605f6244807a82d72f040d28bc280f7030c31f874d00f5045e64f81a5195101ee06183850a9a594431f82731132226c00a808f0f3a1f543c687b102fa07e406f82510ce605dc03d940d022e15c2091c54d0e3632e464e8bc7196e0e145b0812304e6329c07a88951136307424c8537104e1fd430484410961048eb288cb68237046c1658449024612146924123a64a1514a7280fb015a4ad424282a300860dac25a81591a1a05ac19181232bce01fc0d8850f03da13fc18886990be21bba224d3250a8a539407d80ad06d612d40ac894908920c8c0d895ad093e1ae2165c11b0596121465c42cb82360b2c2428cba85970a8c16590f3256a242498d8b61194e010c14680a701f6008c1e087af18ad11260c58bf51a160cc664082fb81860bd2129cb6101f6339c64585472b6e21ec4218dfb074d06066458c650b5a151c0ac855719ba4a443658253271611b447d411b82360604b8d95a50891060617d83f52636339cb4e80b7012602540c0848d197506062468181194d0bee19882fb100a11262468d2486630cc41fac48d19710cc699d86931975046e151811b066211241fa84ed1a250fd61fa88431a19112615184490c6613b46928ba317f6340c69395790c1e030c24492ed2a7a023c1de909489db18cc0c5968119f62fd45ce86c9201a030c051903125da42f2224c2a316c203d41fa88431a4633f45fb8b9f0a6e0d840fa821d0f9a20a46ba43f58eca01ba198c11b07ea32ac653833119590fd608d828d0a3e0a8c1fa863319422ddc45a895d13790fd6146851f2636339c1e8858d2d3a02dc049809507ea2f2c65d8ca30912030c64b83bd20d90fd60c083318ec601ba0c0c3790a8e1c7c25a81590aba0604299838f0b29046e151811b05be0cc4689818b1a150cc65b085472bbe34343b88dfb2b750b7e6538cab195a12241e882df1919046e08d88d506620fd40c583c119110fd61e08c8086632d84aef816b0ee2159a0b5c3c11905046e0b5811b0782316a08dcb6101ea4c6c04e83d10546153c0c08489011e13b416f8c5d1796217c651811b018614dc1de81770c921eb216fc5550912151c5b081590ec61dfc2d88c65028e3374a8f83312e3a0fd20c0c3c118ad05ae1ba82a302d632e4650957709123254a9e895d0d920ef4276894282d74c6c5b08547013a029407a80fb02d60b7c09185470e3e126425a8159091215540c0808f19460ef42768537095620ac4108449064a06c421a88ff06210b7e04e82a3193a32dc65d8bc70a6e09cc1c780c3075635d4415879d01be01e44e0832503621ba437182df12ae1bdc2da81ec93af1104394422f803a0c8c188822f2ab9274e1b69514939b10dc9f349c780064d824e2c4310a0d26ce0ac8103063e543c00089c683730dd40ac86130caa06de13e81fb071a23ac4d981b9036e0b5411b417b85d205ea2a1c1590a864ddcb1c86b882f74ddc32f817a93830c9408f85230246331a2c1c27f0642587cb17417b82f6160a32ec55912a6197427048f98baa0c4207cc08901f1206e40d88f893770c8ca6849b384fa4c3a4d7c91316fa008a4d6c3412dc1267e0fa87968dbb1b6436e8c5c933b0ef4047498bac6e2d822c3c58717960dec62e436f80320cac05e836e91eb12744cf40558056015230bc7450c2d12b629c84ac8fd714e4af9417b82f61faa083c103020d18ee2a68ba681e303c431d41c186ea07023f5c35111e91cee0ad87ea8e47107c39d404d8e460132043c08725a6008a33fc67f047d25de0d6808e8d7f13ec35f496786d61514879932502ce029c07d88f0929b10f4b48494987161d94af0493f80da0c42465c6e506211fe63fc93249187230c9ee82132e91230e8aa8eab23a90a860908127054122fe91a90e1094e49fa28ac51502ad08f611e959a917b1adc36492a087831af418c83c09177) (ReplayFast.packedGroup 6 0x14e425682bb10522d7444492b50e52182c618417d80f60664027817d16fe085c60482fb1871085e0cc804f042e1234117c19910a22b6c5bf88b2842f06645bf804f0ee24ad44028252841b30ec17d8c0a82fb55e404e818b06d62dfc584801d2aea313461c826d0ee6153436c80c3093213bc6a48c49112e226431f93270faa094425f806102f9045e3b8848d090a094a027c04f033201ec5bf8bfd01860bd4608404f833201ec08b804f0a822dfc60d8381199a2254961820d169e58fc608420d86ea059c2f38c10809f045c0cc807b16fe306c60c854f0186013c5a7826f03ea12349688c16809f4c6c04e8b7f02fe4cec027817d182d045e106819916fe01ec08b8485181d045e5bf811716222d3a08bc53b16fe046c2a084b506ea05fc95981670026257460880f5022e4bac60b88290c162224394420d83322dfc08d807b1831068627793a70959066603d8199175629745fa8be50d6a13bc38c92e30a6a54d45ef809f013a153c5e381a1177213dc260882f2ca64b0c4eb41a1865229740818371052a543c1c387e10039066603d8217041a08bc194810303421c9c25a819900961d4c14492b906921602117c239186908361068ca68343068411c8a5d0661085e0cc807b042e1c9c117836b003a1854aba422f80f6066410b8c15052a329c03d8c1500f6160412a4217845a0dac00e9575042e297430a4217845a0dacaba801d04da0e0425a8c45188e30d436c8ccd0a9e030c3b788971132310c99387d50c7e5794050825102262d5c0cf822e833301ec0cc81a1194e0e2c61a953519d62c444888b8c834330d452e8d0a833301ec25a8217033208e408181a1041a1f74194871c84730bec6024199842e1c8403d8159033209541b589bb0ed20a9ca9a82950966027c1ac8238854f1c9c5ab900d188607d458888872c6a30aa12acb73182a09bc0fa86b5267d0666390807b02b208b41b584490646369462281030966543c04f8199047108b665c8a5d1829085e03d82171232083210bc38f042e244460a4217852a1602106c2fb18ad07e6b85860d0c162e1a0c4ccad16de0bc464c418198da2c445b241738eee1b244ae92aa80fb0fbc03e4087a6360de42a38159119901ee043848d00f5045e39085570ece0e3c3ae8d3908da1a9cab8408780f6021c15181170e4e1b24806836b096a1b5c0c0826d291e1bcca978172830312d4ad286f32a5e0a2c8f5417381aa036c06e90c7206e08b47e54087822e0d8c35b8087003732ec00d8539194d021e08b8087194e1adc5e38b7304de07d43268c9d0a8a0e04061854f0a7213bc17a8c57071e05cc3d687d302ee0934089819f031215140b383410b120c2c36883170fdd05ce2778539093207d435b83630e324cac41382a72e2e195c97584a90c120aa421a83bb04aa085a043c11700f6329c95a8c9d09de14e4ad8848b1112324441488ba80f701ec0c08173022e1214ac480f503160d8c0fc808707ea2f6a0fcc06717d505ce03d8181022e2f240b9851f051a2cf433488830fca19945d88325178619a444587cf0c1a1adc39382a300ce1b2407a91af28360ab4227417383f22f0a03dc181041a062c1c0811700f605cc0438d11171e0bc42428cec82e7045c03d958901f603d4abc809d031605cc056804f00ce05f45c981f50d6e221a15dc1f510f905ceac480f50186153c1b18067057618fc3018015170e0cec0b9407b83160d8c95a807b010e344467683f58d6e0b2e29d801a810f0624ac4407b82fe013cabc80a5256a562407d810101ea0274061854f06c6019c15d863f0c061d3403d8c6b09fa0c8c04342bb84e6062c6788e650bd2122466a420d8186060408b8727054608343bb82bb051a147c2a0872712ba1b2483b84852b6e4bb4a0d8ffb028e035c7c142bb870215041ba816701ea0aec65f890f19510aee95a81f9195a0af464c420d8186060408b872705462574364820d0a3e0a3483b8489011e121415d88c508ea47648df83f123990aee4ae86c920ee15042428ebd0ad611ec493420d86c64ad40fc8ca9193209cc73285e9091232320fcc54106ea059c0c4c0f500cd060608b83630e4e1c6415186b703022f1c5f9854f00962f94364838b093256c427785390782019c441888911161fdc5dc80f510521e3421a801d2e8a5394254826d0a2e15141dd8bdf12224d9c30595ed0c664bb431c8bd3281222fa0c0c1170e4e093c02580c30301019e24c84ef00cd060608b87270efa0c6c1c5891106d60a8c25a8159030206242a293250d72539407880fb06ba1a7424f41898546045c393877d0d920dac35b9681024618cc4418889217a1eac4148ebd25da486c29a974518e603d49754181871612d40ac83230302151499286b929ca03ec056849f036256b20c0c01d04da0c8c1c0854f0546045c39386c906d61adc1b19681024618cc4418889243242f43d587d10fc620a475e92ed02ee14d4ba29031022603d419b82bb25d608345c64123904656c429d8cea82371d8c0c04117822e046cb8d8123091a2fd2091c11702365c6c24680c31a160bd436b8c808237048c242811702464ad408d854d031234845fa8b9d034b030c3224189a1e61514a7280fb264a029c01192b50546010c0c48bf317ca1b6427786bd078258ec18a8bb9112e2f4c191878b010206c4abd870e83131514a7280f5256a))) (q (ReplayFast.packedGroup 6 0x122437286f727e6125c0318976809b01ec0558779009a07ec00d854b0c26111c13e81b90caa5b8c80686c924460fac48f89af0692070413140ab80f601341ba801b0a964b7c69693770dce1b84345891c80f7013400d854b0c2601ec474894504fa188c3c18655015616d448f86cb0d4a26ba03dc01b0a9601342a381fb06ea05641c8865b2d824ddc4b586a90dce10ec32580b4809b30540268cb906ea4ad409188890f161f8c441871906c6329c64e84470d924034182801b0a9601ec3bc848b0e06324203dcbc70186329c64e8c1528665b8c62b848b056a560464883cb030e07cc27983bd0e2e47e491c9097249a1794345869702963ad4752823a809b305465386bd178e2d8407d931b0a460eac00d854b07d215641f38381009a23a44a28cbb19ba1544143807b2dc6138462b84eb01431b6cb18404da6362f1c2a381170d2632dc13980a10d26006c2a58b6101f64c6c29183e707560fa438f815900fe0134aae822919ba550411087550ea23344272893100da05244a5404d96c203ec98d852300fe1a4c00d854b07ce4ad41e883e9060a03f437386e1081a255c37b819713865714648887b009903f649884948143006c2a586eb071e270203dc7af064a06c42da88ca809b0f7c3ad84e48037006c026807b06e22baa026c04d00362dfc151807b045a54d40838ca7193a2dcc62b86b50ffa363a026c04d00362dfc1b8807b096a05640fd89b3013e111c13e86c32a5e1bcc3bc91ef01aa03748658fcf00c60dbc291404d94ba006e03d8b0b0036121400d848d030603f4050804d026a2d8407a8172830703f400d804d0142046c09a417d8146113209ac1351832303c60b8b4f181a09d449c40fd8142013400d854106ea059c07a80fd02e7303c60d8c0d18220ef429b83850895031e4a395b12da632a2050c4890035020665e8b770c1e3282026c04d161601ea026c01b01020134050807b0cfa031cb1d80e9112e14e43f4866518a5031e62e83c11959028603d801b010219f402686dd096a1bcc03d867d096a028462d8183198102862a0837926762d8498d82c70eda3af407d968d18ca432c09b868f02da035487f406782b20dd495980a5036d0136026807b0036020403386b701d214e41c2867d0a8205f4249818880cf020400d804d00f60e3433e8541195a019c07a816706860a040d595cc809b01ec00d8081071a013433e8cc10a9e58ec1c28897264e330436c838d096a32ac4ae84ef0c7658c40898317050206ac40f864f1a8101362a0815906f24cec163876d13b6013464581f718c9020605080c70dba12d4379801b02e6020418c83c10e8232b2040cb6101f603d462e8c530bbe58ec1c286bd09de225444b85e1062a1be4413878b0a6e313c1e984af0e1e314427e83bb0bca0204219418386321d020bdc5df16be09d4306866911161e3433a85e90912313a050c01b018e046c0bd895d00f6060c6548c53014219945b785af0fcd060e1b1807b00ce13bc29c959b078203d444585df28361f3c050809d16be09d4306821b055a4f243f7417b98b60f0465540c7803605ec06387270d921ddc4ae807b030632a465f853901d1060e0c1831501d2023c29c853b091e32620c1c54102fa1c9c5bc8cad0c1a019c95080f50c663b44192941b02ce02b41a0861e82fb0d8c1ba92b502ce03d40338cad05963262063c17b018e05f40cc8cbc82fb031c0bd801b02fa32ac0c1931a82fb031c0bd801b0d7a13bc0be8199a636006c0c1c04300f612d47688325030602b403f861f07520714451418380f63b441bc871f071a150425a815913b63b144758095093e36720bec77719821b2494583151279031e00d807b02fe031c2e0417b82fa006c03d817b06c6155c3908541096a05646548199086a14cc76881ab064a56b424f417b80f64b7c0be8363003601ec05081830cd2220c44587ab0f9e153c2ab872100f6150425a81591da206ac19295ad093e14cc21a8199041a0d041a1817b067208742428c98841b1504abb816702024df20ccc54f0e3214e418141838d6e15045b7806701ea060c0b3417d8036046c65e895d195605f40c1c34109de153c03d838d03560c94185830d02261b44af2882d10ea1224452808e82fb006c03d80a10aae1c842a084b52aee059c08080fb03560c94ad6849f2ae20254468417b871a06ac19295ad06160c3408994b325ea05da07ec01b00f6028625a815906ea05fc182865b002605ea00dc07b1616305403d8b0b0035021e18d8775010e2d8200dc0a106c61adc00d80fd01421c9c223807b0ca60e4414081ab064a1a24ad682630dd208044958354822f284c12740a1814232e408b80fd98ae19943f6883301f9045e3a2807b11d22d8467380fb0502106a050d3c5014232ec08b8cb900f60e4425a8b61273e150c04341179972010c03d84b526ee1b8c2ae854702b23b44192849f0a6610f421d888d07421bdc4e540a19976028465c807b0306262c9bb40a1adfa01ee03d819916fe013c050958903162ea407a8baf070a045c4878bac822f06645bf8117014301ec0cc8b7f174a013e0cc807b009e05f4ac480f503162dfc050820d07063334487889b18021ec4061921a8143562407a9579013a062c1b58b7f003a55d41368773042e0e0c666890f113230dc3ea80c311be02842de8c28842f30ec62584ef0d6a) (q (ReplayFast.packedGroup 6 0x582c329839104c60d4410089ae81db4034364819923b1028605080fd00ce03b2091c187011d03ce0ac81612d1a4fa405b8953012a1362050c01b0a96019c3bc855b0efa03f40378317009a1b248068325192203cc3408697030e582c1c8868d0246058c07a80a082c743cc0a794db014e244a091c1870036152c03a891f024611d426e8ce1080e053a091c1ad2a7a036c0c140f3809a019c03783170036152c3be848709d640343bc855b0efa03cc34686d116e6329c65c85390fdd03f607e848b049d03f6033848b0ef903ce5b98cb9193a2c445e340a1982a329c65c87eb18ad01be07980a100de019c026801b0a961b24806813d252e5b8c6488127010a03f4091870d2515048e0a384cd24de0fcc926929b29b103f609e96e30622207c0e4960b1de503ce04480a180de019c00d854b014213ec076d00d0d924a5c7e68c9107f6034493784752191028603780670036152c0aa81272dc604f2037c0670036152c3bc806f01121df4364900d014202141d896e31922484c90683fd23f2121c1e540a180ce006c2a587790ab601bc044804d028e0504050803f07961514a6d845700fe03ca050c141201a1b243bc855b0efa0284042807f01da5b8c648921323f20fcc34b92031b861334346933681db24cc4ca8961053a19e432385b90455028680686c90ab607540e189612dc6324490991f9235e0fccb059203099a1a32037c06f0036152c033877d0d92403445796e319223e3490986970142100c09140a18036152c033877900de22bcb71900d0d9232447c69213080247e41fd920302b202840a684c30f0a114c2a2899a814340343648127099e5b8c9018c911f1a0fec909406f8036152c033877927c6056427d815511c6055c09281270202008cb7186c9201a3e3490980d71aee402c3a880ed28b1019e00d854b02b2151c1bc8b6100ce052409d806f1916319466e92910b5a0622037c06f00ce06dc18b8163064a0282037cb6100ce05140a481b702e2006c2a5855b0ec21254648801b0a961e840d640678036152c0268067191631942d692912636151c0ac806f01570ee44f7858d012a26e2037cb0700dd019e055877b16c2019c09c814701f6339c026804326360de438f815900fe02b4011858d0126071434b80fc838b4c6c5b080fb00ce01fc0568147036e05c46538c9103320bdc64e40ab96c2019c09c8147036e05c407d8ce7009a4c6c1bc85470036152c0ac876100fe008c04a8093133607dc0e280ab2dc507de1c8882512f1071628f828d2352468c77d91a6838305540dcc08f26c206b2033c01b0a9601345b080fb036e019c3bd80430d2e07c2033c04306f21c7c0ac855b0ec207b4033828d04ae09640d5825d13b90446088894f0d9506de00d854b09f62d8498d81b70036152c04481b5a636339c5b080fb10c6025427d85470e3e05640aa8471036906de0a283df036b1f0c21941998822329a0cbc6f719160de42a3801b0a96056466e92910313044410f89aa830f477c7bf840323b1060e8168f170806409a0bfcb73194e324465c9687193903ce07980ac8143329c6488cbb0142315a0b9c29f261a258a0b1cc150d7a329a09ec6c90a250486365849b0d4252e207ed6e32d5a07a4b05830726f102ae3bd86eb104a147c052c28d26f1028627997190aa20282046d69d016e01ee049897e80cf079c04681f0809b013400d854b00ce13e4af4817e80eb03ec090814e8033006447a406780ce013400d854b12220cb4ae582852bd20e2c47185232636548c345877480cf006c2a5806709f60134477891111aa0cb4ae5828506920e2cb59807b135e0064052807501071a2ca91407b80ce0134488838b11aa5acc14295cb065a23bc95a801b0a9613ec1e584cd002601fc03a971b201a1a04348807b12fa125a03dc69108de023c4e1807781ba035479940758eea4c6c47e8629261a0afa033c04d00ea01dc364807b0036152c03380fb12220cb4ae5828506921dd435695e90a464c8ca9185190a2e0b541f284de80f701ec026807500ee1b2400d854b0fb6156414488ef12220cb41a489af0d5a0294ba293232a4604f428c886b05a901ee00d854b009a01d403b86c90fb62444196807f0d620d2435681ff05fe17bc0da4077809a201495a801b0a964c6c5b080fb01fa148a03ac9190099019e182837502ce058c4a886ec809b01340bf8305002601ec174807b03f6013400d854b0aa6150427c856d02fe04941ba817300ee000c055867d04fa1a04041806704ca01d427040ab8036152c092801302b21ddc96680ab12fd01de09283e300ed05ce03d804d0036152c27c817f024a046c1f385c10cb901ee026848d00f5048e8ec80dd1f69031e06391a90e16474a063c7090e0e469a03dc04d00f6150400d854b0aa613e42b6817f0eee02ac2a9854109f215b43bb87210e8a0dd43648167256605fc09292b502b21224ae1867b11ee1b443a886e70e9e58dc294897912d2125c110951104461f7c2dc83170bca0dd495a88f70a82059c07a80c7174a303c6068c11182e09cc14140c792ba4ad43888877104e4b0c4a380c7192a190416f40ab824a1eda03dc01b0a9601340bf812506ea15040b392b309f2056438f811b0756570c33d849b00f60464b5995110c3101ee00d854b09f205fc092854106ea4ad499d92b30b3219ec29483e72b86) (ReplayFast.packedGroup 6 0x2340528135065a02a4b6d849509f626440ab40afa0d603447b840a9a67a0d2cadc96ed065a0a141b480af01524bcc0b9891302aa337427d8988814b04d45988ad304e654bc37980a50c5608dc0638f8101a241e423a845f239e47042418efe818f02240ee9399011d02965988ad304e655bc83c80d1184e3e02046c1352b964cf41c580830eea2cc4adc8ad304e60d2cb76832d050a0da4a9182350e6618940ca808d2a5e1bcc8f591b11ffa1c2406b91e103ba3e02046c32d011a125404484fb2c8e25d2046ceb5021e125427d92ae8107572c1968285010604d414296ed267a0e2cadc95cb065a24bc0b1817b2da205cc0b8834f069a0d249f480a50112023c0c180ed1326023406380d527c20f3c841907d07fa4202046c18701aa0f3c0464187a7c242220c1d3e9028e54ec5bd8023087202542a480e10ab20cf43408cd0814b403403bc077014905ee34895ca82e70cb4009807f024a1b7a0b8c32d125e1b220b1c20b15a62bc43cf8ae2827b2bfc09ac04d00360cac2c081030a960a5c04f830510fd048e13688550422084c7f1411ba47a0a4c94140a1ae5a311a040c067091a0202046d1df23b20ff48df408180ce121403780670036152c27c85530a8215b43bb80a1011a013408d81dd03c60794042807f11c6008c090851f12ba0202090c3910cbe0482040c06f009a04d4033801b0a9613e42a985410ada1ddc4cc86c9010244d415691ae82430ba4670411b92ba1b24319808f023617a4947927709e604f208dcc9f195232f45ba88b502f90236033848d00ce121400d854b00ce13e404680a100de154c2a0856d0eee07f403a804d02b23af419f847b08de1d7c4cd84d7029e03d408082e90a3e0a3404041198232023a040c06f009a18cc364806712ba04d404091e2811b019c242808c823347648df83ff1efd023603780670036152c27c85530a8215b4026808d0d221ddc050930b0232073c0f082690a3e257405241198036152c34888ad038e05640aa8157024a4d840808913087a12043aa94df0cbe16ac14692b103cd02ae8d7870523d50236033848d00ce028400d854b118a01bc27c85530a8215b4001804d02b21ddc4cc81c1023202ac0dc801b0a96154c27c804d029e040404640abaaee02ac1a1865f159502360ac815f011904663bb86c90722147c146895d02450206040817b057207e2076c121022102ae364851f051a19dc5188707014b3dfc068907680df019c242806716c201bc0a2813901560de498d85410036152c0ac85530e3e0134673937d0a66126c2fd84f9119e046c2b6858d1d8a024c05281190112197426c858d0242044439980ec822326946bb92130e0a4a52076c111011e058c1a38c1719521b6c18c80ec82c717a4abf84f318a6362409ecb6f0c1e3262090c6af108a35dc93c870b242903b6279920e814b013400d854b00ce154c27c88cf16c201bc09c81450b1a4c6c673871f06f2046c2a0815926fa14cc24d85fb0156058c24480ed01ea029404786d109b2120431c813d197e305c6548d490d7a048209ec9410279058e026801b0a96019c2a984f9119e2d840378139028a163498d8ce70e3e0de408d80ab0a821224076856d0e661abc0ac937d0a66126c2fd80f5014a1b4426c84810c7204446a48121912a2264413878d011e531464f8641195104460888cbe81db09b4b56851e814b207c052406f8036152c0ac80670aa6150438f804d2636339c9be8533093613e4467837900de1bdc365861908ca317c244829e80df0284033931b0a820de4026801b0a96048430c84650aa613e44678c5f0b1a182403781590e3e339c9be8533093617ec04e811b064a1bc40768163011e09b413a93571461058e09e808f2bda17a44338869257e20740b181712b7e314a0b8c6bd26f6303a0b1cfbd01a242e209ecc1b195a328c64b86bd077a17a4920412180ce2d84037813b06f24c6c2a0801b0a9605642a9871f009a339c9be8533093617ec27c88cf023615b4357873319ba028419286f109c211d4242831701da044404785e92afe13ccab18c52822332b46518c9716f20ef430784f3246903b61a38cbf192632a427986db1f6e49e4200923a81431224033406f80ce0de498d85410036152c0ac85530e3e0134673937d0a66126c2fd84f902aa06d426a897680cf013400d854b00ce01bc05580a103ca1b24806813d03c65b8c8f681272c16036c44696ad012240e2050c06700de0284055c01b0a962d840a38139032e1bdc0558685024223f2055c6f7011205ca037c06700de02ac12786c9201a3f3406e86951de502ae037806701431a443be406f80ce013400d854b02b2151c98d86f700de02846458cdd252202ac14f40a180de019c98d804d014223f4342829f08ca317a050c06700de3374348829e80df019c37b83790a8e006c2a584fb00de322c66e9291022101be00d854b09f6019c37b806f0ef61a142f6889311fa02d424d86a1281501be00d854b09f62d8403386f7263601342ad876100de23f4050813b07c203b407ec8fd08b2074a076c8fd06f2151c2c6948b12a9028600d854b09f62d8407d8ce72636055443187b511420254a45969080df13ec94886cb081a253a033c06f0142052c07e80670d9240340768199251503b603780a1029603f4033804d0036152c3be8779010a01fc0ef81cd01da))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c136803117360904061823d1a46012c2a8850b0c7203ca11ec199030e2a94598804d17360d8465b823b070e188401881f50702030c136824f003608f43a54199954a08ec0cc8b30847b1d9449989951a420a3c31c87192ad108ee1928aa482ff2bfc53880a514e2087c04e8545088e122c0bf4239863e0662117c6bd164908b62bb891a84571adc35e8d0e844f089c5ab422984521dcc3b58d26845334943b48d208247048cb374227988a18340c342238a7a10dc6ce421f813e020210ec5c728f1086ea60856c8147028c074421794ba02020cac4a50329054e3c283cb007e054a106d183232a12f487a41ff896e12e488e41fd8a7e19aa0fcc5d90f1d044600b8cf90222061c5bf8b1a82230a8c67c8c9f03f213e40e08cff0d6e2c6c0c58d0119da1b241c285510a72208cad1888318de4afc1918127003a1d240aa86d103c604420fcccf9193e07e46378b0919fe33d458d818b2b12340407a827b19d907e667a86650fda20cc2608cec83ef155c39641d5893a04320e0c55309f2248a0dec1bd2e523dda0dece0b07fe0fe48da411fae46047c8e28403238d047e1fc83fb23a5047630b86dd196903a6560811d01d22b1c3b58ab681d304745608abd03822b0c55b8771158a1ad429c80e9156a56fc44a92c30e5212140de40e9957a04745608ab70ee22b1429c8a15070e0c8c0ea8ab32b6203a44418abf257e13e40938d4904b60554368803b023e4dba0eacab7023a2b043b88ac503822b0c55e952504da00c42a880c31c064b4444a83352cb5047655b8a151582070456181d5157607dc08e8b0d0c662b14559860b117907de50a81d503822b1c0fb863315862aec562860b03f2595c1c482bd156107e656288bd156507de5638ac315821c7c1b6885115b614fc58485ad0c62317c55a85850bfe180437886db1e124aa431f8ab1071221cc2aa965701e214ca0eac4851581074e19496268383123456041bd958a182c55d417d830e31143978c34812b4f6c6a4403184da09fc14582850062093c1cb839d073602545a38ad302fa0274051932517bd05f65a3824f17ea2fcc306831b15a60564525801b17ca2fb429c963f0d6a592444581f30f1a0d74af68bd3011213ecaf488ad02ae01d43dc810312421444319867e812b09fc018826d05160a141278397073a0e6c127876517ee2fcc5a380950c722b4c0be822f149505f65f68a4b01e71c7c0ac931b19ce4df42a385590a662d8407d8a5d0cde119405687b511fa57a424b819b098a24fa04ac551070a18bcad585e90c1e2f4c2418bde806306f4079817d050a0a2c13f81c103a62f8c319860f15ae293c1b595790a823b14196801b25c602545f4820b175a13e436480310d7a49fc2798bd683a72b5c52795792b12006c07d820b015a13e4af441c1850a0a2c13f8851023a2b6c2d681d3090a18c40e08ad883a712142aa8adb10a216b4357817d050a0a2c13f863112460704244808f002e13e418a8ad083831554491843b0b0a14fc56d836d0e3e0564abc8ebd0a665a74366857a837b03cc142828b04fe2d2c3b88485156228b452e825281e70a1413f80f3156205f413f828501e655e404e8489090a2cfc0e08b41089a2d0a079c55501e605f43068727050a0a2c0de836b2af256242a08461090a18cc75e968d21825c4c0688fc4837b03cc0be8285051609fc242860d0e4e18cc05c903511e62b32095c4851d7903ce1b2817d0c1a1c9c142828b04fe09b4242863301e655e456680a31cca241c2b58489011e0ff481240f3890a09b413f828502fa0e5c1ce839b05161c9c31980170aaa1834002836501725a74ac485411d8a006c971848902020254049820b000613e41ae95710d5642fc15088ad03920c44079863926ce4b1c29c8bda80631504002801b25c613f4044817b04161b2433f84db09ba06f445684d7025600c429941c78b0a453c34c41c58ae659a20bec285051609fc0e38bf909122f545f3848516922f840e2817c838f1dc456a8a4d14ba2c1c42141c583822d243088be0838318343058b4083731a0c58f41b78da606dc30788a6836f26d468041b59576183458e41ad958626dc58d419b8f724a444584107a56a2892033ca71020e0c5c57f819900cd041e083831714e25b8c15180a515fe006c0818ca7045a54d404f92e314ba152c12a809d0a2e111c5e3868d044e02240bf4199852a006c081837114ba152ca8792c5024e0c440e1814c820f32ec53881072dc6315c0528b7305462bfc653822d06ca5b94acd410794e22bfc0408135020e329c1518bc704aa08b20cbc19b075d06561fe87ff106a13d20c4c8fd06f2544c98d418795ca310c2a0818916b229640ca8c3f0aa613e42b68c170ee21dac6248c4b186e061c1b2823c832b006c52c4189809a29620c3c6d1188655e4ac486c900821b6c6038387030e13e419089ce830f29641918127003a03b40f181548307264c986417b89fa05520b9c7772b121dd20b8c0912d95058e65c8a75160604f62a092e30101031e24287848153541c3af40a5827a020e142832d267a5bb4ae5838b2b720d241a5808303265414b5192b7134e1dd2046cc830632311a041c0832b724cf41a7834b0716572cb76828506d21dd404680a501522634044807f27d2125422a8463061210e2054c369050a5bb499e838b2b720d2c04195cb0eea) (q (ReplayFast.packedGroup 6 0x3d4c2149129028e43340a090e901c6052c8938431018244ac0e89123108e1ea43e091370f461744455951f2269019e19c8f530862019c19dc2df0929019e19c8f5306760504874814703ca449c0e8912300ce0b94a7e947b15e10cee19c89c51ea50ce6060912b08563bfc894953901ae3f8219ac56b22710b1699682c486631e043c742df8d2244e2060c475209a5044874841908e644cc16f81e503a210740349127224612d4a4280c085bf03447a9423985be08e218ac5390fad0c26ad28b34860f150418343058d923c5a027c541009e0c12183c01b060b571c2a543038c1e26fa0d0c1a12b350bfe1b280e883032674047818110290bee57f848515f215542b6853f16061234580860b09122bec4ce811b15fe122417442df85be237494442f995da2c9c59285510e8d0bde46b901085eb26c40b142f1a48249dc150925e85d3235c57d42df897212dc89042dda372471c15091d285b346dc15491b485ab1aec91342cb81022bfa163c3ef09e90b161f783c285830fbc1ed42bf87de0f6215ec3ef07ad023e204808e85770efc04742b989e2023a159c3f9011d0aa61fb808e85430fc404742218806023a0ffc1ff044106a62e681a8843b10949ba41219cba0a82004c0090241016602c821c809f0904027418983125a9a152c365054909260ac82488353018471d81a8837b16a41e6411f811e06f49ba811e84770aa411d904b05ca422a11dc2e704750aa68209066854f061c16e8b74830b0614997429f8e96091c665820a850f4ae4512427785f212e425b90fe83ff07fc88a84bd24f108e693692572222139425d824710a2082a115d0f905f212ec8e741fb83f60da41c4835c8443443c92884bb24c1086e219848f0f49074e2a9821a830314dc324417f890a1402082c1d3013f09dc0bf8329050e04143108697002a09dc11c817f050e0ca408286210062060404f824125da040c72a85172d1a18ccb40804b01864ac41109064830306046404221a10a005400d820b0472040c72a851b05ce08fc37093d92d2104160bf80150716012c13b8371013e040c0bf832906920b64328838925da0e2c00a82392d1a198c03792c5299208849a485f7011e04145cf8b470456030c36d9098820b09dc0bf83890472198c037822106e2040c194834905b21abc1c58e550a6a0414b7596e519f90a1e19483a70516093a082c17f065209dc00a801b041608e40818e550a36145c28c809f020a0a1c018880917e90a1e0378663049e0904976969108e650c42b08494820b184419480150036082c04f809d02062c444208031111620244108be526f604120bfc2770206395400a817e84ef2b0400a82a915fe2ccc58c8b11053d0966588803084572e241de8b8c844306045dc4213a346035483e420f802e4f9409a93ce840f055c00b41f381d603bc0a7c14f002d062629f8014813714a424e809b004503fe12c8bf480b709dc02d8fe50422407202dc20f0426452a00ac0ff002a29c4512863716c20564393806f0cc6093c38f8a4b03120e54160805a83131c9c0378663049e1d940e38b6106e606241a482c52aba0e7a0c4c72700de198c127876506e61c7c0c488c9069654140e3c273018604a651b8aa903ea04a20c4c27302b2198c127839706ba07cc0618aa90253154496840ff802a0dcc38f829514e228941c39525063a36940ac8b612636339c1ae803101fe088404982410046081c0e381b10afa0acc3ec81290ddd016e1668188802b06fc52e872715fe095c194829f1b4a09bc59a801515e201bc331863f049e1d2c1438d3c802b297457f83291b4a2cd412b829f03ea06fc1c3805b04561d2c0cc854d0c7e030c00a41bf94ba0dcc38f951b054e0aa45698aff1b4a2cd415a8295024e549402d83b5056607240d88359037e22b401182d7099613140ae843d0e6a14ca15ac25704de1c9c578806f0c7e503c143c8990f1a5314143808f09062c62154c32915fd0a9e1208aff06520a7a082c105011d0a869918080853f00c44048ad2853b121400b4297853a4a5c14b92aa853b0a7437d870725190a7694c86fd24f50a5e380928a850f183c482428381462b72140d1b720c6230c6bf91d484fb028c58a425984fa0964525427d95a62f1c5fb8a4b006200745f2888517710976104860d04ea2c3a12cc03107160cb43108ad284af2b0412ac0a5144908ae1b695fa810708ac0c3406f8332020c03780172cee29c2114caf10db62cd210bc2172e362bfa10bd71b042d01be041822906560cb40378afe8453020c0cc961b0451094e11e826f16ca0c645ab423d97720c645d5423b85de4112114c21715fd020e65c8199154e0cb414583a719020df40cc828b154e0cb43b482290db615443a488951132226c3ea87b104762fd406188610226020c5998b9d0c4211f413781f5069231141268dfd033e597c096423b871218845994199954a06641968cb6833308f411d8d21088e00c40cc811116220a145cd4199847a08ec22380311a421c645989535033108ee127823b0eca32da11eccb704760e2c11e4219a5864cac1b2873127aa086211dc23b17e632dc0188389047b1884598423b849e348c11d87748333061c1b1819918fe01346848725173508ee0cc8c7f0db6352444a8b3114ba01340c3847d1735066611d824f154a066465b83871662006c1b58621009a) (ReplayFast.packedGroup 6 0x294136866300de1c9c01781952a6a04120cac32d014a403436482531f1a4224a13900a805f0dac1c48a3f005e4ae40a5900d0d923c5c799869125363ef47cd84751c7e3ea20c7c0a504da2b04578827504de06640378ad30c6e0cb457183a70d6e0c643b4853116690596062811d014a09b4191801d2a2a0e9c5608341068609bc56981ab1a8224ec0a089848037006c2a5403980c600e4adc93e8823b0314136832d0ad60e9a062c0c5021613e40c780db01ba15ac78d848d027a2bec06e826d2536121457c956f133a059496f86f3023a3e720c7c0d501ba15ac79b41799d024c320b2c32503564b844ad85d10b9e1a22022c04508be4f3a085caff026a0204070d535013d031606280e1010a01fc165951b014a008c57f809f014e087a07fc2c9046d038627f80c5818a15ac09e8afb01aa1214a318af9133a426a062c14b00fe13e4070856b25be036c09e80c5090a22340b886f3023a40ea070ceb5299e032421e848d000615542b2856b0a66127c35386a30aee15fc2fc84a28183531c1a44067859e043a02dc0dd01b63c4a029c0ff175501460cc95b504ea2d1a01fc2a11f3900a600c8179005207940e7805100a60acc09991cf007e45a48da85a70b9654e442b91d11fe6472c348951f0afa019c8e4805b0b3a063c2fe82310f661b54424405391ae3d8c7ba8f810c0e1bf47b98f831efe16a4a9c88570d22547c7878f7d0afa014c7bd806788ba5282029c5cd00c205e42ce818f0bfa1ecc96a80530daa069a028c2b9003216840288f631eea3dec03085cd05423dcca9c8f0f078a063a028c5d1056604cc8da86cf0d22474201fd1cd0dfa473a014c5d3003207940e780291ec600fc7b980370b4611d479280510bf216942d38f7b1efe00842398f7c804305e42e380590bfa1f043e380212a5501460f286911f0500fe207953908ea215c3438f0f1e4a3df47bd818f25ae0162014c1cf026600a4028803f22cd01460148133003205e401f847520da01440658ff080a3174c348951f237e1bf48e085f90b4a46ec2bb84751cb2073c46b82b900a2005cb448a9308aa134c41c4051a0da0cac19293d9237a09942e38059049617f43e38021175100fe348840e805304cc8e1953908ea3ffc065907a804f01642e3824b2925006601f912d00fa3d4c00c8221056604cc897912b2252174c16f86ce8033006403e8f5300a2015c82684752255006600c912f004e1084894402780fa3d4c016803f225a009c89b8705224e0064897806700fa3d4c20a912b039e4ebc8914027803244bc210807d1ea6009c8958029002e0064897803f225a44a446d848f226a17d40b24027803210548974019807e44b438391350e0244dc3869127018244e4033807d1ea603842059129032a16ec8668791059a4cb44b99131004e1b247f0873500820a7c06883e300324132070c0c100fa3d4c070840b2251030601f912d0e0244dc38391350bca01f47a9912b086600a406081f88033024400c802280fb00fc896807d085e44bca81807d0112030403e8089002e01f4248824f085e44bc2119129082e44ac0e6912300ce00fc8968701226e01842df874b0582202c408932d0f8e1ffca248707219a0b8489a82cd065e042c36484672d6501f601f912d00fa44ac154912f054244a46b48487007e44b403e912b055244bc10d81e5224d086e01f912d00fa44ac154912f054244a42d4930d0e0a44da03ec03f225a01f4242848d28c644a477d912f0ba617e401f912d00fa1214a3191291df644bc2d382be80fb00fc896807d043644bc15884872a3e0afe0f291350e16449a158c21b067644ba10dc03f225a3bec89484e729fd01f601f912d0ba617748978701226d019e01f912d0572019c10d807d0112030203ec03f00ce44b48978701226e13bc03e8a9480cf00fc89682b9056210bc03342b1807e44b424482b880cf00fc89684ef152a086c7a9803f225a019c15c421b807e44b425a912f0e021c1c3869137226a449ca5b81ea80fb00fc896807d21d212e489585dd225e12d4383870d226a449c192935880fb44bc10d807d0bba44ac01480891ea5086e01f912d11020aa4895407d896a44bc01f912d0e0e1c3489a936b224d00a601f912d00520aca033c029082a44aa014c0672252015c1e98079007e108489782b10b7e0afc10d90cd00520cc403e42bf80ce44a4210912f007e53fc89642b180ce44a406b80d11fc2413422f80a52e4907e62d981658d4205949984067805a015c03388070f2a01f20b2c0150d95019e01f912d1b3e44d4016805700fa1e3c9ca945f226e44e415f82bd0b8a12d4a77403f80ce44bc01f842d0826107c7a9912b2252015c0fc85ba81c300b42cb85bb002e1e4421f82c48183123c00b403f866a0ce489480c108be116c19e8067225e00fc89580d91ea6052c0a393a5224e43340b2913505b60ac4571403f81820ce4894845f1fc200fc06b8f52807f384c19c91290182114c22d884f01c23594033803f00d2370a19cc33d00ce44bc9788e3f1ea644ac0a5834e81830cf419c8f530296019c89780c1225238fc895834fa98e4ef21a4cd650621030619e83391ea6052c8938067018244ba19cc067225e0364978912b22521acc89a88c1099a0ce21a3c3210ef50cf619a850686731bec89b40c1a74a1c2489a406780ce0a74033848d0672))) (q (ReplayFast.packedGroup 6 0x2ccc0f4824f01f22b4c2c1804a81f30e1c0fc828701f22b8a0fcc09503d2093c05282ff01d20c8c0cc8719070e00c41cd8381018607d407c8ae3052a080c3e887f303f20cdc2a781271651080e30687c9110615e49ea872a83f30e043f840f9814a03a40fa80c3070202540f481990c1a0c8c1c382a5055622543d687d310ee59443388b350c7215744ca875f16521b4435b854f0e2605dc27580f9057107c6b1f8b2083d3095418480e9090e2c6442081e91106195495f82f31a9107a65888ad2816b3bec150925c810307544e6405180a202d4018808106f258ba040c8fd18ca02041c4801518ca23f43b296b30332151c38f815916c2021cb82898f01d628dc13a89cd2a5e2e0487f408187121d9400a801d003618845b096b3010e052409d80fb125a2482028c015016a319447e81e900a20204018876517ee292c196801d2d662ee411e94168103005404041e9802a1dbc040c081149502d600a80b5009a29c205ac015009a292c47e837902b2080c38f8031071207ec3528929061e358405a41afa386474477f8f8283574164339400d853a00340d0c107002d003614e8a9d146e06ac00b8545152a13bc0d781a7034200540068a5715521af436c963b112e1e2c387848320b1068651b8a9506d6005c2a28aa706ca574c0d041af802e5694b3b8aa9154e0d9418a41ab853a28920d3c29d0331067682490471dfe3c7a0c7cf771dfe46da0c1c2dd05b238fc77d91c482f70cfca3e4165813e0202082c10d2e89026657d8071933a2be2035cfbf1df63e7a01ec0392122427471f90a8807300e48478efb213d00e615082a92125000604a802f00e20004ac49579003603ec080809111e10006038803d012a09b419683a70ee21dac1bf80db005e000404481dd030600e4007930b0132401403590268133179446b8aed15be0c6417c406b8dfe40a2007d2b90cda5a8a000c10500e209b404a832d16720e9c06d80dd005e05540ab81e70a2a01ac02380e70002016c788800f026e158c2b480990a66135c3828f18820b01c401e809504da0cb41d3877106fe036c06e802f03a201b428a96032af256e431b81ab060901c601e809504da0cb41d380db01aa03740178165020a07440aa815700e2039c0209603071218dc310810e820b00f404a826d065a0e9c3b5837f01aa04141b5958916fe04040268aeb1842079c0448139030608ec2ef827504e62cea082c02f012a09b406e80d501b60cb41d3803d02ca041404492af02f6079c02380e7091e069c05c4105807a025406a826d005e0cb41d3837f0ed6060c3b8818f0572082c082819d0e0a1bf4844419da18e1c2c8454105865a0e9c1bf8771261618dc082418f8ed6060c3b8908121621bfc33690ae82cb1dac196837f1e1a3f447ea808903061c147ed403d812a00f4136832d074e00bc59c8165031e07bc03f808906d204d499e834b01b60674242800104da24dc06a80db035e5b2c2b18569087a14cc0f490a921260a840f8909e83d303540f490911c7e42740f8cd35217507a61368efb0e1a084a0d7cfd31faa3bec7eb419d86d200e4242893708ea0326064902320360a8480940c98192404471f901881930aa477d900e807b09b40c7803d07122bac1a18d6b04c500f6196826d031e07bc03f8165000202541d387710ed62ce406a802f007a05440ce85b50192597c85d40c9819202642aa86c50ad24e2a0cec0ed27e21bcc26b85630ad22594064403d865a09b40c781ef0112059404a80db01aa00bc672803d2ea64fc401c847527de400c8008e3f200d00f60b28ce5065a09b40c7803d012a0e9c3b5802f16fe06744c980ec831f05941968095005e070c0aa815700e2011c0c7836b16fe013457586350339063e196802f02ca070c0aa815701ce011c0c781a78326043a0c7c32d005e02540b281c302aa01c40ab804704da0e9c3b58ce501da264c9ef86370339059604a826d065a0e9c3b8876b06fe036c01781f103d202140448165071256e431b8aeb035e18841a1818f13265aeca3f81ab034e00e4813902d1df640520d3c0d504da562c23981a6831f02540b2832d04da00bc0c780ec8357020c13a80e8834f428c85c8e3f212d06561578238831f18dc19683a70ee21b220b2c09504da0cb41d38771288a583ca64832d005e03b208ed4c901d9041619683a70ee20dfcaf486c9299219b49a48089255e0b4c0f34095820a198c0b2806f0e4e025408580a501ba035406d818f023a040c0ca418f82ca041404a80f5021609b41c492b90cc601bc1968aeb0c420e9c1af8ae315e21da414883190d6e0adc59a4165820a025408580a504da0c8c00e811d15d60e9c0d58e6b068651ec49d81391309041608580a504da0664028827507120cb43108256812b09b40858105012a0c8ca92951508fe0e9c02983430d0224ea04ac26d021602940178165023a2bc4196863706fa0e9c0a88ae30ed2044c1488319166a08a404a41658cc601bc393810b01b6035406e80a506d653f404f8aeb0329041608580a504da090413780c301ba036c5608217003a53f404f8194805f00bc27e84fb00362bfc01784fb003613f40528105023b2b041378ad2820b00bc27e84fb003604142758e6b031d04160cc827504ad00be27580c5023a02940b2818f06d600bc5758050805f13ac062811d02ca063c06d80d501ba) (q (ReplayFast.packedGroup 6 0x3e42012c025053a00ac012856b0b4a16a40f2803300ba169c7cd832d06560c9401a8993047a257201acf930dfa3e72012c0290b4a16a40f2803300ba3e5c2d58f570422169c7cd802b0aee17d42f980350b2206643338f99033a3e7401286fd1f2500960f28f9b0b9a11ec794883d0f821f149ad880f01ee4e4c0c68df91e7a00941518f4702924faa02ec0dd005100ae01981e50b523e7c91885a50b5200cc92480330b5616a48a285f50be616942d48029006600d401588e50f664b5434d87bd213611ec9254035839e45f48c081cf22f207947b382b322f615ac0cc866722fe11ec069905e806700a40e785a50be617d40198eff01c600d48c3805d231211ec069906080bb199c0cc856b231500d607185f500663bfc01485ab0b4a017401a856b24d61a6c3e0935b032100d607185f5005200d419680c480bb00cc2fa8eff005216ac23d805d0f824d6c0d787bf01a6414a0d7c0330bea3bfc01485a501a642820c8d1510f7e49a202ec47b0bea00cc77f802900ba11ec06990a680bb038c01985f51dfe00a42f985770ad606740c8805d0b9621b48248143006906769ec874f068d064606990a481c717d40198eff026600a40e781e50b5616942bb81f12306451c3df87b325aa1a6c92a925b08f64274121883d05c2172c9ec9258806700a40e781e50b5616942bb80331eb23da47d282870f7d00d62fa8506806700cc0e781e50bea0a8407180351ed6052428381e5039e15ac7b740e3806607942d585f50f66038c7ad814904ae141a071c02903ca16942fa8591006e38643df81912aae08247d882a31e2a05242838041090a272201ac5f503ca00a415085a925aa512417085cd107a0184a169395033a063c25a85031bb23cb2019c029039e07942d585a50b4e17d40718035006608e47d48f6d1f82239423c93c10f663ccc96a942d08f63f1a071cf3f1e763ce47a08061006e239423c87b31e3a4b54a16847b1e8500ce01481cf03ca16ac2d485f5094e0a3c15081af064a0a440ce8f6b1ea2050c01980e31e890a46195832d03ca16ac2f985f50f66200407b859f1eb610fc24a85650ad623b44ae419d8b9a018496a9395289250b441e818f096a3a040ce847b1f663f240a182ef1e9906767968f3502860bbc0ce428f8052073c0f285ab0b4a15dc7ac8f691f4a03dc143c7b325aa21741378fa708f63cac121883d05c2172c7d593d91f5909be33385fd048a171c32141af894e00d401481cf03ca16ac2c881af078e200440392d50f1203dc7a880610b9a20f4a168f2108f63d720d7c5f5054217cc21f8495035e07942d58f5b04af15ac7b041af887e17cc2fa8495054200a40e781e50b56169407b87b325aa4e540d781f11ed60844030942d1bb2095a0d7c1cf03ca17d42b58503096a3dbc0c7c06107b9007e253801e805316ac0f081cf03ca16a42f985f504de11d4014818f035e0a1c1968506850f11ec23785a90b4a169c3be86f70502125419f834306ee4c7c13195fe831f17d42d485ab03ca07841378475005215ac0d740298052063c8e2426f84de0cb414e826f064e0cb42d581e1039e07942d485a50b4e17cc2fa824f07320a043ba826900a6141c01490631eee46dc2398eff23890a0648b849484df17cc137824f04e31df437b8afe84df07840f285a90bea09bc2b581af04de50440f0856b20f605b4880426f8b56078400c81cf03ca16a42d285a70bea164401491d922d647547bb91b7005a3bfc8e2825da0de008423991d684af3cb47b58f5b2ea23e8212ac2811fe9094e2648502849b15a448141f183e23e941508fb0847b1d8ca7d4239a29a3bfc7af423789f222b2118c6d9199a5654387422f845e2b9a114c22904620aa406c8fb084633e94110925284533eec93982b324b9087e7e292691dfe492210dc5df134231c43068b628433085c7d88f971df63eea10bc217246a088491f4217a5e204cc939420383f23e947d882a11f2d07e60f89235056648aa0f8c1331dfe494a0f4c0b5247d06d62bf857318be061208ac0e7022906b60d680e90c1e06d20d2c31d06ce0a54b06828b261a072c3ec41779dfe3e3a07ccaff01f22bc40d28ad306f607a4136828b0332093c1cd839d03f207c46d28b3304ae030c0fa83650c1a05dc147829115c6080c3e8824d05c608620bbc719042e1fec3d6888f2c4a05da10cc1e90516093c1ce81f11b4a2ccc0d28ad304ae2c4458c81f9033218341b281f501860e6c13680f915e20dec147829105da2b8c10187ab02ee142410c848310ee2c8482c88d70e29085e38c879683f307c40f4828b049e0e7413680f915e20694569837b1b4a2ccc12b8719018607d41b28b212c7e220c3e882eb0fe507a651281f915c607c423b81a515a602940748217065a07a210bd5a503e107e6a4181f181f22bc40f8829115c600545998333166a1544ac288952586566c59041f1966a03e40d28ad303e20ad459941f1966a154438d80f915e20694569837b2b0a225451280a501d20bfc4cf41a581f22bc431b8ae303e2069444187e50e4e09040188a2504ae07e459a83190d6e1994594869f065a09740cc41f981f22bc40f896e5034907c6599836d15d628920d2c1f104ad03e607c8443049e1d9459a855103320db412b96bd034a2b4a0f4c19904e22ccc306820907020a8c15291ab10e24c5c4e840f9944a) (ReplayFast.packedGroup 6 0x9e00880270eca00942d585a90b4a169c2f985f5092a02ac667805b02ba0d4c0ac8345000a0b5c0148227016601048068e871bd60ab471640ab892a01f62a280f880b717cc2fa84950022009c1c58003004a16ac2d485a50b4e15d435c8ccf01f202c41b5805b229e0d7403e85070c4205d40e584c680fb006c282405b87160eca013c5f304e10046109805b0b4e15542d28011000a17d401285ab0b5215dc2b58485004e5624abc836b008201549be80b72d1a093404980ab015e58bc03e40af800a000c0f1839704060d749d990bf115a0752055c05b0b4a16ac012856b002200142fa80030b4e086c03e40278ad6016c00880250b4a169c013838700f9009e242856b00b6004401285ab0b5216942fa802700aa0e7c05c81e3040611d43dd4027890a15ac2d385a5002200941a0802680fb264c33f405b802200942d285a70be61dec3bb861906820cfc2b58485004f19fc1168993002e08dc09381d1061500462d285a70be617d4013801080ab0a14ad040278ad6048a008c5a50b4e17cc0578213090a00440c486f70c3207f43b880b9004e0a0c02a81e30076147c7fd870b1fe901562428027050602e42d485a70be617d402a81cb00b6409c80a81331e2d016e242828301721c2c02d851f1fe9015605c80250b5617cc0f3828d048201f42c8870b0dfe3c4c7f38feb2052031402a405b890a02e41a1833f269e1c2c02d811e8077078c0e8803a80fb02e432c85a90b4e17d481390150e0a04cc00b90371e2e22344c9402786860cfc2d485a70be617d401381e303960a34055803308ea0392013c5f30b4e16ac2428343067e16a42fa802700fa147c9a7803301571af457d407d80320abc08c40278be6169c2d58025004e0cfc1a085f503a2249418589930076147c03e82af0156476201dc343067e00ea013c343067e081c0f181d1004e147c01dc17b04c5009e31e807c8023084c24280250b5616942f98777004e081c0b981e3019e00ec05c80112db60da407f40cf810a005a013c5f30eee084c01380412af2033c3bb8485025b0a140d640cfaaf2121401dc9970359009e2f98777042612142aa80af004e17d401285ab0b4a169c2f285730aee085459c81f1007604b407580e7049a11ac067874b0dde06543c9412d804a16ac2b9810f021a55e40af85b7009a5a345759349025a079a10ac2850429086e8cc84b2842b00c411981b6842716942d385f30bea048a057c5a50b4e17cc2fa80af02471dd43bd836d050102be01380250b5616942f9856902461ddc0148123090a00942f985e5036e02bc0d6812d83a2078c2f980250bea5624abc85b7124a5c844c9821b000204b2057c485040e06b4abc815f1d7a08cc0188017015e16dc00041a588de52ba091c485004a16ac2d485a50b4e17cc2fa86f70c3222a40fe80b9024606941098215200a04cc7884215888a08545b64213a27604cc7aa41a59f0a47e48f982b3002e47c415c86fd02aa0a7c26e91fa82470d0c19f848503c607440918b6d034a468c333851f23ee05ee23d817a834b11141098fef04c2147a01dc77704d600a6142825e804f00ec2f981990ad617cc2fa80250b5616a42d3802703c607440cc84850222069422282bb042608e42c8807d005246bc8b2906b08e600848d6423981aa4174840904f05421efc83f87b308e621741379086842711d41db9003054240120d2c21323460edc06d9000804f009c7c280d701a2069c800851520f9009e0cc8485022211140d28f8905423e1c23a84731e4e3e2c06a85fd1ee2072c0138f64834b034409981a721021454802403b8be600942d585a90b4e17d42b9803b04da078c0d281990ad6000c2b4823b0472069c23a851500660abc06b8fe505663f9a11dc1990aaa08ec15780331aba11ac29981a702aa1354b66423b9ebe1c2c7ad423984720abc06890510266415211cc0d1006906962f9803b039606642fa80250b5616a42d285a7030e0624b518777289a00c40d289930ad6061c1b382d70332121411c964f01725a3410d8b7f268e030c11d423982220664abc80a3047226744ea4239a02e1c14808403b8be600942d585a50b4e08e42fa85f30b4e16a42d5824300760a1c157801904ae0a3c06e8f5b05423d62147c4750e1628c2143c03308ea01da12bc01901ba3d5a01dc5f30b5216ac121803b055e0064107870b2281083e2f98199090a044422285f50b5603543858fe7076e415201dc5f30bea169c2d485ab048600ec00c915922860354150905708ea453201dc1d10be606642fa85a70b52009424282ad04ae46fc86b80d501b600ec84b820f2029095e0cc84850222267422282ad033212142d38257124a18f47ef80d5076e40fa12bc319195251ec63a42438ad6066211cc18703e30624b5192bb0eed073e333928724d60a8492541afa386474415091dc833b0cfcacf4191a40a45dc89f84792119017602e8dac81c7038c7e640f7a3b2473415091be806b41dc857909703c604cc7994033806a00ca071d24d1dfe49ba062c2e11325017601b8d8a806b00d47cd82a11f5100d61598133245900ce91c92571dfe3ed2014d1a3234a0a848d3402580520354019802508ea00a40e781e50b56169406e8f231e423cbc3df87b310ba11cc1378f30806700a406e802508ea00a40f285a901aa3ca2012c0250b5200cc01481e501ba)))) (q (q (ReplayFast.packedGroup 6 0x2e436480a3204d00ae02c802b003a03e2015c04b00560c940938059051602c4127404b837e0b2c025802b064a049c1c3828b00fe0724185829b01f24c6c05684948097274c02c402b80b20c8c1c3802b06da0e7c02c802b270e0db40df871f014a0c8c1c3812700620a2c120802f029a033c672929103da1cec2ed81b101f24c6c08080ad0095033e093805906460534145802f00620904052802b270e03e40df8559263603ec080804311fa07b40d981b101fa4ffc025d3e9129a008a015c059019e2164015828b0095033e02c80d3049e0a2c06740d3812a01641918127019e00c414580c303321dd44ca89610c72067c12887d110ce06aa067d00d0d92025402c8323070e049c7bf814d201a1b2404a80a5073e234c06b8ffa818b0314178870b2afd0316882816d210500be1928011005d02de945926f0542493205ad23924ae38fc93b40b3844204cc921406b80d63ee2058c28b0eea07244b04045863e0c8c165402f805a23e42fc402d80224c32015d52500b1007e7d68307008a124c00f92312536035c810401f8aca4bc4016801f24c64814008930d0bf249c42bf85d5231651543e0935b005e035c8e8902103ae12848a88185253e5324937401f829243740a1911325e2498c0ed915100560cac00f85f919ba49ba022cfad060e02c4902802f01a2035c8e890a720420784022926325e248c2058c3071f5a00bc06880d723a2429c810804510064f3c05c923122a2010410492f121ba371c93187b30d2a072c96a918b28aa00449869270815f004448640ab813a4c9407c40538916198c24684870162025405580af014a027c07c801d00de1c9c364900d1616014c061907725da11d4aed97451ff647341e580d7237e3dfc150814723b102ae0598487091a0a2c05580b08167123414480588163121c00b40af891a0162055c16515fd01f6902817723f901863b8813c80bb2dfc0264059821629c2027c01129bd00de3b59452806b15ac00c4033850a02e2013c367064e51340c996a30a4e0152012c2770455008600b824f0bfe04d40b28c5f0c6609fc4c34019803202d40f482a92455006691a92731c7e494a008c5a50b5600940088019117216940108033004e17cc00885a70b56009400c824f090a15d42b983a72e1200c413f8661002e093c02780b9006a06e481a4035817200d40c382830c7e40ba01ad21d055e4582010c5f30022169c0128019049e12142d2873d074e00c400b804f004100ce008802500320e9c00885a70b5217d40f180e30032169c008803108ea030c8644027802200643e585f30b4e00942d485a50bea009c30d821e804f1cf412784850316008609683a6803300642fa80110b5616a42d285a7004249249509161006e4a7c3d992d5004e430423a847b043e49a494e81e303a2479caa7919a804f009c8f38033043e49a40e8919b0b9a20f2019c473253a01648cd81d101a63f12013c1e30396087c8cd847300b24a72010c0110be6093c24285a50b4e53ec01940198bea17cc0018011004a16ac2d485a50b4e1644911913f23fa487401b80192366078c0e58f8f22ee3bfc902847508e64234010921e80333a3489f87bf0f66217400c81d11f1e3bfc0999205242211cc2358d65243e5d1c3338198803345dc137921f08e611ec0c84011804e15ac00880270ed6169c2d2823d0bea000c01285ab0b5217cc2b48485006a078c0e8807d0032005c09e805d016601843859265054236a2030c13d090a00a202ec48500521c2c8f140198bea169c2d285a90b5600940088027006a01f40e881e30b22017400c91d523b246dc8b58037253e1ecc96a939500c2471423a825c80c315cc2bb80612892063c9e582e1096a1bd48ed405d8bea17cc2d385a50b5216ac0128011004e00d403e81d103c612142b4876b0006164405980b100ba48e48a0923522f60abc10885cd031a0a9c3d9866725aa20f40b5405d8be6169c2d285ab004a0044013876b006a078c2fa85a900fa000c2b4848503a202cc05880ab015e49f48c7915524fe091402e40b18162494a059c55d08ea11cc235841d00d209a4ad4851f09b206743af40b1a28e495c10882af054e199c92a874f0dfe4962057c5f50be6169c2d285a90b5600940088027006a01f40e881e30ed602ac05780b122b2455c333820e816301842b985770f7e1ecc96a9395285a51249e5818f05c2510494240afa32644948c882af0422199c15340ab8e9e11ec32f851f041202ac057975123261bfc8ca40afa1621bfc85740aba2b21bfc8ad407d83a2078c03e9209227647cc8d391730f7e1ecc42e826f241611cc23d91ff08f2420203ec4850ed6005c09e82e8806b009c24285690bea000c01285a90b4a15cc01a80050406016c0aa801680b74d84b6640358be6169c2d28011004e12143b5823d006700a409e801680532be4580860b02c5009e01285ab0b4a169c2f985f5092a009c9798029088d009e2f985f5092a01f42f985f5092a009c00880250b5616a42d285a70aea09c41c58765086e11a42ae800300b6010401992bb0c4220ea019c041086e000c13681e3006209fc1cd873b018600d416b829901f2029c2c792e307ce2a5455386b5006500d6020900d021a145401a405b8eca066416d900d0156016c0f194fd02ae2892055c275012a28da02dc2db0032478c8d7863d044d) (q (ReplayFast.packedGroup 6 0x15e003852506b614bc295851d0ada12241264055853a001a028c0070a8205643ac404d88e6242a025c43312ed011e9598006808700442fc402b870e4af4a8a40218aba02ba00ac221238d001e0298059000e03e4020802b07162602003c017086e01640068559049e0c6c00a82a3144a53f49928545000e21e200ac0150e4e111c0108047008618dc5254043808e012c010819901f2010c061838b010d012e0d080478042029407080f880432b8c00a8727182a295c052822716ae0dac0be888b0f9e00845758baa804302945ab83651622239c0558c2a802b093c07c8015182a00846224015802a01bc553404380864aea015c24f0ef600ac3ba404380860a74020c0432b1255e4020836b02b201741838b7f003603ec9be8489008b154c1cb84f9049a00e44bc809311e1010e145804d049e0e5c14280cf008a006c025804701c2006c021802b06d6056427d80890d7e01d495780c5020218ccb4089131aae3cbc04b897906ba1444a054047850a0114070828b06d6011c0628494808f0114026828b008600ac0238495264a43cca7e80a701f6008c03f8070808f0a2c02280cf04da010c0b7804701be02749928494808f0a140708031051600ac0cc824f0f321e6c95f92c31c0602840548494808b0a1402b40438086006c006404380860114023805100de141a028c0510085011e023804500f200ac80686c900ee00ac022804306d60a2c127877500a2125406280a880a313ec2418016808f0114031802b06d601540238051071209fc1cf831714c22a9c00b8a5729fa03d43f58a9480a3011c02a8051256a005a023c0550086011403c802b06d6029427d8aeb065a3ad403d932529fa02b4062806d090e011c12780a90ee901ee029849480ab011402a806faa6a029404f4055864e01141b5806f256a0a140c9944d074e015448a96a280df18dc52580bf002e121c1278199010e0e2c04192ba80c70dac1c383212d7a268c02580512a9a0c0400b4051abb63ad408292ed12da53f2023c1e703de011c610404380a2011403c8043002e4ad42db8057851600c4067824f0332020c0434051808a00ac02892b512ce120c5538a37086e4c942a2855908ca117c24381990006183446387f903f1014600b8559096a011403c802b06d6056404a80a5013e01d4029824f092a5a0431983df00a2033c0268397255e05540808913087a015c0b487bb0a32147404b94072815015e28a80931b9225e4ab8405180f247548e480d110ca015c15e9073101a3af4b92883702c246ec16384a521a10136145839d049d011603c9589053a0c1c2b58043008a0e5409d801b0a820c1c2b1856b2b1203ec5bf805d2af20dac0ac848509123b14001807a808b0a7403c801b0a820c1c2b580430002158cabc9589008201749be8b7f06d605640aa8913018a024c2448003049a4d844bc8397023d010e00d832328c100ae010802b0516010c0bf824e8057339c98d8b610a8e0dac010873f0e3e1c9c0ac83a708ee0e94ac98387008a0c1c0154045849e198c03740438042151c1b5873f0e3e056408b95792b12062c02e8ce71bf60e9cb7c9593070e00ae2aa856d091255cc129887b0a065acc07584e8804300ac124802b0042151c38f836b19ce3af404081bb003500ae02287710ede0664026873300a200540158043004202fc3b2871f06d605640438b61263600749f4819b00c601b4202402b8ee200ac010404d8ee200841b585470e8600ac010854706d64c6c2328ebc808b00842a3836b2636339c04880451bc21d0a022c0210ee20e5c98d88a1006209049f4806d00c61d946738b61073a00542a3871f02b2013402193e5008a07b4188801111225372026c0210ee200c4120802b96c20054026896c80431dc400a80d300561dc43b7802100a206643b281c6810f09cc094404586d605640cd402b8ee21dbc0cc802100a209cc12088fd002a1d942a3871f06d605640528121112633745b080c30cc200ac0cd8397072a41d4835863f011900ae3b880a500361dbc1b58387008a03ca010c771002a1d943b785470102006c052812108ca00841b58c5f1d8a021c4a6838927fd008600d8127005600742e4848307be008429040818ee200542a3871f02b22d84673800d0102005a069c04d002e013408340cf818600c2062d32529fa20fc05380e727d6008c092801a81530a14018824107360e5c07c815901064c94a7e8545107e006c05380fb0096008caf3855b0e4210dc4e6896b098a02a2041c39d1b4a00c41458199050a005c51b8aa7264a07d404e88870d6a2a52038c14d02061b248068f4e809700e427d8089115900e601584f9024e0c9411b825b010a01c40418569000600e4a8a801d2a4a26b408780cf276100e60938325005608dc04280710106000c2b484f9091a121458489a3005e0e1c0a9825b039200c41cd83110a1e35e406789710d92043c75e80c3018a00e40259090810755d41d381c909a101c60158127091a00bc015813d024e13e4242832502a62bec04188d700e248ca067c46b09b235b4ba040b1a0b22c02041c02b027a41642468b008097049c192804b09a200ac2429059016204444ce808313462c24a8a8b8f04b2343a058c48d0055012e77d802b046e13e424281c920b2012c2468083a0b204444ce8ca88097121424689a316120074a9280830222) (ReplayFast.packedGroup 6 0x25ec048957d0c660a4c02189a30de20a140c1800b09ca1d2c0ff807f1df638fc92c800114cd002e0138097052602544bd8043012255f431989a30de2182414280bb00f601d4025800300ca002c2bd82fd0c5a4ffc313856f027e04c2013c68b004e0234027400b80f601d4304800300ce11bc0058532809f0a4c345804c808f474c7bb80d92389009e021897b012a174c6df80170102010c3d3813500ea002c4bd80bf0b4a4c3426f874b0047015c57c811d15f6267491d4013857249e2005c08100261694986804f0f4e010c2bf85d512f6148405f80950e72002c24f813b28a203ec011808505d20142011c1e303ba03fc11a400b801603bc0f980eb2e6a07940a840138102004c31980950096013408197212635004e040804b122a01ec03a802712f6025439c80470afe012c29484810bae004c24f84e5124a059c01140138016004c04540278102012c48a852d0006024c0488095134655f401386f101e207ec9ff85211d6a127ca21810901d9011e07f80470099024e040804d011b040c00b408b811604d4026406380c646e48e981331ef101fe16a807f096e12e4885407f90b6441a033c0bb04f2533a024d4d5085201240ab40578db22c1201fc05f007e1a542ea85cf00ba019c02b807f013e0184042caf9160a2c0436c86db15f60ba44ce917b244e48dc31f81a880ff078c02e869512f6015c02f820300fb040c014406783c215cc02e80a5010601bc0f183c9007e532403e86ff016d017e02f86950b9e17440f1828500ce54dc08b810b0a320e6c0e2820300ba148408381ac80cf0a140f1805f0ba203cc01f8695014a017407e897b0416080c36c81b680bf15cc0f081e3270a055a01fc06700be174403f81e3007e3eaa03fc05d00af35a40de805680cf017c2e88133056648bca9c80d7203d017e2e881e300a301447db405783c2081a028d2591dfe48ec2b9805d079101064c1934a80472bec58082e920b202d486f84a72465004600380098112021402e83ca800f004404480850156029c00481df03920104239802301fa049c1428031015a11d402e846b00a20564038812901be0484471836b000d014605c805120b22c8c08880a3028d014605c805111ae2c8c02f863f00ae06e47f6405f818642da02bc633049618fc0db90b480a3463493a824b2151008e02e81df00ce03d4053810300ae022403f808500f2008c03d82fa809b2bec5808af905d241644ce9232804711d423580530156020c463802302ba050c095828d01362bec5808af905d2027482c818080830024008804100ba023400cc089014e02ac07e8127050a18cc0d680188083010408140098022022401c807f014e058400480510206043c69a84dd02a20174029846b0656073402681450156024c28f835700bd0516b5980bf0d91043e02e80ab014e00240288103011201fc2398039010a019c19581cd03b2214c078852d093a014c23a804d02be02fc1c985e30172147c0498a4302c60952049cafb05d2257a033c0a70206022404281511226057426a80ab08d6017e09582fa80a30224053832d074e2ce40a8807b138d002602885190936134c00480ab014e03f40418145011200e41f2805f029a1b14575970c80bf029c0a280ec8013021405580510a5614a428c80a7020620ec04184d3093a14b40538103010a01fc0118139028a0224239803900ba014c1f2847500121ddc02f804d0402099c0e1884b0125017eb07839305a6065c10280668013008c05380092ce225bc087405182720514044807f0072021405580a709c6017c02e846b00a2059401180bd02b6231c095806f074e057e57c8afb133a057a0b2c089007204e405380ab09c6017c028846b028a057409583a705f5043e1a5810f2ccd058600880a70112060c01c80010119043e09a9343021d02360088089014e040c0b18afb244e494482c899d15f20234580401180a607940088089014e17e401685d302c248bc8f88705244d058604480110bf2174c01685cf014e04ec09c81d103ca07740f1803902c2058c0b28705000246920b2c001239d058e08182e882c347148c191ff228e436492a92591ae64b5c0d1415f8d920ba44ae923882a7174c0298042829b0b4439b4149a2060b941739118828f267417b414384f21812049c1c9038625bc0498658827b02ac021802d135104ee021802d12c504b626e80ec812702e404992b6823b0ae446b8ca4808b177408e4007808a001a00fc01f000d01860308006806f00dc003412b849a001a01ac035000d04a61838006824f0dfc00341239152001a08cc1f7000d045e0e98006821b088c003410b8382001a083c12b000d0416ae38006818f031c0034103827a001a080c8d9000d03fe1db800681fb248c00340fb913e001a07cc619000d03ce2f5800681cb562400340e390a2001a070d747000d037e5bf800681a72c3400340d195b6001a067d579000d0316adb8006817f1dfc00340af9086001a056c50d000d02ae2a980068153157c00340a789f2001a052c555000d028627e8006813f1d8c00340978ee6001a04ac771000d02463b58006811b124c00340878912001a041c56d000d02062b5800680f715a400340778aca001a03ac563000d01c62a0800680df14fc003406d8a7a001a031c063236e4bc47bb406384423bec7b9405d890a001a02cc901000d))) (q (ReplayFast.packedGroup 6 0x490a004c12900020bea003cd6900121074007805325be04a40168043004e078c0ee81d1007609940b889590f4e0004123812900a62c04003804f003a01dc0da400f801e13ac00480890002091c094807900a602c402e805b0132023c40992bf248600bc00a8587160a001c2a68748802b00b40138e70801f03140048089002a0c4c007401580da0224a318517001200041238129002a11cc3ab8022802b022403694630012000412381290029003e036808928c6002400082470252003c00ac09900fd003e036808928c600240948015064a003a00ac0010012091c044806d0a6a04a403c805302a203d457d8b01013222dc24c84ab1056206482c808e801f00040298179009900260538011020a0f4c4264001801e0cb400a80530002024406980370d9202341b4805d0c6606b495040018032268c0048019001e0cb400a80010142014c04083a7003e072402e8633035a0012004c05d004a0004004822d0142014c0168019001e0cb400a8085035a0f240028141018200d403240259346006600780150012014c40d86f30032017400e40198032000200ec633035a08fa00cc0812b95003e196800f00020284004805301c60064360871f00de02541b683a3069a009407180d10b5a0e9c142801c804b3ad405281a4803b01bc38f80a500ba18c40da86010af601ac2994019812a0cb407180d10b5a0e9c0299291050a017431840158012006a007c00900360e24029800f012a5634b2b805d015d003e02e805300020284adc8633035a00140a580812d49000609180870002017400a40018002078c007401580a60024105801b002a006431980a302220ae482c81ad24e500661428000802b003c00a84750012006c000803328c6032200ac00f0012006c0008033065a006400a83130062030c85d4019a8c6003a00ac03d019a0322009d0590025000602e80150012003c19683a70e96024400d96db01720da4a8a86f30002166c012841d26f10056004832d074e1d2c04a801b00a60054001952300320ae40d690248033002419683a70e96024404a801b011606e417f827d04f6533409740158112003e0158019001e0c8ca92801d02ae04540aa400f807e021c00c800f001235940008014807f003c00c858a8057006400780090096010403a807b00ba021c23580511aca00fc481815503e62204039802b026d01060438019074e00fe007801906460004031401f870e0c341a095748033021c05280fd0012003c00c8d65003e020c1ce815702aa039c44080732d9a04dc2bf85730fb21b1c076401f8012029407e800f08e601ec056801f02aa0114b66401f801e029407e80090652238436482968033002402e800f0096006403d83ad0792031c0ab83231d020a5a00cc05d001e012c05280090232020c1ce8157079a507c11680ec801f014c00c801f0646003c01585d5010e010a007c00f007d007e007801f007f014c043803f0085007e007805d010e007a00cc053010e00b2007c41502a5002602980a70012021c01c810b027a04ec02184d500be0cb400c800f03ba017400fc001023d00660048053010e0cb4053813d0a5a146409d802d004e016402e856f003203fc28a4019814e00240298087027a0cb4024813b09aa010c02f810b299200e400c800101ed0066067810b0119002600f801107a60174053800900e203941b58129026a3af409c8087007201044a94009803e002404480388013007c00c800900220f4c05380870002060a00cc01f00220f4c02e80090031007e196801e811b08bc35b861c803f025c00f806d0126041200fc0a702ae05540928097017a057402c80872c56023400f4097814e05540ab810b00ba1b240438785025a012a049c05d014e055c0aa8125017a057402c8087011b58ac025807b26c1022e0518b1c810b35bc6cd86ee80cf001c1234065874e0724268961280a301440328ecd02663a6a032c22125e23a5a028cd511a9a3bec6a2401781020142002c005002e0194114808125260364934406580ca00141018081043d0196002801701ae54e480e82b3204a017410e4017800a005c1018065045254e40f0886480cb001400b8229040601740de8206802f02047e24005802e054c1dd821900ce00140328f4b08ea05b47974067800a019497884752235005e02e801700ce3b8475185a907a9019e00b800508d6019c1d688c101c24dd493980850b264a3a033c053002e011c91f401780ce3e5c00b8fc100ba0eb2042c05d11021e140a74017802e1c1c7d84017802e02142618d57000a0432042c05d1181019e0338221010a4a6c8128475019642aa042c05d002d01ae3c3849e802f005c05388c080cf179410b80812491019603b80a9282611ac9db890280b7109ca314051a49e49c477f8fce808f174c0214015802a011a027c1af039e49a492482a12505009e2e78042802b009c1598014804f3dd41548f78803f01ac059927b25e248f2005c01f001638fc06c8f9e80173efc77f92428007020400140078036015a001c0030016009c04b809512f6010cabe86330c1211d423982851346114405d9337000e01a40f581ef029e0b0c1ca8224800f002c0138097012a18cc142897b08ea11cc22889a3266e0f4c021829307da005c003858a8007002c0138097012a25ec3198609000601ec02d82850175002e0138097012a) (q (ReplayFast.packedGroup 4 0x1ec08d4005810e00040099059143600e402e8ae915f20df400285510db61d2444b889911361e2c3c687b1000e0c0c4df8609003e008407c86af05d21c3a003ca1b0012035406e88610226001c00682e91f5d001602e8af920b2003c582826d01b609d408092df0cbe0e440748b0300063a8400d860b000a05c48154001800209cc00e8013010e003e82c8a1b160a002405f805d1606003c305853b05ea578a00ec08720b208ca000ca1700022b2200cc01d0002004400c402186f20ddc074401f80a600a200ec053034d006e02980208033014c580401780a61dda00ac0532599004e000805480230004081400f82062be2006c0530275002e000800c8013028400580530012020400a40098142002c029804700ba4dd40168009002e0004053806680170024050800a80130504004400b814e000402981030162020402e809924862304040805d00ee0004081805300160a4c39180290009001e044800f07a60044189800900ba001c03493b30036000412380030002014c58080b10572004c9398057013e01f2007c053001e00b4007800903ca074400084e5003613941238311057208340a48ae8801f001c004805d000600040299463006a003c030804c801f0004029807c80130204003c08700ba001c004805b0252000402980b10132) (ReplayFast.packedGroup 2 0x100220152000c0190002001400582471436002402e8af9010e416415c800700de04040628b0500060e14b1d823111321abc3c680f9004209d41814007a0b22be450d80091606182c00380c5002e000c00a801b24e5001e50d80090132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41318 : (runProg 6 (evenMask 217) (s41318,get4 s41318 0) p41318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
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
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h60 h64 h79 h80 h84 h103 h104 h106 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u16 (R u15 (R u8 Z779 8) 15) 16)
  have u12 := (R u16 (R u15 (R u8 Z782 8) 15) 16)
  have u32 := (R u16 (R u15 (R u8 Z785 8) 15) 16)
  have u48 := (R u16 (R u15 (R u8 Z786 8) 15) 16)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s41318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,Z6982,(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),(R Z4707 u48 48),Z7699,(R u93 Z1082 93)⟩,⟨Z1834,(R Z5591 u106 106),Z1834,Z1834⟩,⟨(R u113 Z2713 113),Z6268,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z176,Z3868,Z7121,Z176⟩,⟨(R u84 Z1234 84),(R Z5017 u12 12),Z7825,(R u84 Z1234 84)⟩,⟨(R u103 Z2029 103),(R Z5700 u48 48),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u104 Z2874 104),Z6514,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z496,Z4314,(R Z7342 u64 64),Z496⟩,⟨Z1396,(R (R Z5144 u14 14) u32 32),Z1396,Z1396⟩,⟨(R (R Z2291 u106 106) u124 124),Z5813,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u60 Z3060 60),(R Z6700 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4520 u32 32),(R Z7596 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5469,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2513 113),Z6064,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3318,Z6827,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R Z7008 u64 64),(R u65 Z32 65)⟩,⟨Z1124,(R (R (R Z4914 u12 12) u14 14) u106 106),Z7730,Z1124⟩,⟨(R u104 Z1856 104),(R Z5612 u48 48),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2774,Z6376,Z2774,Z2774⟩⟩,⟨⟨Z257,(R (R Z4051 u12 12) u14 14),Z7140,Z257⟩,⟨Z1304,(R Z5045 u12 12),(R Z7847 u64 64),Z1304⟩,⟨Z2138,(R Z5723 u32 32),Z2138,Z2138⟩,⟨(R u113 Z2921 113),Z6550,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z542,Z4362,Z7395,Z542⟩,⟨(R u84 Z1444 84),(R (R (R Z5173 u14 14) u48 48) u106 106),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2318 109),(R Z5864 u48 48),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6734,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4551 u32 32),(R Z7631 u64 64),(R Z957 u20 20)⟩,⟨Z1654,Z5505,Z1654,Z1654⟩,⟨(R u49 Z2531 49),(R Z6100 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3410,Z6849,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,Z7055,(R u65 Z66 65)⟩,⟨Z1148,(R (R Z4968 u12 12) u32 32),Z7756,Z1148⟩,⟨Z1930,Z5642,Z1930,Z1930⟩,⟨Z2805,Z6416,Z2805,Z2805⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),(R Z4106 u12 12),(R Z7166 u64 64),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1336,(R (R Z5097 u14 14) u48 48),Z1336,Z1336⟩,⟨Z2212,(R Z5752 u32 32),Z2212,Z2212⟩,⟨Z2979,Z6590,Z2979,Z2979⟩⟩,⟨⟨Z600,Z4418,Z7524,Z600⟩,⟨(R u93 Z1485 93),Z5422,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),Z5986,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3208,Z6759,Z3208,Z3208⟩⟩,⟨⟨(R u84 Z1017 84),Z4587,Z7650,(R u84 Z1017 84)⟩,⟨Z1733,(R Z5533 u32 32),Z1733,Z1733⟩,⟨(R u49 Z2579 49),Z6144,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3500,Z6875,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,Z7098,(R u1 Z104 1)⟩,⟨Z1195,(R (R Z4997 u12 12) u48 48),Z7785,Z1195⟩,⟨(R u104 Z1964 104),Z5666,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2835,Z6466,Z2835,Z2835⟩⟩,⟨⟨Z406,(R Z4154 u14 14),Z7273,Z406⟩,⟨Z1360,(R Z5121 u14 14),Z1360,Z1360⟩,⟨Z2237,(R Z5782 u48 48),Z2237,Z2237⟩,⟨Z3037,Z6656,Z3037,Z3037⟩⟩,⟨⟨Z715,Z4474,(R Z7560 u64 64),Z715⟩,⟨(R u29 Z1505 29),Z5444,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2467,Z6022,Z2467,Z2467⟩,⟨Z3292,(R Z6805 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u84 Z1033 84),(R Z4658 u106 106),Z7676,(R u84 Z1033 84)⟩,⟨Z1799,Z5555,Z1799,Z1799⟩,⟨(R u113 Z2617 113),Z6196,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3564,Z6947,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,Z6987,(R u65 Z20 65)⟩,⟨Z1095,Z4716,Z7713,Z1095⟩,⟨(R Z1844 u40 40),Z5596,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2734,Z6280,Z2734,Z2734⟩⟩,⟨⟨(R u84 Z187 84),Z3876,Z7125,(R u84 Z187 84)⟩,⟨Z1242,(R Z5023 u12 12),Z7830,Z1242⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5707,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2879,Z6524,Z2879,Z2879⟩⟩,⟨⟨(R Z507 u106 106),Z4319,Z7355,(R Z507 u106 106)⟩,⟨Z1406,(R (R Z5150 u14 14) u106 106),Z1406,Z1406⟩,⟨(R u45 Z2297 45),(R (R Z5843 u48 48) u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3067 60),(R Z6710 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z901,(R Z4530 u32 32),Z7601,Z901⟩,⟨(R u93 Z1581 93),(R Z5476 u48 48),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),Z6076,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3328,Z6832,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,Z7020,(R u1 Z37 1)⟩,⟨Z1133,(R (R Z4919 u12 12) u14 14),Z7735,Z1133⟩,⟨Z1860,(R Z5618 u106 106),Z1860,Z1860⟩,⟨Z2778,Z6386,Z2778,Z2778⟩⟩,⟨⟨Z283,(R Z4070 u12 12),Z7152,Z283⟩,⟨Z1315,(R (R Z5050 u12 12) u48 48),(R Z7851 u64 64),Z1315⟩,⟨Z2157,(R (R Z5734 u32 32) u106 106),Z2157,Z2157⟩,⟨(R u113 Z2934 113),Z6560,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z554,Z4370,Z7502,Z554⟩,⟨Z1451,(R (R Z5178 u14 14) u48 48),Z1451,Z1451⟩,⟨(R u109 Z2322 109),Z5935,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3179 u64 64),Z6738,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z962,(R Z4563 u106 106),Z7637,Z962⟩,⟨(R Z1658 u80 80),(R Z5514 u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2551 113),Z6114,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3427,Z6853,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,Z7059,(R u65 Z70 65)⟩,⟨Z1161,(R Z4973 u12 12),(R Z7762 u64 64),Z1161⟩,⟨(R Z1946 u40 40),Z5648,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u103 Z2816 103),Z6434,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4120 u12 12),(R Z7171 u64 64),(R (R Z347 u72 72) u79 79)⟩,⟨Z1347,(R (R Z5104 u14 14) u32 32),Z1347,Z1347⟩,⟨Z2220,Z5757,Z2220,Z2220⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z6598 u64 64),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z607,(R Z4442 u106 106),Z7533,Z607⟩,⟨(R u93 Z1489 93),Z5427,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2381 u106 106),Z5994,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨(R Z3234 u64 64),Z6770,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4602 u48 48),Z7655,(R u84 Z1021 84)⟩,⟨(R Z1759 u106 106),(R Z5538 u32 32),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2589 49),Z6152,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3527,Z6879,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3827,(R Z7106 u64 64),(R u65 Z118 65)⟩,⟨Z1199,(R (R Z5002 u12 12) u32 32),(R Z7790 u64 64),Z1199⟩,⟨Z1975,Z5671,Z1975,Z1975⟩,⟨Z2847,Z6474,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4164 u14 14) u106 106),Z7308,(R u65 Z440 65)⟩,⟨Z1370,(R (R Z5127 u14 14) u32 32),Z1370,Z1370⟩,⟨Z2241,(R Z5796 u106 106),Z2241,Z2241⟩,⟨Z3043,(R Z6672 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R Z721 u80 80),(R Z4495 u48 48),Z7569,(R Z721 u80 80)⟩,⟨(R u93 Z1528 93),Z5452,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u104 Z2475 104),Z6030,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3299,Z6809,Z3299,Z3299⟩⟩,⟨⟨(R u84 Z1037 84),(R Z4675 u48 48),(R Z7684 u64 64),(R u84 Z1037 84)⟩,⟨(R u103 Z1810 103),(R Z5570 u106 106),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u60 Z2645 60),Z6214,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3575,Z6956,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,Z6994,(R u65 Z24 65)⟩,⟨Z1108,Z4731,(R Z7717 u64 64),Z1108⟩,⟨Z1848,(R (R Z5601 u32 32) u106 106),Z1848,Z1848⟩,⟨Z2754,Z6352,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z221 65),Z3880,Z7130,(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R Z5028 u12 12),Z7835,(R u29 Z1255 29)⟩,⟨(R u104 Z2068 104),(R (R Z5712 u32 32) u48 48),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u104 Z2883 104),Z6534,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R Z511 u106 106),Z4334,Z7367,(R Z511 u106 106)⟩,⟨Z1410,(R Z5155 u14 14),Z1410,Z1410⟩,⟨(R u45 Z2304 45),(R Z5849 u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6720,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4535 u32 32) u48 48),Z7614,(R Z907 u20 20)⟩,⟨(R u93 Z1594 93),(R Z5492 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,Z6084,Z2522,Z2522⟩,⟨Z3352,Z6839,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,Z7028,(R u1 Z42 1)⟩,⟨Z1139,(R Z4956 u12 12),(R Z7740 u64 64),Z1139⟩,⟨Z1864,Z5624,Z1864,Z1864⟩,⟨Z2783,Z6396,Z2783,Z2783⟩⟩,⟨⟨Z293,(R (R Z4079 u12 12) u32 32),Z7156,Z293⟩,⟨Z1323,(R Z5088 u14 14),Z1323,Z1323⟩,⟨Z2161,(R Z5739 u32 32),Z2161,Z2161⟩,⟨(R u60 Z2950 60),Z6574,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4379 u32 32),Z7507,(R Z561 u79 79)⟩,⟨(R u29 Z1468 29),(R (R Z5183 u14 14) u48 48),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),Z5966,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3183,Z6744,Z3183,Z3183⟩⟩,⟨⟨(R u84 Z970 84),(R Z4571 u48 48),Z7641,(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5521 u32 32),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),Z6122,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3465,Z6864,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,Z7085,(R u1 Z89 1)⟩,⟨Z1171,(R Z4978 u12 12),Z7776,Z1171⟩,⟨(R Z1950 u40 40),(R Z5654 u32 32),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u103 Z2821 103),(R Z6446 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z4134 u14 14),Z7233,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1352,(R Z5109 u14 14),Z1352,Z1352⟩,⟨Z2225,(R Z5770 u106 106),Z2225,Z2225⟩,⟨Z2999,Z6634,Z2999,Z2999⟩⟩,⟨⟨(R Z614 u80 80),(R Z4451 u48 48),(R Z7538 u64 64),(R Z614 u80 80)⟩,⟨(R u93 Z1493 93),Z5433,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6006,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3244,Z6793,Z3244,Z3244⟩⟩,⟨⟨(R u84 Z1025 84),Z4608,(R Z7659 u64 64),(R u84 Z1025 84)⟩,⟨(R Z1763 u106 106),Z5545,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2603 113),Z6162,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3536,Z6890,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3837,Z7112,(R u65 Z128 65)⟩,⟨Z1205,(R (R (R Z5007 u12 12) u32 32) u48 48),(R Z7796 u64 64),Z1205⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5678,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6486,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4172 u14 14) u48 48),Z7320,(R u65 Z452 65)⟩,⟨Z1382,(R (R Z5133 u14 14) u48 48),Z1382,Z1382⟩,⟨(R u60 Z2250 60),(R Z5801 u106 106),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3047 u124 124),Z6680,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 (R u15 Z733 15) 16),Z4510,(R Z7577 u64 64),(R u16 (R u15 Z733 15) 16)⟩,⟨(R u93 Z1532 93),(R Z5458 u32 32),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2505 49),Z6048,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3306,Z6818,Z3306,Z3306⟩⟩,⟨⟨(R u84 Z1041 84),Z4691,Z7688,(R u84 Z1041 84)⟩,⟨Z1820,Z5575,Z1820,Z1820⟩,⟨(R u84 Z2664 84),(R Z6232 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3585,Z6972,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3656,Z7002,(R u65 Z28 65)⟩,⟨Z1117,(R (R Z4909 u12 12) u14 14),Z7724,Z1117⟩,⟨Z1852,(R Z5606 u32 32),Z1852,Z1852⟩,⟨Z2768,Z6362,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),Z3884,Z7135,(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),(R (R Z5040 u12 12) u106 106),(R Z7842 u64 64),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),(R (R Z5718 u32 32) u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2888,Z6544,Z2888,Z2888⟩⟩,⟨⟨(R u15 Z530 15),(R Z4351 u48 48),Z7381,(R u15 Z530 15)⟩,⟨(R u60 Z1417 60),(R (R Z5160 u14 14) u48 48),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2314 109),(R Z5856 u48 48),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6729,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4540 u32 32),Z7625,(R u84 Z923 84)⟩,⟨Z1645,Z5497,Z1645,Z1645⟩,⟨(R u49 Z2526 49),Z6092,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3392,Z6844,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R Z7035 u64 64),(R u65 Z62 65)⟩,⟨Z1144,(R Z4962 u12 12),Z7751,Z1144⟩,⟨(R u109 Z1906 109),(R Z5636 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,Z6408,Z2787,Z2787⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4095 u12 12) u106 106),Z7160,(R Z297 u72 72)⟩,⟨Z1331,(R Z5092 u14 14),Z1331,Z1331⟩,⟨Z2198,(R (R Z5745 u32 32) u48 48),Z2198,Z2198⟩,⟨(R u60 Z2960 60),Z6582,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z593,(R Z4404 u48 48),(R Z7511 u64 64),Z593⟩,⟨(R u29 Z1474 29),Z5418,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2335 45),Z5978,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3199,Z6750,Z3199,Z3199⟩⟩,⟨⟨Z980,Z4582,Z7646,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5527 u48 48),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,Z6132,Z2574,Z2574⟩,⟨Z3493,(R Z6868 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R Z7094 u64 64),(R u1 Z100 1)⟩,⟨Z1179,(R Z4987 u12 12),Z7780,Z1179⟩,⟨Z1960,(R Z5659 u32 32),Z1960,Z1960⟩,⟨(R u103 Z2829 103),Z6454,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4147 u14 14) u32 32),Z7258,(R u8 Z365 8)⟩,⟨Z1356,(R Z5114 u14 14),Z1356,Z1356⟩,⟨Z2232,Z5777,Z2232,Z2232⟩,⟨(R u60 Z3005 60),Z6648,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4466,Z7549,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1497 93),Z5439,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6014,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3259,Z6797,Z3259,Z3259⟩⟩,⟨⟨(R u84 Z1029 84),Z4619,Z7670,(R u84 Z1029 84)⟩,⟨(R Z1788 u39 39),Z5550,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2613 113),Z6184,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3546,Z6896,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z7116,Z141⟩,⟨(R u84 Z1228 84),(R Z5012 u12 12),Z7821,(R u84 Z1228 84)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z5693 u48 48),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2868,Z6496,Z2868,Z2868⟩⟩,⟨⟨(R Z483 u12 12),(R Z4183 u14 14),Z7334,(R Z483 u12 12)⟩,⟨Z1391,(R (R Z5139 u14 14) u32 32),Z1391,Z1391⟩,⟨Z2275,(R Z5807 u48 48),Z2275,Z2275⟩,⟨Z3051,Z6692,Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4515 u32 32),Z7588,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1536 93),(R Z5463 u32 32),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2509 113),Z6056,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3313 u124 124),Z6823,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4702 u48 48),Z7694,(R u29 Z1056 29)⟩,⟨Z1827,Z5582,Z1827,Z1827⟩,⟨(R Z2675 u124 124),Z6252,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3595,Z6977,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,Z6983,(R u1 Z5 1)⟩,⟨(R u93 Z1083 93),(R Z4708 u48 48),Z7702,(R u93 Z1083 93)⟩,⟨Z1838,Z5592,Z1838,Z1838⟩,⟨(R u113 Z2714 113),Z6270,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3873,Z7122,(R u84 Z177 84)⟩,⟨Z1236,(R Z5019 u12 12),(R Z7826 u64 64),Z1236⟩,⟨(R u104 (R u103 Z2057 103) 104),(R Z5701 u48 48),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u104 Z2876 104),Z6516,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z497,Z4315,Z7346,Z497⟩,⟨Z1401,(R (R Z5146 u14 14) u32 32),Z1401,Z1401⟩,⟨(R (R Z2292 u106 106) u124 124),Z5816,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u60 Z3061 60),Z6704,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4526 u32 32) u106 106),Z7598,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),Z5471,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),Z6066,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3319,(R Z6828 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,Z7016,(R u65 Z34 65)⟩,⟨Z1127,(R (R Z4915 u12 12) u14 14),(R Z7731 u64 64),Z1127⟩,⟨(R u104 Z1857 104),Z5613,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2775,Z6380,Z2775,Z2775⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4052 u12 12) u14 14),Z7142,(R u8 Z263 8)⟩,⟨Z1307,(R Z5046 u12 12),(R Z7848 u64 64),Z1307⟩,⟨Z2150,(R Z5724 u32 32),Z2150,Z2150⟩,⟨(R u113 Z2927 113),Z6552,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z546,Z4363,Z7489,Z546⟩,⟨Z1445,(R (R Z5174 u14 14) u106 106),Z1445,Z1445⟩,⟨(R u109 Z2319 109),(R Z5865 u48 48),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6735,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4552 u32 32),Z7633,(R Z958 u20 20)⟩,⟨(R Z1655 u80 80),Z5508,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),Z6102,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3413,Z6850,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,Z7056,(R u65 Z67 65)⟩,⟨Z1154,(R Z4969 u12 12),(R Z7758 u64 64),Z1154⟩,⟨Z1931,(R Z5643 u48 48),Z1931,Z1931⟩,⟨(R Z2810 u39 39),Z6424,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),(R Z4113 u12 12),Z7167,(R u15 (R u8 Z308 8) 15)⟩,⟨Z1341,(R Z5098 u14 14),Z1341,Z1341⟩,⟨Z2217,(R Z5754 u106 106),Z2217,Z2217⟩,⟨Z2990,Z6592,Z2990,Z2990⟩⟩,⟨⟨Z601,(R Z4426 u32 32),Z7528,Z601⟩,⟨(R u93 Z1486 93),(R Z5424 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2363 109),Z5988,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3209,Z6760,Z3209,Z3209⟩⟩,⟨⟨(R u84 Z1018 84),Z4588,(R Z7651 u64 64),(R u84 Z1018 84)⟩,⟨Z1735,(R (R Z5535 u32 32) u106 106),Z1735,Z1735⟩,⟨(R u49 Z2586 49),Z6146,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3503,Z6876,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3824,Z7100,(R u65 Z115 65)⟩,⟨Z1196,(R Z4998 u12 12),(R Z7786 u64 64),Z1196⟩,⟨(R u104 Z1965 104),(R Z5667 u48 48),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2840,Z6468,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z408 1),(R Z4155 u14 14),Z7284,(R u1 Z408 1)⟩,⟨Z1362,(R (R Z5122 u14 14) u48 48),Z1362,Z1362⟩,⟨Z2238,Z5784,Z2238,Z2238⟩,⟨Z3038,Z6660,Z3038,Z3038⟩⟩,⟨⟨(R Z718 u80 80),Z4476,(R Z7565 u64 64),(R Z718 u80 80)⟩,⟨(R u29 Z1507 29),Z5445,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u104 Z2469 104),Z6024,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3293,Z6806,Z3293,Z3293⟩⟩,⟨⟨(R u84 Z1034 84),(R Z4666 u106 106),Z7679,(R u84 Z1034 84)⟩,⟨Z1800,Z5557,Z1800,Z1800⟩,⟨Z2626,Z6200,Z2626,Z2626⟩,⟨Z3566,Z6948,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,Z6989,(R u65 Z21 65)⟩,⟨Z1096,Z4718,Z7714,Z1096⟩,⟨(R u104 Z1845 104),Z5597,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2748,Z6284,Z2748,Z2748⟩⟩,⟨⟨(R Z189 u72 72),Z3877,Z7126,(R Z189 u72 72)⟩,⟨(R u84 Z1245 84),(R (R Z5024 u12 12) u48 48),(R Z7831 u64 64),(R u84 Z1245 84)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z5708 u32 32),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u104 Z2880 104),Z6528,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R Z508 u106 106),Z4322,Z7360,(R Z508 u106 106)⟩,⟨Z1407,(R Z5151 u14 14),Z1407,Z1407⟩,⟨(R u45 Z2298 45),(R (R Z5845 u48 48) u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3068 60),(R Z6712 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4531 u32 32),(R Z7604 u64 64),(R Z904 u20 20)⟩,⟨(R u93 Z1583 93),Z5480,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2518 113),Z6078,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3333,Z6835,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,Z7022,(R u1 Z38 1)⟩,⟨Z1134,(R (R Z4920 u12 12) u14 14),Z7736,Z1134⟩,⟨(R u104 Z1861 104),(R Z5620 u48 48),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2780,Z6388,Z2780,Z2780⟩⟩,⟨⟨Z290,(R Z4074 u12 12),Z7153,Z290⟩,⟨Z1316,(R Z5052 u12 12),(R Z7852 u64 64),Z1316⟩,⟨Z2158,(R (R Z5736 u32 32) u106 106),Z2158,Z2158⟩,⟨(R u113 Z2939 113),Z6564,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z558,Z4374,Z7503,Z558⟩,⟨(R u84 Z1453 84),(R Z5179 u14 14),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2323 109),Z5954,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3180 u64 64),Z6739,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u84 Z967 84),Z4567,Z7638,(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5516 u48 48),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z6116,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3460,Z6854,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,Z7066,(R u65 Z71 65)⟩,⟨Z1167,(R (R Z4974 u12 12) u48 48),(R Z7765 u64 64),Z1167⟩,⟨(R Z1947 u40 40),Z5649,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2818,Z6436,Z2818,Z2818⟩⟩,⟨⟨(R u8 Z354 8),(R Z4130 u14 14),(R Z7172 u64 64),(R u8 Z354 8)⟩,⟨Z1348,(R Z5105 u14 14),Z1348,Z1348⟩,⟨Z2221,Z5759,Z2221,Z2221⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6600 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z611,(R Z4444 u106 106),Z7534,Z611⟩,⟨(R u93 Z1490 93),Z5429,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,Z5996,Z2382,Z2382⟩,⟨(R Z3235 u64 64),Z6774,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z1022 84),(R Z4603 u48 48),Z7656,(R u84 Z1022 84)⟩,⟨(R Z1760 u106 106),(R Z5541 u32 32),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2590 49),Z6154,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3528,Z6881,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3829,Z7107,(R u65 Z125 65)⟩,⟨Z1200,(R (R Z5003 u12 12) u32 32),(R Z7793 u64 64),Z1200⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5673 u106 106),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2853,Z6478,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z441 65),(R Z4167 u14 14),Z7311,(R u65 Z441 65)⟩,⟨Z1374,(R Z5128 u14 14),Z1374,Z1374⟩,⟨Z2242,(R (R Z5797 u48 48) u106 106),Z2242,Z2242⟩,⟨Z3044,Z6674,Z3044,Z3044⟩⟩,⟨⟨Z722,(R Z4496 u48 48),Z7571,Z722⟩,⟨(R u93 Z1529 93),(R Z5454 u32 32),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u104 Z2478 104),Z6034,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3300,Z6811,Z3300,Z3300⟩⟩,⟨⟨(R u84 Z1038 84),Z4678,Z7685,(R u84 Z1038 84)⟩,⟨Z1811,(R Z5571 u106 106),Z1811,Z1811⟩,⟨(R Z2651 u20 20),Z6222,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3577,Z6964,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,Z6995,(R u65 Z25 65)⟩,⟨Z1111,Z4732,Z7720,Z1111⟩,⟨(R u104 Z1849 104),(R Z5602 u32 32),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2757,Z6354,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z226 65),Z3881,Z7131,(R u65 Z226 65)⟩,⟨(R u29 Z1260 29),(R (R Z5036 u12 12) u106 106),(R Z7836 u64 64),(R u29 Z1260 29)⟩,⟨(R u104 Z2070 104),(R Z5713 u32 32),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2884,Z6535,Z2884,Z2884⟩⟩,⟨⟨Z512,Z4336,(R Z7369 u64 64),Z512⟩,⟨Z1411,(R Z5156 u14 14),Z1411,Z1411⟩,⟨(R u45 Z2306 45),(R Z5852 u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6724,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4536 u32 32) u48 48),Z7615,(R u84 Z920 84)⟩,⟨(R Z1604 u79 79),(R Z5493 u106 106),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2523 49),Z6086,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3357,Z6841,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,Z7029,(R u1 Z43 1)⟩,⟨Z1140,(R (R Z4959 u12 12) u106 106),Z7748,Z1140⟩,⟨Z1868,(R Z5632 u106 106),Z1868,Z1868⟩,⟨Z2784,(R Z6400 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4080 u12 12) u32 32),(R Z7157 u64 64),(R Z294 u72 72)⟩,⟨Z1327,(R Z5089 u14 14),Z1327,Z1327⟩,⟨Z2162,(R Z5741 u32 32),Z2162,Z2162⟩,⟨Z2952,Z6576,Z2952,Z2952⟩⟩,⟨⟨Z562,Z4384,Z7508,Z562⟩,⟨(R u29 Z1469 29),(R (R Z5185 u14 14) u48 48),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2328 109),Z5968,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3195,Z6745,Z3195,Z3195⟩⟩,⟨⟨(R u84 Z971 84),(R Z4572 u48 48),(R Z7642 u64 64),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5522,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),Z6128,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3488,Z6865,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,Z7086,(R u1 Z90 1)⟩,⟨Z1172,(R Z4979 u12 12),Z7777,Z1172⟩,⟨(R u104 Z1951 104),(R (R Z5656 u32 32) u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2822,(R Z6448 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u8 Z359 8),(R Z4136 u14 14),Z7235,(R u8 Z359 8)⟩,⟨Z1353,(R (R Z5110 u14 14) u48 48),Z1353,Z1353⟩,⟨Z2229,(R Z5772 u106 106),Z2229,Z2229⟩,⟨(R u60 Z3000 60),Z6636,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z615,(R Z4452 u48 48),Z7546,Z615⟩,⟨(R u93 Z1494 93),Z5434,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),Z6008,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3245,Z6794,Z3245,Z3245⟩⟩,⟨⟨(R u84 Z1026 84),Z4614,Z7667,(R u84 Z1026 84)⟩,⟨Z1765,(R Z5546 u48 48),Z1765,Z1765⟩,⟨(R u113 Z2604 113),Z6164,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3538,Z6891,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,Z7113,(R u65 Z129 65)⟩,⟨(R u8 Z1211 8),(R (R Z5008 u12 12) u32 32),Z7818,(R u8 Z1211 8)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5688 u48 48) u106 106),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6488,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z455,(R Z4174 u14 14),Z7323,Z455⟩,⟨Z1383,(R Z5134 u14 14),Z1383,Z1383⟩,⟨(R u60 Z2256 60),(R Z5802 u48 48),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3048 u124 124),Z6682,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u15 Z741 15),Z4512,Z7581,(R u15 Z741 15)⟩,⟨(R u93 Z1533 93),(R (R Z5459 u32 32) u48 48),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),Z6050,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3310,Z6819,Z3310,Z3310⟩⟩,⟨⟨Z1042,(R Z4694 u48 48),Z7690,Z1042⟩,⟨Z1821,(R Z5577 u48 48),Z1821,Z1821⟩,⟨(R u84 Z2667 84),Z6244,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3589,Z6973,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3671,Z7003,(R u65 Z29 65)⟩,⟨Z1118,(R (R (R Z4910 u12 12) u14 14) u32 32),Z7725,Z1118⟩,⟨Z1853,(R Z5607 u32 32),Z1853,Z1853⟩,⟨Z2769,Z6364,Z2769,Z2769⟩⟩,⟨⟨Z244,Z3885,(R Z7136 u64 64),Z244⟩,⟨(R u93 Z1292 93),(R (R Z5041 u12 12) u106 106),Z7844,(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R Z5719 u32 32),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,Z6546,Z2893,Z2893⟩⟩,⟨⟨(R u15 Z531 15),(R Z4352 u48 48),Z7383,(R u15 Z531 15)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),(R Z5161 u14 14),(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,⟨(R u109 Z2315 109),Z5858,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6730 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4546 u32 32),(R Z7626 u64 64),(R u84 Z924 84)⟩,⟨Z1647,(R Z5499 u48 48),Z1647,Z1647⟩,⟨(R u49 Z2528 49),Z6094,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3393,Z6845,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R Z7036 u64 64),(R u65 Z63 65)⟩,⟨Z1145,(R Z4964 u12 12),Z7752,Z1145⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5637 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2789,Z6410,Z2789,Z2789⟩⟩,⟨⟨Z298,(R (R Z4101 u12 12) u48 48),Z7161,Z298⟩,⟨Z1332,(R Z5093 u14 14),Z1332,Z1332⟩,⟨Z2199,(R (R Z5746 u32 32) u48 48),Z2199,Z2199⟩,⟨(R u60 Z2961 60),Z6584,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z594,Z4406,Z7515,Z594⟩,⟨(R u29 Z1477 29),Z5419,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),Z5980,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3205,Z6751,Z3205,Z3205⟩⟩,⟨⟨Z981,Z4583,Z7647,Z981⟩,⟨Z1712,Z5528,Z1712,Z1712⟩,⟨Z2575,Z6134,Z2575,Z2575⟩,⟨Z3495,Z6869,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,Z7095,(R u1 Z101 1)⟩,⟨Z1180,(R (R Z4991 u12 12) u32 32),(R Z7781 u64 64),Z1180⟩,⟨(R u104 Z1961 104),(R Z5661 u32 32),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u103 Z2830 103),Z6456,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R (R Z4148 u14 14) u32 32),Z7259,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1357,(R Z5117 u14 14),Z1357,Z1357⟩,⟨Z2234,Z5778,Z2234,Z2234⟩,⟨(R u60 Z3006 60),(R Z6650 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4468,Z7550,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),Z5441,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2420 109),Z6016,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3260,Z6799,Z3260,Z3260⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4651 u106 106),Z7671,(R u84 Z1030 84)⟩,⟨Z1789,(R Z5552 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2614 113),Z6186,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3547,Z6899,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3861,(R Z7117 u64 64),(R u8 Z154 8)⟩,⟨Z1229,(R (R Z5014 u12 12) u106 106),(R Z7822 u64 64),Z1229⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5694,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u104 Z2869 104),Z6500,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z486,(R Z4184 u14 14),Z7336,Z486⟩,⟨Z1393,(R (R (R Z5141 u14 14) u32 32) u106 106),Z1393,Z1393⟩,⟨Z2277,(R Z5809 u48 48),Z2277,Z2277⟩,⟨(R u60 Z3054 60),Z6694,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4516 u32 32),Z7590,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5466 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),Z6058,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3315 u124 124),Z6824,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4703 u48 48),Z7695,(R u93 Z1070 93)⟩,⟨Z1828,Z5586,Z1828,Z1828⟩,⟨Z2681,Z6254,Z2681,Z2681⟩,⟨Z3596,Z6979,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3639,Z6985,(R u1 Z18 1)⟩,⟨(R u93 Z1088 93),Z4714,(R Z7704 u64 64),(R u93 Z1088 93)⟩,⟨(R Z1839 u40 40),(R Z5593 u48 48),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2720 113),Z6272,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3874,Z7123,(R u84 Z181 84)⟩,⟨(R u84 Z1238 84),(R Z5020 u12 12),Z7828,(R u84 Z1238 84)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5703,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2877,Z6520,Z2877,Z2877⟩⟩,⟨⟨Z499,Z4316,Z7347,Z499⟩,⟨Z1402,(R (R Z5147 u14 14) u32 32),Z1402,Z1402⟩,⟨(R Z2293 u124 124),(R (R Z5838 u48 48) u106 106),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u60 Z3062 60),(R Z6706 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4527 u32 32) u106 106),Z7599,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5472,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2515 113),Z6068,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3320,Z6829,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3707,Z7017,Z35⟩,⟨Z1128,(R (R (R Z4916 u12 12) u14 14) u48 48),(R Z7732 u64 64),Z1128⟩,⟨Z1858,Z5615,Z1858,Z1858⟩,⟨Z2776,Z6382,Z2776,Z2776⟩⟩,⟨⟨Z281,(R Z4062 u12 12),Z7143,Z281⟩,⟨Z1309,(R (R Z5047 u12 12) u48 48),Z7849,Z1309⟩,⟨Z2151,(R (R Z5732 u32 32) u106 106),Z2151,Z2151⟩,⟨(R u113 Z2928 113),Z6554,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z547,Z4364,Z7494,Z547⟩,⟨(R u84 Z1447 84),(R (R Z5176 u14 14) u106 106),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2320 109),(R Z5868 u48 48),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6736,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z959 u20 20),Z4555,Z7634,(R Z959 u20 20)⟩,⟨(R Z1656 u80 80),(R Z5510 u32 32),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2549 113),Z6106,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3417,Z6851,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,Z7057,(R u65 Z68 65)⟩,⟨Z1155,(R Z4970 u12 12),Z7760,Z1155⟩,⟨Z1943,(R Z5645 u48 48),Z1943,Z1943⟩,⟨(R Z2813 u39 39),Z6428,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4114 u12 12),(R Z7169 u64 64),(R u103 Z342 103)⟩,⟨Z1343,(R Z5100 u14 14),Z1343,Z1343⟩,⟨Z2218,Z5755,Z2218,Z2218⟩,⟨(R (R Z2993 u106 106) u124 124),Z6594,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z605,(R Z4427 u32 32),(R Z7530 u64 64),Z605⟩,⟨(R u93 Z1487 93),Z5425,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2364 109),Z5990,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3211,Z6766,Z3211,Z3211⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4595 u106 106),Z7653,(R u84 Z1019 84)⟩,⟨Z1736,(R Z5536 u32 32),Z1736,Z1736⟩,⟨(R u49 Z2587 49),Z6148,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3505,(R Z6877 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,Z7102,(R u65 Z116 65)⟩,⟨Z1197,(R Z5000 u12 12),Z7788,Z1197⟩,⟨(R u104 Z1966 104),Z5668,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2841,Z6470,Z2841,Z2841⟩⟩,⟨⟨(R Z429 u13 13),(R Z4156 u14 14),Z7285,(R Z429 u13 13)⟩,⟨Z1368,(R Z5123 u14 14),Z1368,Z1368⟩,⟨Z2239,Z5785,Z2239,Z2239⟩,⟨Z3041,Z6664,Z3041,Z3041⟩⟩,⟨⟨(R Z719 u80 80),Z4492,Z7567,(R Z719 u80 80)⟩,⟨(R u29 Z1509 29),(R Z5449 u48 48),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u104 Z2472 104),(R Z6026 u64 64),(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3294,Z6807,Z3294,Z3294⟩⟩,⟨⟨(R u84 Z1035 84),(R Z4667 u106 106),Z7680,(R u84 Z1035 84)⟩,⟨(R u103 Z1808 103),(R (R Z5567 u48 48) u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2628,Z6208,Z2628,Z2628⟩,⟨Z3572,Z6950,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R Z6991 u64 64),(R u65 Z22 65)⟩,⟨Z1101,Z4719,Z7715,Z1101⟩,⟨Z1846,(R Z5598 u32 32),Z1846,Z1846⟩,⟨Z2749,Z6288,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z195 1),Z3878,(R Z7127 u64 64),(R u1 Z195 1)⟩,⟨(R Z1251 u72 72),(R Z5025 u12 12),(R Z7832 u64 64),(R Z1251 u72 72)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z5710 u32 32) u106 106),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2881,(R Z6530 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R Z509 u106 106),(R Z4326 u32 32),Z7363,(R Z509 u106 106)⟩,⟨Z1408,(R (R Z5152 u14 14) u48 48),Z1408,Z1408⟩,⟨(R u45 Z2299 45),(R (R Z5846 u48 48) u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3072 60),Z6713,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4532 u32 32),Z7612,(R Z905 u20 20)⟩,⟨(R u93 Z1590 93),(R (R Z5489 u48 48) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),Z6080,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3335,Z6836,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,Z7024,(R u1 Z39 1)⟩,⟨Z1135,(R Z4952 u12 12),Z7738,Z1135⟩,⟨(R u104 Z1862 104),Z5621,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2781,Z6390,Z2781,Z2781⟩⟩,⟨⟨Z291,(R (R Z4077 u12 12) u32 32),Z7154,Z291⟩,⟨Z1321,(R Z5053 u12 12),Z1321,Z1321⟩,⟨Z2159,(R (R Z5737 u32 32) u106 106),Z2159,Z2159⟩,⟨Z2942,(R Z6566 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z559 u79 79),Z4375,Z7505,(R Z559 u79 79)⟩,⟨(R u84 Z1456 84),(R Z5181 u14 14),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2324 109),Z5958,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3181 u64 64),Z6741,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u84 Z968 84),Z4568,Z7639,(R u84 Z968 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5519,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z6118,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3462,(R Z6855 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z87,Z3773,Z7083,Z87⟩,⟨Z1169,(R Z4975 u12 12),(R Z7767 u64 64),Z1169⟩,⟨(R Z1948 u40 40),Z5652,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u103 Z2819 103),Z6440,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R Z4131 u14 14),Z7203,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1349,(R Z5106 u14 14),Z1349,Z1349⟩,⟨Z2223,Z5760,Z2223,Z2223⟩,⟨(R Z2997 u106 106),Z6630,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z612 u80 80),Z4448,Z7536,(R Z612 u80 80)⟩,⟨(R u93 Z1491 93),Z5430,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2394 45),Z6002,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3237,Z6775,Z3237,Z3237⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4604 u48 48),Z7657,(R u84 Z1023 84)⟩,⟨Z1761,Z5542,Z1761,Z1761⟩,⟨(R u49 Z2591 49),Z6156,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3530,(R Z6882 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,Z7108,(R u65 Z126 65)⟩,⟨Z1201,(R (R (R Z5005 u12 12) u32 32) u106 106),Z7794,Z1201⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z5675 u48 48),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R Z2862 u64 64),Z6482,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4170 u14 14) u48 48),Z7313,(R u65 Z446 65)⟩,⟨Z1375,(R (R Z5131 u14 14) u106 106),Z1375,Z1375⟩,⟨Z2244,(R Z5798 u106 106),Z2244,Z2244⟩,⟨Z3045,Z6676,Z3045,Z3045⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4498,Z7575,(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1530 93),(R Z5455 u32 32),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2484 u80 80),Z6038,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3304,Z6815,Z3304,Z3304⟩⟩,⟨⟨(R u84 Z1039 84),Z4687,(R Z7686 u64 64),(R u84 Z1039 84)⟩,⟨Z1815,(R Z5572 u48 48),Z1815,Z1815⟩,⟨Z2660,Z6228,Z2660,Z2660⟩,⟨Z3578,Z6965,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3653,Z6998,(R u65 Z26 65)⟩,⟨Z1114,(R (R Z4906 u12 12) u14 14),Z7721,Z1114⟩,⟨(R u104 Z1850 104),(R (R Z5603 u32 32) u48 48),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2762,Z6356,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z227 65),Z3882,Z7132,(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z5037 u12 12) u48 48) u106 106),Z7840,(R u93 Z1281 93)⟩,⟨(R u104 (R Z2082 u72 72) 104),(R Z5715 u32 32),(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨(R u104 Z2885 104),Z6536,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4342 u106 106),Z7377,(R u15 Z524 15)⟩,⟨Z1412,(R (R Z5158 u14 14) u106 106),Z1412,Z1412⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5853 u48 48),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6726,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u84 Z921 84),(R Z4538 u32 32),Z7616,(R u84 Z921 84)⟩,⟨Z1639,(R Z5494 u48 48),Z1639,Z1639⟩,⟨(R u49 Z2524 49),Z6088,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,Z6842,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,(R Z7030 u64 64),(R u1 Z44 1)⟩,⟨Z1142,(R Z4960 u12 12),Z7749,Z1142⟩,⟨Z1871,(R (R Z5633 u48 48) u106 106),Z1871,Z1871⟩,⟨Z2785,Z6402,Z2785,Z2785⟩⟩,⟨⟨(R Z295 u72 72),(R Z4084 u12 12),Z7158,(R Z295 u72 72)⟩,⟨Z1329,(R Z5090 u14 14),Z1329,Z1329⟩,⟨Z2189,(R Z5742 u32 32),Z2189,Z2189⟩,⟨(R u60 Z2958 60),Z6578,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4402 u48 48),Z7509,(R Z563 u79 79)⟩,⟨(R u29 Z1470 29),(R (R Z5186 u14 14) u48 48),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,Z5974,Z2329,Z2329⟩,⟨Z3196,Z6746,Z3196,Z3196⟩⟩,⟨⟨(R u84 Z972 84),Z4574,Z7643,(R u84 Z972 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5523,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),Z6130,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3489,Z6866,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,Z7088,(R u1 Z91 1)⟩,⟨Z1173,(R Z4985 u12 12),Z7778,Z1173⟩,⟨(R u104 Z1954 104),(R Z5657 u32 32),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u103 Z2823 103),Z6450,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R Z4139 u14 14),Z7250,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1354,(R Z5111 u14 14),Z1354,Z1354⟩,⟨Z2230,(R Z5773 u106 106),Z2230,Z2230⟩,⟨(R u60 Z3003 60),Z6640,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4454,Z7547,(R Z616 u80 80)⟩,⟨(R u93 Z1495 93),(R Z5436 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6010,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3246,Z6795,Z3246,Z3246⟩⟩,⟨⟨(R u84 Z1027 84),Z4615,Z7668,(R u84 Z1027 84)⟩,⟨(R Z1786 u39 39),Z5547,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2605 113),(R Z6166 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3540,Z6894,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,Z7114,(R u65 Z130 65)⟩,⟨(R u8 Z1217 8),(R (R Z5010 u12 12) u32 32),Z7819,(R u8 Z1217 8)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5689 u106 106),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z6490 u64 64),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z459,(R Z4175 u14 14),Z7325,Z459⟩,⟨Z1388,(R Z5137 u14 14),Z1388,Z1388⟩,⟨(R (R Z2264 u12 12) u48 48),Z5803,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R Z3049 u124 124),(R Z6688 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u15 Z742 15),(R Z4513 u32 32),Z7586,(R u15 Z742 15)⟩,⟨(R u93 Z1534 93),(R Z5460 u32 32),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),Z6052,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3311 u124 124),Z6820,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4695 u48 48),Z7691,(R u29 Z1044 29)⟩,⟨Z1822,(R Z5579 u48 48),Z1822,Z1822⟩,⟨(R u84 Z2670 84),Z6246,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3591,Z6975,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3672,Z7004,(R u65 Z30 65)⟩,⟨Z1119,(R (R Z4911 u12 12) u14 14),(R Z7726 u64 64),Z1119⟩,⟨Z1854,Z5608,Z1854,Z1854⟩,⟨Z2771,Z6366,Z2771,Z2771⟩⟩,⟨⟨Z247,Z3886,Z7138,Z247⟩,⟨(R u93 Z1293 93),(R (R Z5042 u12 12) u48 48),(R Z7845 u64 64),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R (R Z5720 u32 32) u48 48),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),Z6547,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z536 u12 12),Z4354,Z7386,(R Z536 u12 12)⟩,⟨Z1440,(R Z5163 u14 14),Z1440,Z1440⟩,⟨(R u109 Z2316 109),Z5859,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6731,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z934,(R Z4547 u32 32),(R Z7629 u64 64),Z934⟩,⟨Z1650,(R Z5501 u48 48),Z1650,Z1650⟩,⟨(R u49 Z2529 49),Z6096,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3395,Z6846,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,Z7041,(R u65 Z64 65)⟩,⟨Z1146,(R Z4965 u12 12),(R Z7753 u64 64),Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5638 u48 48),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2792,Z6412,Z2792,Z2792⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4103 u12 12) u48 48),Z7164,(R Z299 u72 72)⟩,⟨Z1333,(R (R Z5095 u14 14) u106 106),Z1333,Z1333⟩,⟨Z2209,(R Z5748 u32 32),Z2209,Z2209⟩,⟨(R u60 Z2962 60),Z6586,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z595,Z4408,Z7517,Z595⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5420 u32 32),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2357 109),Z5982,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3206,Z6754,Z3206,Z3206⟩⟩,⟨⟨Z988,Z4584,Z7648,Z988⟩,⟨Z1723,Z5531,Z1723,Z1723⟩,⟨(R u49 Z2576 49),Z6136,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3496,Z6871,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3818,Z7096,(R u1 Z102 1)⟩,⟨Z1181,(R Z4992 u12 12),Z7782,Z1181⟩,⟨(R u104 Z1962 104),(R Z5662 u32 32),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u103 Z2832 103),Z6458,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z4150 u14 14),(R Z7264 u64 64),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1358,(R Z5118 u14 14),Z1358,Z1358⟩,⟨Z2235,(R Z5779 u48 48),Z2235,Z2235⟩,⟨(R u60 Z3009 60),(R Z6652 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4470 u32 32),(R Z7551 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),Z5442,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6018,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3261,Z6802,Z3261,Z3261⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z4655 u48 48) u106 106),(R Z7672 u64 64),(R u84 Z1031 84)⟩,⟨(R Z1791 u39 39),Z5553,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2615 113),Z6192,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3551,(R Z6900 u64 64),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3864,Z7118,(R (R Z165 u12 12) u20 20)⟩,⟨Z1231,(R Z5015 u12 12),Z7823,Z1231⟩,⟨(R u103 Z2019 103),Z5697,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2871,Z6508,Z2871,Z2871⟩⟩,⟨⟨Z488,(R Z4186 u14 14),Z7340,Z488⟩,⟨Z1394,(R (R Z5142 u14 14) u32 32),Z1394,Z1394⟩,⟨Z2286,(R Z5810 u48 48),Z2286,Z2286⟩,⟨(R u60 Z3055 60),Z6696,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4518 u32 32),Z7592,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5467,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2511 113),Z6060,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3316 u124 124),Z6825,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4704 u48 48),(R Z7696 u64 64),(R u93 Z1076 93)⟩,⟨Z1832,(R Z5587 u32 32),Z1832,Z1832⟩,⟨(R u49 Z2682 49),Z6258,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3613,Z6980,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3641,Z6986,(R u65 Z19 65)⟩,⟨Z1091,Z4715,Z7712,Z1091⟩,⟨(R Z1841 u40 40),Z5594,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2731,Z6274,Z2731,Z2731⟩⟩,⟨⟨Z182,Z3875,Z7124,Z182⟩,⟨(R u84 Z1240 84),(R (R Z5022 u12 12) u106 106),(R Z7829 u64 64),(R u84 Z1240 84)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5704,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u104 Z2878 104),Z6522,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z502,Z4318,Z7353,Z502⟩,⟨Z1404,(R Z5148 u14 14),Z1404,Z1404⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5839 u106 106),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u60 Z3066 60),(R Z6708 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z883,(R (R Z4528 u32 32) u106 106),Z7600,Z883⟩,⟨(R u93 Z1580 93),(R Z5474 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),Z6074,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3325,Z6830,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,Z7019,(R u1 Z36 1)⟩,⟨Z1131,(R (R Z4917 u12 12) u14 14),Z7734,Z1131⟩,⟨Z1859,Z5616,Z1859,Z1859⟩,⟨Z2777,Z6384,Z2777,Z2777⟩⟩,⟨⟨Z282,(R Z4066 u12 12),(R Z7144 u64 64),Z282⟩,⟨Z1311,(R (R Z5049 u12 12) u48 48),(R Z7850 u64 64),Z1311⟩,⟨Z2156,(R (R (R Z5733 u32 32) u48 48) u106 106),Z2156,Z2156⟩,⟨(R u113 Z2933 113),Z6556,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z548,Z4366,Z7501,Z548⟩,⟨(R u84 Z1450 84),(R (R Z5177 u14 14) u106 106),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2321 109),Z5871,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,Z6737,Z3158,Z3158⟩⟩,⟨⟨(R Z960 u20 20),Z4556,Z7636,(R Z960 u20 20)⟩,⟨(R Z1657 u80 80),Z5511,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2550 113),Z6108,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3422,Z6852,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,Z7058,(R u65 Z69 65)⟩,⟨Z1158,(R (R Z4972 u12 12) u106 106),Z7761,Z1158⟩,⟨(R Z1945 u40 40),(R Z5646 u48 48),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2815,Z6430,Z2815,Z2815⟩⟩,⟨⟨(R u103 Z345 103),(R Z4118 u12 12),Z7170,(R u103 Z345 103)⟩,⟨Z1345,(R Z5101 u14 14),Z1345,Z1345⟩,⟨Z2219,(R Z5756 u48 48),Z2219,Z2219⟩,⟨(R Z2994 u124 124),Z6596,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z606,(R Z4428 u32 32),Z7532,Z606⟩,⟨(R u93 Z1488 93),(R Z5426 u48 48),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2365 109),Z5992,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3233 u64 64),Z6769,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u84 Z1020 84),Z4599,Z7654,(R u84 Z1020 84)⟩,⟨Z1737,(R (R Z5537 u32 32) u48 48),Z1737,Z1737⟩,⟨(R u49 Z2588 49),Z6150,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3506,Z6878,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,Z7105,(R u65 Z117 65)⟩,⟨Z1198,(R Z5001 u12 12),Z7789,Z1198⟩,⟨Z1969,Z5670,Z1969,Z1969⟩,⟨Z2844,Z6472,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4163 u14 14) u106 106),Z7290,(R u65 Z434 65)⟩,⟨Z1369,(R Z5125 u14 14),Z1369,Z1369⟩,⟨Z2240,Z5788,Z2240,Z2240⟩,⟨Z3042,Z6668,Z3042,Z3042⟩⟩,⟨⟨(R Z720 u80 80),(R Z4494 u48 48),Z7568,(R Z720 u80 80)⟩,⟨(R u93 Z1527 93),Z5450,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2473,(R Z6028 u64 64),Z2473,Z2473⟩,⟨Z3298,Z6808,Z3298,Z3298⟩⟩,⟨⟨(R u84 Z1036 84),(R Z4671 u106 106),(R Z7681 u64 64),(R u84 Z1036 84)⟩,⟨(R u103 Z1809 103),(R Z5568 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 Z2639 60),Z6212,(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3574,Z6952,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,Z6992,(R u65 Z23 65)⟩,⟨Z1107,Z4730,Z7716,Z1107⟩,⟨Z1847,(R Z5599 u32 32),Z1847,Z1847⟩,⟨Z2750,(R Z6292 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R Z218 u13 13),Z3879,Z7128,(R Z218 u13 13)⟩,⟨Z1254,(R Z5027 u12 12),Z7834,Z1254⟩,⟨(R u104 Z2067 104),(R Z5711 u32 32),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u104 Z2882 104),(R Z6532 u64 64),(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4328 u32 32),Z7364,(R Z510 u106 106)⟩,⟨Z1409,(R Z5153 u14 14),Z1409,Z1409⟩,⟨(R u45 Z2303 45),(R Z5848 u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6719,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4534 u32 32) u48 48),Z7613,(R Z906 u20 20)⟩,⟨(R u93 Z1592 93),(R Z5490 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),Z6082,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3351,(R Z6838 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,Z7027,(R u1 Z41 1)⟩,⟨Z1137,(R (R Z4955 u12 12) u32 32),Z7739,Z1137⟩,⟨(R u104 Z1863 104),Z5623,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2782,Z6392,Z2782,Z2782⟩⟩,⟨⟨Z292,(R (R Z4078 u12 12) u32 32),Z7155,Z292⟩,⟨Z1322,(R Z5056 u12 12),Z1322,Z1322⟩,⟨Z2160,(R (R Z5738 u32 32) u48 48),Z2160,Z2160⟩,⟨Z2946,(R Z6568 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z560 u79 79),(R Z4378 u32 32),Z7506,(R Z560 u79 79)⟩,⟨(R Z1462 u124 124),(R Z5182 u14 14),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2325 109),Z5962,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3182 u64 64),Z6743,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u84 Z969 84),(R Z4570 u48 48),Z7640,(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5520,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),Z6120,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3463,Z6863,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3774,Z7084,Z88⟩,⟨Z1170,(R Z4977 u12 12),(R Z7768 u64 64),Z1170⟩,⟨Z1949,(R Z5653 u32 32),Z1949,Z1949⟩,⟨Z2820,Z6444,Z2820,Z2820⟩⟩,⟨⟨(R u8 Z356 8),(R Z4132 u14 14),Z7231,(R u8 Z356 8)⟩,⟨Z1350,(R (R Z5108 u14 14) u106 106),Z1350,Z1350⟩,⟨Z2224,(R (R Z5769 u48 48) u106 106),Z2224,Z2224⟩,⟨(R (R Z2998 u106 106) u124 124),Z6632,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4450 u48 48),Z7537,(R Z613 u80 80)⟩,⟨(R u93 Z1492 93),(R Z5432 u32 32),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6004,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3242,Z6776,Z3242,Z3242⟩⟩,⟨⟨(R u84 Z1024 84),Z4606,Z7658,(R u84 Z1024 84)⟩,⟨(R Z1762 u106 106),(R Z5544 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2602 113),Z6160,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3531,(R Z6883 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3833,Z7111,(R u65 Z127 65)⟩,⟨(R u8 Z1204 8),(R (R Z5006 u12 12) u32 32),(R Z7795 u64 64),(R u8 Z1204 8)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5676,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R Z2863 u40 40),Z6484,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4171 u14 14) u48 48),Z7318,(R u65 Z447 65)⟩,⟨Z1380,(R Z5132 u14 14),Z1380,Z1380⟩,⟨(R u60 Z2245 60),(R Z5800 u106 106),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3046 u124 124),Z6678,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 (R u15 Z731 15) 16),Z4506,Z7576,(R u16 (R u15 Z731 15) 16)⟩,⟨(R u93 Z1531 93),(R (R Z5457 u32 32) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2497 49),Z6046,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3305,(R Z6817 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R u84 Z1040 84),Z4688,(R Z7687 u64 64),(R u84 Z1040 84)⟩,⟨Z1818,Z5573,Z1818,Z1818⟩,⟨(R u84 Z2661 84),(R Z6230 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3579,Z6971,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,Z6999,(R u65 Z27 65)⟩,⟨Z1116,(R (R Z4907 u12 12) u14 14),(R Z7722 u64 64),Z1116⟩,⟨(R u104 Z1851 104),(R Z5604 u32 32),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2764,Z6360,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z232 65),Z3883,Z7134,(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),(R (R Z5038 u12 12) u106 106),(R Z7841 u64 64),(R u93 Z1286 93)⟩,⟨Z2083,(R Z5716 u32 32),Z2083,Z2083⟩,⟨(R u104 Z2886 104),Z6542,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4350 u48 48),Z7380,(R u15 Z525 15)⟩,⟨Z1413,(R Z5159 u14 14),Z1413,Z1413⟩,⟨(R u109 Z2313 109),(R Z5855 u48 48),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6728,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4539 u32 32),(R Z7617 u64 64),(R u84 Z922 84)⟩,⟨Z1641,Z5495,Z1641,Z1641⟩,⟨(R u49 Z2525 49),Z6090,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3368,Z6843,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,Z7034,(R u1 Z45 1)⟩,⟨Z1143,(R (R Z4961 u12 12) u48 48),Z7750,Z1143⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5634 u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2786,Z6404,Z2786,Z2786⟩⟩,⟨⟨(R Z296 u72 72),(R Z4087 u12 12),Z7159,(R Z296 u72 72)⟩,⟨Z1330,(R (R Z5091 u14 14) u32 32),Z1330,Z1330⟩,⟨Z2197,(R (R Z5743 u32 32) u48 48),Z2197,Z2197⟩,⟨(R u60 Z2959 60),Z6580,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4403 u48 48),Z7510,(R Z564 u79 79)⟩,⟨(R u29 Z1473 29),(R Z5188 u14 14),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),Z5976,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3197,(R Z6747 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z979,Z4576,Z7645,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5526,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),Z6131,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3491,Z6867,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,Z7092,(R u1 Z92 1)⟩,⟨Z1175,(R (R Z4986 u12 12) u48 48),Z7779,Z1175⟩,⟨Z1957,(R (R Z5658 u32 32) u48 48),Z1957,Z1957⟩,⟨(R u103 Z2827 103),Z6452,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R (R Z4146 u14 14) u32 32),Z7254,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1355,(R Z5113 u14 14),Z1355,Z1355⟩,⟨Z2231,Z5775,Z2231,Z2231⟩,⟨(R u60 Z3004 60),Z6644,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4462,Z7548,(R Z617 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5438 u48 48),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2411 109),Z6012,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3258,Z6796,Z3258,Z3258⟩⟩,⟨⟨(R u84 Z1028 84),Z4616,Z7669,(R u84 Z1028 84)⟩,⟨(R Z1787 u39 39),Z5549,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2612 113),(R Z6168 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3545,Z6895,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z139,Z3859,Z7115,Z139⟩,⟨(R (R Z1223 u20 20) u32 32),(R (R Z5011 u12 12) u32 32),Z7820,(R (R Z1223 u20 20) u32 32)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z5691 u106 106),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2867,(R Z6492 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4182 u14 14),Z7332,(R (R Z480 u12 12) u14 14)⟩,⟨Z1390,(R (R Z5138 u14 14) u32 32),Z1390,Z1390⟩,⟨Z2273,Z5806,Z2273,Z2273⟩,⟨(R Z3050 u124 124),Z6690,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z4514 u32 32),(R Z7587 u64 64),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1535 93),(R Z5462 u32 32),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),Z6054,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3312 u124 124),Z6822,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4696 u48 48),Z7693,(R u29 Z1051 29)⟩,⟨Z1826,(R Z5580 u48 48),Z1826,Z1826⟩,⟨(R u84 Z2673 84),Z6248,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3594,Z6976,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3674,Z7007,(R u65 Z31 65)⟩,⟨Z1121,(R (R Z4912 u12 12) u14 14),(R Z7729 u64 64),Z1121⟩,⟨(R u104 Z1855 104),(R Z5610 u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2773,Z6368,Z2773,Z2773⟩⟩,⟨⟨(R u8 Z251 8),(R (R Z4050 u12 12) u14 14),Z7139,(R u8 Z251 8)⟩,⟨(R u93 Z1299 93),(R Z5043 u12 12),Z7846,(R u93 Z1299 93)⟩,⟨(R Z2133 u106 106),(R Z5721 u32 32),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2916,Z6548,Z2916,Z2916⟩⟩,⟨⟨Z541,Z4356,Z7390,Z541⟩,⟨Z1442,(R Z5164 u14 14),Z1442,Z1442⟩,⟨(R u109 Z2317 109),Z5862,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6732,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z936,(R Z4550 u32 32),Z7630,Z936⟩,⟨(R Z1653 u80 80),(R Z5502 u48 48),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2530 49),(R Z6098 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3403,(R Z6847 u64 64),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,Z7050,(R u65 Z65 65)⟩,⟨Z1147,(R Z4967 u12 12),Z7754,Z1147⟩,⟨Z1924,Z5639,Z1924,Z1924⟩,⟨Z2796,Z6414,Z2796,Z2796⟩⟩,⟨⟨Z300,(R (R Z4104 u12 12) u48 48),Z7165,Z300⟩,⟨Z1335,(R Z5096 u14 14),Z1335,Z1335⟩,⟨Z2210,(R Z5749 u32 32),Z2210,Z2210⟩,⟨Z2965,Z6588,Z2965,Z2965⟩⟩,⟨⟨Z599,Z4414,(R Z7521 u64 64),Z599⟩,⟨(R u93 Z1484 93),Z5421,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),Z5984,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3207,Z6755,Z3207,Z3207⟩⟩,⟨⟨(R u84 Z1016 84),Z4586,Z7649,(R u84 Z1016 84)⟩,⟨Z1725,(R Z5532 u32 32),Z1725,Z1725⟩,⟨(R u49 Z2578 49),Z6142,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3498,(R Z6873 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3820,Z7097,(R u1 Z103 1)⟩,⟨Z1186,(R Z4996 u12 12),Z7784,Z1186⟩,⟨(R u104 Z1963 104),(R Z5665 u106 106),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u103 Z2833 103),Z6460,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),(R Z4151 u14 14),Z7272,(R (R u8 Z376 8) u40 40)⟩,⟨Z1359,(R (R Z5120 u14 14) u106 106),Z1359,Z1359⟩,⟨Z2236,(R Z5781 u48 48),Z2236,Z2236⟩,⟨Z3018,Z6654,Z3018,Z3018⟩⟩,⟨⟨Z714,(R Z4472 u32 32),Z7559,Z714⟩,⟨Z1500,(R Z5443 u32 32),Z1500,Z1500⟩,⟨(R u104 Z2466 104),Z6020,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3263,Z6803,Z3263,Z3263⟩⟩,⟨⟨(R u84 Z1032 84),(R (R Z4656 u48 48) u106 106),Z7675,(R u84 Z1032 84)⟩,⟨(R u103 Z1796 103),(R Z5554 u48 48),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2616 113),Z6194,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3563,Z6914,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3866,Z7119,(R u84 Z175 84)⟩,⟨(R u84 Z1232 84),(R (R Z5016 u12 12) u48 48),Z7824,(R u84 Z1232 84)⟩,⟨(R u103 Z2022 103),(R Z5698 u48 48),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u104 Z2872 104),Z6512,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z491,(R Z4187 u14 14),Z7341,Z491⟩,⟨Z1395,(R (R (R Z5143 u14 14) u32 32) u48 48),Z1395,Z1395⟩,⟨(R (R Z2289 u106 106) u124 124),Z5812,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u60 Z3056 60),(R Z6698 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4519 u32 32),Z7593,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),(R Z5468 u48 48),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),Z6062,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3317,Z6826,Z3317,Z3317⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4706 u48 48),Z7698,(R u93 Z1077 93)⟩,⟨Z1833,Z5588,Z1833,Z1833⟩,⟨(R u113 Z2708 113),Z6260,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3620,(R Z6981 u64 64),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41318 ok41318)
