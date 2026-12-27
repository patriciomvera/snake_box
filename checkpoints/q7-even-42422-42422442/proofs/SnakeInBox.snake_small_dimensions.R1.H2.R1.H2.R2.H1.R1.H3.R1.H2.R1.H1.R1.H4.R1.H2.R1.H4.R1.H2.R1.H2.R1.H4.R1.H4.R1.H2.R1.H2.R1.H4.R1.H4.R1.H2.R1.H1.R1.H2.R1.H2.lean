import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s36558 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8120967233) (lf 1044942876092203076) (lf 57349)) (node (lf 15100797073) (lf 1116987276527599660) (lf 15100797073) (lf 15100797073)) (node (lf 4362592311) (lf 1116978477951549468) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 7379562420672666271798) (lf 876645) (lf 876645))) (node (node (lf 1188959098322862084) (lf 3375405) (lf 7231952413996934955016) (lf 1188959098322862084)) (node (lf 90673421238059478307651596) (lf 1135030262339436640) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490495625) (lf 1134993975972691998) (lf 13490495625) (lf 13490495625)) (node (lf 1621353597059760200) (lf 9298113888429124780108) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9346855575561) (lf 3178857) (lf 7231871352502177021966) (lf 9346855575561)) (node (lf 12953460881) (lf 7084360451406527102992) (lf 12953460881) (lf 12953460881)) (node (lf 1513254010118275088) (lf 138552827412566) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 130857723298000) (lf 747682759690207244) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 30238650327047) (lf 1008895936393117712) (lf 8560226089090658467876) (lf 30238650327047)) (node (lf 9076626847213796245654) (lf 112160655638556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549291054145634376) (lf 9150395804158429397038) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 136905775440055) (lf 1130531059885998102) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 1335429) (lf 3178761) (lf 1098992668690514000) (lf 1335429)) (node (lf 1351717) (lf 95668451393582) (lf 1351717) (lf 1351717)) (node (lf 864796144030826654) (lf 8264916051025648255006) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990887) (lf 963870384271835190) (lf 1990887) (lf 1990887))) (node (node (lf 5033287691) (lf 3211577) (lf 8559928838321111941132) (lf 5033287691)) (node (lf 8707655931444491223180) (lf 7526974222785304559632) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 117659421818926) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 9298276022413756923988) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 114908697059469) (lf 3342703) (lf 8781587005880947834894) (lf 114908697059469)) (node (lf 64324987412517) (lf 819734305474789392) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101206729) (lf 7527082324569524437036) (lf 15101206729) (lf 15101206729)) (node (lf 66528306159701) (lf 1130534357749841932) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 118209782210711) (lf 864780749122306076) (lf 9076734924254977064998) (lf 118209782210711)) (node (lf 12953526453) (lf 7084333436405832597532) (lf 12953526453) (lf 12953526453)) (node (lf 1827019) (lf 7822320302841473335342) (lf 1827019) (lf 1827019)) (node (lf 991351) (lf 1071946881670430756) (lf 991351) (lf 991351)))) (node (node (node (lf 2483200005) (lf 3195157) (lf 1108015261108060268) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 918839888039215168) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115941660810297348) (lf 810734802801426462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 9298077853035035983936) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017446539126980612) (lf 3293509) (lf 7231916387398939181068) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169870) (lf 95667175669776) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 112162400469046) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 1130480481410842632) (lf 16980484301) (lf 16980484301))) (node (node (lf 1204243) (lf 3473789) (lf 8707800032884510294036) (lf 1204243)) (node (lf 134702322458773) (lf 8265060158517142978576) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 864785694911365164) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576213) (lf 1130531059349127182) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286299) (lf 1116979577060089886) (lf 9076680890955053170744) (lf 1286299)) (node (lf 1564843) (lf 7379562406379015110684) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 9150593962542034059310) (lf 6241820701) (lf 6241820701)) (node (lf 136905775456441) (lf 1130537658029604902) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1543577607) (lf 3440927) (lf 6493893499862860808200) (lf 1543577607)) (node (lf 15772000427) (lf 1117002666804314179) (lf 15772000427) (lf 15772000427)) (node (lf 1892567) (lf 9298077834343338311710) (lf 1892567) (lf 1892567)) (node (lf 7986864231) (lf 1135012667670364224) (lf 7986864231) (lf 7986864231))) (node (node (lf 25839664226315) (lf 3211609) (lf 7674512145478718750734) (lf 25839664226315)) (node (lf 8781505959233624260750) (lf 7822194185559232315408) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1958097) (lf 117661166649416) (lf 1958097) (lf 1958097)) (node (lf 16040943791) (lf 1130517864806744072) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981059645553156114) (lf 10939924496) (lf 9076861016248450646038) (lf 10182981059645553156114)) (node (lf 93696104730989123407855654) (lf 9298275985030361579536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248672278) (lf 954857687458938924) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298262528114529304756) (lf 1044920335634071572) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 121506572181645) (lf 16643981379) (lf 9076870070726705397868) (lf 121506572181645)) (node (lf 4094074909) (lf 9150503880653881835548) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 9150485879449511854132) (lf 6510338135) (lf 6510338135)) (node (lf 1139548161054703836) (lf 1130537658700693552) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 548869) (lf 3187075) (lf 1071964473856475204) (lf 548869)) (node (lf 1581201) (lf 94568939765804) (lf 1581201) (lf 1581201)) (node (lf 4228309039) (lf 98966650126366) (lf 4228309039) (lf 4228309039)) (node (lf 876647) (lf 8265006136212335362102) (lf 876647) (lf 876647))) (node (node (lf 1188989885118226438) (lf 3522861) (lf 8707745983091911983112) (lf 1188989885118226438)) (node (lf 97318390292621) (lf 1135043456478969976) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035269) (lf 109962706092076) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016103) (lf 963882478899740748) (lf 16712016103) (lf 16712016103))) (node (node (lf 44531361898505) (lf 3309929) (lf 8781397854696597929998) (lf 44531361898505)) (node (lf 3557187603) (lf 7896017190651223769104) (lf 3557187603) (lf 3557187603)) (node (lf 15101206733) (lf 15033417824) (lf 15101206733) (lf 15101206733)) (node (lf 130857454665904) (lf 1130500272888872972) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10256777044238822162438) (lf 1116971880478695440) (lf 9076734923155465437220) (lf 10256777044238822162438)) (node (lf 66524279136309) (lf 138548935098396) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549304248956256328) (lf 8264961095818015064110) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 1117028513516142806) (lf 747687708499165220) (lf 1117028513516142806) (lf 1117028513516142806)))) (node (node (node (lf 1204363) (lf 3293449) (lf 1062977065811017832) (lf 1204363)) (node (lf 10773348927598900822020) (lf 918833285130903604) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575601) (lf 7084333437505344225310) (lf 12953575601) (lf 12953575601)) (node (lf 1990819) (lf 1116992771602710582) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3391803) (lf 7674512144379207122956) (lf 11476787339)) (node (lf 1433647) (lf 9150287701274697891856) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 11677974574) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429788191944845590604) (lf 9298167937122211463254) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11879456911) (lf 3162487) (lf 7231799298206673846292) (lf 11879456911)) (node (lf 64325255864341) (lf 7896071233846752313360) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 7084369473998944649260) (lf 14430150867) (lf 14430150867)) (node (lf 68727597867061) (lf 698139315632504846) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12416376981) (lf 963856087936163868) (lf 9002839867066505691184) (lf 12416376981)) (node (lf 1116998273120780468) (lf 783712105525526556) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2056403) (lf 900815591442022446) (lf 2056403) (lf 2056403)) (node (lf 8121147449) (lf 1130504672680280102) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 10000343173) (lf 3227927) (lf 1130538762373087342) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 963875879145463872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 7379562407478526738462) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 9150539929242110165056) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552868493) (lf 3457357) (lf 7231952416195958210572) (lf 112711552868493)) (node (lf 97318524477583) (lf 109960827043856) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 138550679928886) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 1130484879457419272) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013707411) (lf 3383707) (lf 6493992586751244533782) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 7896161305839299887120) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206597) (lf 8265042159511796252716) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028053) (lf 1130534357884059662) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1286173) (lf 11544059948) (lf 9076861034940148318264) (lf 1286173)) (node (lf 1466523) (lf 8265006121918684200988) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 1116988373556199470) (lf 15101305045) (lf 15101305045)) (node (lf 136905708437688) (lf 1130504673351368752) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 2617434119) (lf 3178789) (lf 8559928836122088685576) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 1008918473160097859) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416069) (lf 9150539910550412492830) (lf 5436416069) (lf 5436416069)) (node (lf 16577798375) (lf 954873080621727816) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750411) (lf 3342681) (lf 6789077437138304417806) (lf 25840603750411)) (node (lf 35737416622097) (lf 9297933711458680799248) (lf 35737416622097) (lf 35737416622097)) (node (lf 1663119) (lf 13422805064) (lf 1663119) (lf 1663119)) (node (lf 16040943791) (lf 1130533257969762312) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147925139) (lf 783715955024183312) (lf 6789194542823244169252) (lf 12147925139)) (node (lf 105015777091751) (lf 6346391615862070296604) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650839) (lf 963864886713696300) (lf 16577650839) (lf 16577650839)) (node (lf 69827109511223) (lf 1071941933398343700) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 52228882882575) (lf 783720904101576748) (lf 52228882882575) (lf 52228882882575)) (node (lf 8389107741) (lf 8265096193911231774748) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 9298077846437966217268) (lf 6376054815) (lf 6376054815)) (node (lf 9335178535360133824700) (lf 1130511270958104632) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 548871) (lf 3285391) (lf 1107993270875504708) (lf 548871)) (node (lf 1335331) (lf 864786796906020910) (lf 1335331) (lf 1335331)) (node (lf 8523341871) (lf 117658348077086) (lf 8523341871) (lf 8523341871)) (node (lf 876579) (lf 8265042165009354391606) (lf 876579) (lf 876579))) (node (node (lf 9731907717) (lf 3178801) (lf 8707800026287440527368) (lf 9731907717)) (node (lf 130304007577765) (lf 138546921832483) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 136350985551916) (lf 1663051) (lf 1663051)) (node (lf 16712016073) (lf 9298276018015710412876) (lf 16712016073) (lf 16712016073))) (node (node (lf 44533509398541) (lf 3244397) (lf 8560081961807954444302) (lf 44533509398541)) (node (lf 16308936883) (lf 810727106220032016) (lf 16308936883) (lf 16308936883)) (node (lf 1712329) (lf 7084333445201925619756) (lf 1712329) (lf 1712329)) (node (lf 16577896691) (lf 936833944040112140) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642899) (lf 79173293465616) (lf 7231952430489609371686) (lf 14429642899)) (node (lf 1405189058732695606) (lf 7379472334386467536924) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 614427) (lf 7527136368864564609070) (lf 614427) (lf 614427)) (node (lf 1117028512710705334) (lf 1130500274499485732) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 1089541) (lf 3162383) (lf 1130537662458789992) (lf 1089541)) (node (lf 810742502000967812) (lf 1135006073083625524) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 565315) (lf 783713205037154334) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 7896107289032050409536) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957888523) (lf 3350935) (lf 7674521151578461880332) (lf 24740957888523)) (node (lf 61026184060943) (lf 7084261372214724771856) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947140) (lf 112162266251316) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726093) (lf 1135024762298269782) (lf 15906726093) (lf 15906726093))) (node (node (lf 114908697043081) (lf 3277175) (lf 7231871355800711905300) (lf 114908697043081)) (node (lf 93091568025198314593337364) (lf 864770301748576272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 819749698637578284) (lf 14430134419) (lf 14430134419)) (node (lf 112434676557187077582389332) (lf 747682759824424974) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1220745) (lf 85770363232284) (lf 8707800048277673082928) (lf 1220745)) (node (lf 417835) (lf 9150395794262824747036) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 8265096203806836424750) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528306077753) (lf 1130517866820010022) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11074117765) (lf 3375389) (lf 6493884492663606050824) (lf 11074117765)) (node (lf 1035923583015338118) (lf 1135012670153392192) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026932878649892996) (lf 9150449838557864919070) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443547845) (lf 9150548936441364922432) (lf 16443547845) (lf 16443547845))) (node (node (lf 6346382602072256233604) (lf 3244369) (lf 8560226075896518934540) (lf 6346382602072256233604)) (node (lf 96218744414351) (lf 136349106503696) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132676) (lf 116561118134336) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1130494775062216712) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7231871356900223533078) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 954842294296150032) (lf 31339772796951) (lf 31339772796951)) (node (lf 990909030104334484) (lf 7896125292435443646508) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905641074869) (lf 747682760227078164) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10478164998020038606860) (lf 12215148598) (lf 9076734940747651481668) (lf 10478164998020038606860)) (node (lf 2056347) (lf 7527172387765978988572) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 7379562419573154644020) (lf 14832804045) (lf 14832804045)) (node (lf 1024123) (lf 1130517867491098672) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10134610055) (lf 3309861) (lf 7674521149379438624776) (lf 10134610055)) (node (lf 24741897609229) (lf 963886874261880899) (lf 24741897609229) (lf 24741897609229)) (node (lf 4899512329) (lf 9150548917749667250206) (lf 4899512329) (lf 4899512329)) (node (lf 1958119) (lf 9298167929425630068808) (lf 1958119) (lf 1958119))) (node (node (lf 11745239183) (lf 3490139) (lf 8781325797102559870990) (lf 11745239183)) (node (lf 1369129474381430800) (lf 7527055287578597376016) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1071978771065159822) (lf 138552156323916) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040960177) (lf 1130537656016338952) (lf 16040960177) (lf 16040960177))) (node (node (lf 14295474325) (lf 864780748316999696) (lf 8707655926492527198244) (lf 14295474325)) (node (lf 100617327796375) (lf 8264852999531353325596) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120885333) (lf 9298276000423524368428) (lf 8120885333) (lf 8120885333)) (node (lf 113039213253971786519593046) (lf 1107970730417373204) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 10671546511) (lf 864785690951942188) (lf 10671546511) (lf 10671546511)) (node (lf 16980123837) (lf 8265105201110486532124) (lf 16980123837) (lf 16980123837)) (node (lf 1827031) (lf 954862085505450036) (lf 1827031) (lf 1827031)) (node (lf 8523849825) (lf 1130531062167699512) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 1062963871671484496) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 1008901980485607470) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 10604232734) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 8265060179407863906358) (lf 1925349) (lf 1925349))) (node (node (lf 900799099506311300) (lf 3424565) (lf 9076861008551869251592) (lf 900799099506311300)) (node (lf 130304812884133) (lf 85771570872336) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 105564793733166) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 963886876946251860) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457605734408) (lf 3211631) (lf 7231952417295469838350) (lf 10035389090457605734408)) (node (lf 1482805) (lf 7896026197850478526480) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 8264925065921484406828) (lf 14027432137) (lf 14027432137)) (node (lf 16577880243) (lf 1130531059214909452) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 783715955829489692) (lf 8560226090190170095654) (lf 12282159239)) (node (lf 136901614297269) (lf 8264916049926136627228) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810635) (lf 9150449847353957941294) (lf 1810635) (lf 1810635)) (node (lf 66528440393833) (lf 936838892849070116) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4630585349) (lf 3375377) (lf 1130534364192292972) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 1116992774085738550) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 7896017198347805163550) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 900825487046672448) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957921293) (lf 3178821) (lf 6789149493632830849036) (lf 24740957921293)) (node (lf 34637770711055) (lf 9150296708473952649232) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939107644646129676) (lf 138550545711156) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307900154029) (lf 1135043453995942008) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14026940553) (lf 3219847) (lf 9002803822876323872788) (lf 14026940553)) (node (lf 103916265447589) (lf 9150485859658302554128) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 7896071249239915102252) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187076642734132) (lf 1130511268139532302) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 101165137297544) (lf 864777994370547742) (lf 9076861030542101807152) (lf 101165137297544)) (node (lf 1548459) (lf 7527091322972686172188) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 8265105211006091182126) (lf 8389402717) (lf 8389402717)) (node (lf 991289) (lf 1130533259983028262) (lf 991289) (lf 991289)))) (node (node (node (lf 13221798021) (lf 3490077) (lf 9076428662987640897544) (lf 13221798021)) (node (lf 3154485291) (lf 918844280247222339) (lf 3154485291) (lf 3154485291)) (node (lf 1892553) (lf 9298059819944828796958) (lf 1892553) (lf 1892553)) (node (lf 1892455) (lf 9298167925027583557696) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980775231620) (lf 3375445) (lf 9076861010750892507148) (lf 7527046286980775231620)) (node (lf 8781505959783715651750) (lf 6641602564839673528336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854107422429315212) (lf 138551351017536) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503584176538450182190) (lf 1130504670667014152) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 29139004465157) (lf 734172510832263184) (lf 7231952421693516349462) (lf 29139004465157)) (node (lf 65424767508503) (lf 963849493550907408) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 918828890439909420) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513108) (lf 882790749048438804) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12684861581) (lf 13691543628) (lf 9003056057440805912656) (lf 12684861581)) (node (lf 4362575917) (lf 900805695837372444) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 8265006135112823734324) (lf 14832738461) (lf 14832738461)) (node (lf 2056427) (lf 1130533260654116912) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1237127) (lf 3227943) (lf 7674593206973476683784) (lf 1237127)) (node (lf 59926403915789) (lf 1008923970718318659) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 9298167906335885885470) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892519) (lf 1135017065716875336) (lf 1892519) (lf 1892519))) (node (node (lf 11745222791) (lf 3162467) (lf 7231862345302922264590) (lf 11745222791)) (node (lf 12953460911) (lf 9150368766067990708240) (lf 12953460911) (lf 12953460911)) (node (lf 53331750395921) (lf 138552693194836) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906709713) (lf 698139315498287116) (lf 15906709713) (lf 15906709713))) (node (node (lf 7822230220957683957892) (lf 900799095143686160) (lf 7231952429390097743908) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 98966515908636) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510256201) (lf 7379508373079091216430) (lf 6510256201) (lf 6510256201)) (node (lf 113039213253971785714155574) (lf 1130511268676403222) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1302673) (lf 954857689941966892) (lf 1302673) (lf 1302673)) (node (lf 12684992669) (lf 9150593952646429409308) (lf 12684992669) (lf 12684992669)) (node (lf 794705) (lf 1008905281033994292) (lf 794705) (lf 794705)) (node (lf 8523620417) (lf 1130537659237564472) (lf 8523620417) (lf 8523620417)))))) (node (node (node (node (node (lf 90117) (lf 1729451534465302624) (lf 1130531062973005892) (lf 90117)) (node (lf 1286289) (lf 1116987273641484332) (lf 1286289) (lf 1286289)) (node (lf 4362592303) (lf 1134992876461064220) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 7527136373262611120182) (lf 942181) (lf 942181))) (node (node (lf 9740205138888510980100) (lf 3391789) (lf 7674674271766769500168) (lf 9740205138888510980100)) (node (lf 90673421238057828838834188) (lf 1135030259721961539) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638077641) (lf 95669054717996) (lf 15638077641) (lf 15638077641)) (node (lf 13282196222757368004680) (lf 954875279644983372) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 26939175854093) (lf 3211625) (lf 7674593210272011567118) (lf 26939175854093)) (node (lf 864788446912544912) (lf 7379508356586416799760) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1513262256791060496) (lf 14362329174) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 130857723297968) (lf 1130494775330652172) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 47832447049751) (lf 1008885487811190800) (lf 8707800041680603316260) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 116558702215196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549304248956272724) (lf 9297969756748374245422) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 136905775308983) (lf 1062934734277804054) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1138823) (lf 3211529) (lf 1130537660848177232) (lf 1138823)) (node (lf 29140078338053) (lf 95665967882286) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581121) (lf 9150359766565317345310) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 9150593966940080570422) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3277113) (lf 6051198665889813790732) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 7822122127965194256400) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 123156980039726) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792478765) (lf 1117009264277127252) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731956873) (lf 3482023) (lf 9002947934765865107470) (lf 9731956873)) (node (lf 33538930286613) (lf 7379562399781945344016) (lf 33538930286613) (lf 33538930286613)) (node (lf 14027399313) (lf 8264952087519248678956) (lf 14027399313) (lf 14027399313)) (node (lf 68727329415253) (lf 1130537656284774412) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7896026205551422750854) (lf 864776894858919964) (lf 9076861025044543668262) (lf 7896026205551422750854)) (node (lf 136902151184565) (lf 7822203199355556839452) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056415) (lf 7896107279136445759534) (lf 2056415) (lf 2056415)) (node (lf 8121147449) (lf 1098968479434702884) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 4630683653) (lf 3277077) (lf 1108015258960576620) (lf 4630683653)) (node (lf 10847144912193109418018) (lf 918839882200670272) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115943859833552900) (lf 8264961087021922041886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 918839885556187200) (lf 15906709733) (lf 15906709733))) (node (node (lf 112709673787531) (lf 3342661) (lf 7674638245168773726220) (lf 112709673787531)) (node (lf 97318524510375) (lf 98965710602256) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510062301381) (lf 116560447045686) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484269) (lf 698136016694919176) (lf 16980484269) (lf 16980484269))) (node (node (lf 1543675923) (lf 3506557) (lf 9002947938064399990804) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 9150503874056812068880) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726246480931749908) (lf 7527172396562072010796) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664576181) (lf 1062934733740933134) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302683) (lf 1134993975838007326) (lf 8560226100085774745656) (lf 1302683)) (node (lf 1564827) (lf 7527136358968959959068) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 9298167915131978907694) (lf 8389369933) (lf 8389369933)) (node (lf 136905641238713) (lf 1107976778201088038) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2617319431) (lf 3473695) (lf 6789041405042750504968) (lf 2617319431)) (node (lf 11745452171) (lf 109959619084355) (lf 11745452171) (lf 11745452171)) (node (lf 1761415) (lf 918821193858514974) (lf 1761415) (lf 1761415)) (node (lf 7449927719) (lf 7822338331533634011208) (lf 7449927719) (lf 7449927719))) (node (node (lf 17043571204103) (lf 3227993) (lf 6051207674188580175886) (lf 17043571204103)) (node (lf 1450033) (lf 7895981161854204739600) (lf 1450033) (lf 1450033)) (node (lf 1712271) (lf 123158724870216) (lf 1712271) (lf 1712271)) (node (lf 1958119) (lf 1044920334828765192) (lf 1958119) (lf 1958119))) (node (node (lf 10182981059645083369476) (lf 9664225296) (lf 6494001601647080685604) (lf 10182981059645083369476)) (node (lf 93696104730989123407855638) (lf 1116971880881782800) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577650899) (lf 8265105209906579554348) (lf 16577650899) (lf 16577650899)) (node (lf 9298276040562678857908) (lf 1130531059751780372) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8117414155484147122316) (lf 16912769148) (lf 9076897092324469669996) (lf 8117414155484147122316)) (node (lf 8389107765) (lf 9298077833243826683932) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 900818889976905780) (lf 8523620447) (lf 8523620447)) (node (lf 1139548161054703804) (lf 1107982275759226928) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 90119) (lf 3195139) (lf 1130534361507938372) (lf 90119)) (node (lf 1843345) (lf 94566456254508) (lf 1843345) (lf 1843345)) (node (lf 4228309023) (lf 100066161770526) (lf 4228309023) (lf 4228309023)) (node (lf 942183) (lf 9150449851752004452406) (lf 942183) (lf 942183))) (node (node (lf 1188989885118226436) (lf 3359023) (lf 9002893888271801679880) (lf 1188989885118226436)) (node (lf 130303739125901) (lf 1135043453861691459) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455598217) (lf 112161729380396) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 9150593979034708475980) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398543) (lf 3342697) (lf 9076545759876487626766) (lf 44533509398543)) (node (lf 7717953587) (lf 8264952072126085890064) (lf 7717953587) (lf 7717953587)) (node (lf 1712333) (lf 138555109113976) (lf 1712333) (lf 1712333)) (node (lf 129757943038128) (lf 1130504670935449612) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 10256777044239291965446) (lf 1134996725959720976) (lf 9076861023945032040484) (lf 10256777044239291965446)) (node (lf 66524816023607) (lf 10470015004) (lf 66524816023607) (lf 66524816023607)) (node (lf 761931) (lf 9297978763947629002798) (lf 761931) (lf 761931)) (node (lf 1117028513516142774) (lf 792723697592205339) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 1335435) (lf 3326217) (lf 1130533264412213352) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 954862082686738484) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559217) (lf 7895990176750040891422) (lf 12953559217) (lf 12953559217)) (node (lf 1089999768121016482) (lf 1135007170112225334) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 7453250302387237781643) (lf 3473723) (lf 8559955859918876213260) (lf 7453250302387237781643)) (node (lf 26941189349391) (lf 9297861653864642740240) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 100067638165556) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788191944845590572) (lf 1008923972731666518) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14026940559) (lf 3211639) (lf 7674521155976508391444) (lf 14026940559)) (node (lf 64324987297813) (lf 8265006115321614434320) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 8264961094718503436332) (lf 16309199059) (lf 16309199059)) (node (lf 66528305913909) (lf 698140415144149006) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237129) (lf 1008892084880957468) (lf 9076626843361478115376) (lf 1237129)) (node (lf 499763) (lf 7084360458003596869660) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 8265060175009817395246) (lf 1728667) (lf 1728667)) (node (lf 8121131113) (lf 882796796832153638) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 11074084997) (lf 3277079) (lf 1130538762775740532) (lf 11074084997)) (node (lf 100617059360903) (lf 1008911880586788928) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747289221) (lf 7822284265248361283614) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 9298113881832055013440) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049477) (lf 3490125) (lf 7674674273965792755724) (lf 95118293049477)) (node (lf 131403519221927) (lf 112159850332176) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629957) (lf 12214845494) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 698140414741495816) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161191059) (lf 3408255) (lf 7231862349700968775702) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 8265096187314162008080) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 9298059827641410191404) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028021) (lf 1130537656418992142) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478020865789331144716) (lf 11543273516) (lf 8560226106682844512324) (lf 10478020865789331144716)) (node (lf 2056371) (lf 9150449837458353291292) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 1135002772065714222) (lf 15101305037) (lf 15101305037)) (node (lf 1121531563521933496) (lf 882802294390292528) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 9597689991) (lf 3195173) (lf 6493920521460625080328) (lf 9597689991)) (node (lf 1417261) (lf 1117004865827602499) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 9298113863140357341214) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908967) (lf 9298122893429356281928) (lf 1908967) (lf 1908967))) (node (node (lf 25840603750407) (lf 3359067) (lf 7231799294908138962958) (lf 25840603750407)) (node (lf 35737416605713) (lf 774698309201002512) (lf 35737416605713) (lf 35737416605713)) (node (lf 1958111) (lf 116561923440716) (lf 1958111) (lf 1958111)) (node (lf 16040911023) (lf 1071941932593037320) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408787) (lf 810737552788455440) (lf 7231916400593078714404) (lf 14295408787)) (node (lf 101717107859607) (lf 7084261378811794538524) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951382) (lf 9150593961442522431532) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440148023) (lf 1130534358286712852) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10551816850382935736334) (lf 810742501865848876) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559221) (lf 9150539909450900865052) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 918833288486420532) (lf 8523603999) (lf 8523603999)) (node (lf 8523800687) (lf 936849887965347896) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 155659) (lf 3293443) (lf 1130538759554515012) (lf 155659)) (node (lf 303139) (lf 954858789453594670) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 123155906297886) (lf 8523341855) (lf 8523341855)) (node (lf 942147) (lf 9150485880549023481910) (lf 942147) (lf 942147))) (node (node (lf 110510650499205) (lf 3211569) (lf 9002947931467330224136) (lf 110510650499205)) (node (lf 103915728511117) (lf 138549404876924) (lf 103915728511117) (lf 103915728511117)) (node (lf 7181279307) (lf 138550008840236) (lf 7181279307) (lf 7181279307)) (node (lf 1117020816129425608) (lf 1117004866230616140) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 44533509398537) (lf 3260781) (lf 8707655914397899292686) (lf 44533509398537)) (node (lf 12282388627) (lf 7084369458605781860368) (lf 12282388627) (lf 12282388627)) (node (lf 1843409) (lf 7379481350381815316524) (lf 1843409) (lf 1843409)) (node (lf 16443662547) (lf 1130517865075179532) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671546503) (lf 711654507528044572) (lf 7674674288259443916838) (lf 10671546503)) (node (lf 1405189058732695604) (lf 7527046286976412385308) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 104576584825608356753915930) (lf 7822284274044454305838) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1112522164304265398) (lf 828752501791981604) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 872488965) (lf 3244303) (lf 1108013062084804712) (lf 872488965)) (node (lf 1026919682631049378) (lf 98966986276916) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 614467) (lf 7084360459103108497438) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 8265042170506912530496) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143932939) (lf 3375425) (lf 6493992581253686394892) (lf 42333143932939)) (node (lf 25841409253391) (lf 7379409277394614468624) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 116560312827956) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726061) (lf 9298276029010826690656) (lf 15906726061) (lf 15906726061))) (node (node (lf 11879456909) (lf 3342711) (lf 7674593213570546450452) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 7527172381168909221904) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1089988771796639890) (lf 7379562415175108132908) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 112434676557187077582389300) (lf 1130494775464869902) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1515669) (lf 10940039198) (lf 8781587024572645507120) (lf 1515669)) (node (lf 94905178124558540946620442) (lf 9297969746852769595420) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 9150539919346505515054) (lf 1810525) (lf 1810525)) (node (lf 8121131065) (lf 1044926383417786406) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 13221601413) (lf 3391773) (lf 6789032397843495747592) (lf 13221601413)) (node (lf 1035927981061849222) (lf 1135012667535679552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026937276696404100) (lf 9298023791147809767454) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16443547813) (lf 9298122889031309770816) (lf 16443547813) (lf 16443547813))) (node (node (lf 7526974222789667537028) (lf 3260753) (lf 8707800028486463782924) (lf 7526974222789667537028)) (node (lf 105015105872015) (lf 138548129792016) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 117660629778496) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438324271) (lf 792718755695558664) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1220629) (lf 3244417) (lf 7674593214670058078230) (lf 1220629)) (node (lf 65425170178103) (lf 8265105194513416765456) (lf 65425170178103) (lf 65425170178103)) (node (lf 1098999269653364884) (lf 8265060173910305767468) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664461525) (lf 1130494775867523092) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85837127663780156267462668) (lf 12886237248) (lf 9003056050843736145988) (lf 85837127663780156267462668)) (node (lf 9224227824150015983770) (lf 7822320292945868685340) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 7527136372163099492404) (lf 16980353237) (lf 16980353237)) (node (lf 1040507) (lf 1044931880975925296) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 9076473698983914684424) (lf 11208351879)) (node (lf 26941055082509) (lf 1008922871206674499) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 9298122870339612098590) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1008916276150272072) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671480971) (lf 3539291) (lf 9076473702282449567758) (lf 10671480971)) (node (lf 1369129474381414416) (lf 7822203192758487072784) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1712209) (lf 13691240524) (lf 1712209) (lf 1712209)) (node (lf 16040927441) (lf 1107970729612066824) (lf 16040927441) (lf 16040927441))) (node (node (lf 12147925125) (lf 864770297789153296) (lf 8781442902787499622436) (lf 12147925125)) (node (lf 135801968418983) (lf 9297870667660967264284) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510272585) (lf 1116987274044571692) (lf 6510272585) (lf 6510272585)) (node (lf 113039213253971786519593014) (lf 747682760361295894) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 8191210140077751713934) (lf 900814494413422636) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 9150548916650155622428) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 963869284760207412) (lf 14967038111) (lf 14967038111)) (node (lf 8523849793) (lf 1062950677531951160) (lf 8523849793) (lf 8523849793))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1130533262801600592) (lf 1106053)) (node (lf 1368227) (lf 1116988376039227438) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 7084324430306089467934) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 918834387998048310) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3359031) (lf 6493893502061884063756) (lf 1138699)) (node (lf 130303739076749) (lf 6641530507245635469328) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 109962840309806) (lf 1925323) (lf 1925323)) (node (lf 15906726059) (lf 9150593983432754987092) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724190736521) (lf 3244399) (lf 7674674275065304383502) (lf 79724190736521)) (node (lf 31339638579237) (lf 8264961079325340647440) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724066449) (lf 9297942734051098345516) (lf 114912724066449) (lf 114912724066449)) (node (lf 16309182643) (lf 1062934733606715404) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 783712101566103580) (lf 8707800042780114944038) (lf 14429642887)) (node (lf 12953526455) (lf 9150359765465805717532) (lf 12953526455) (lf 12953526455)) (node (lf 2056413) (lf 9298023799943902789678) (lf 2056413) (lf 2056413)) (node (lf 8121147509) (lf 1130517866685792292) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 1409392645) (lf 3408145) (lf 1099008061853302892) (lf 1409392645)) (node (lf 1368103) (lf 1116992771199623222) (lf 1368103) (lf 1368103)) (node (lf 97926681115943860034904130) (lf 8264952079822667284510) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693605) (lf 7896125303430559924288) (lf 7315693605) (lf 7315693605))) (node (node (lf 42333143965709) (lf 3195205) (lf 7231871351402665394188) (lf 42333143965709)) (node (lf 61026049777679) (lf 9297870661063897497616) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 12080627764) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980484325) (lf 107762542403652) (lf 16980484325) (lf 16980484325))) (node (node (lf 114910844559497) (lf 3391869) (lf 7231952420594004721684) (lf 114910844559497)) (node (lf 101716973625493) (lf 900799098767605776) (lf 101716973625493) (lf 101716973625493)) (node (lf 7852433477) (lf 8265006130714777223212) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028083) (lf 936833944174329870) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269787) (lf 900806791725080606) (lf 7674728341350577111096) (lf 1269787)) (node (lf 1548443) (lf 8264961085922410414108) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 9150548926545760272430) (lf 6510321693) (lf 6510321693)) (node (lf 8121032761) (lf 1071947981182058534) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 7231862348606289805445) (lf 3522845) (lf 5460875831733246869512) (lf 7231862348606289805445)) (node (lf 7181033515) (lf 954873077803057219) (lf 7181033515) (lf 7181033515)) (node (lf 1646727) (lf 900806795349000222) (lf 1646727) (lf 1646727)) (node (lf 7449944167) (lf 1008911878103760960) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046286980976582788) (lf 3424597) (lf 5534689832924518449166) (lf 7527046286980976582788)) (node (lf 8781442908838841073806) (lf 7084324422609508073488) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898083468) (lf 12885934144) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1648378493627318318) (lf 882790748243132424) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 46732801187861) (lf 702640711203520528) (lf 7674674279463350894614) (lf 46732801187861)) (node (lf 30239992635415) (lf 9150593946049359642640) (lf 30239992635415) (lf 30239992635415)) (node (lf 7986667603) (lf 7896161321232462676012) (lf 7986667603) (lf 7986667603)) (node (lf 9298276040563618513076) (lf 1130511268542185492) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14832345229) (lf 15033720928) (lf 9076861048134287851600) (lf 14832345229)) (node (lf 4362575901) (lf 7822338307344378200092) (lf 4362575901) (lf 4362575901)) (node (lf 16980353181) (lf 9150449850652492824628) (lf 16980353181) (lf 16980353181)) (node (lf 2072701) (lf 1071953478740197424) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1368199) (lf 3260711) (lf 6789194527430081380360) (lf 1368199)) (node (lf 90671650296583557193433100) (lf 117656200593475) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028745) (lf 1008893186406088734) (lf 7047028745) (lf 7047028745)) (node (lf 1908841) (lf 7896161338824648720460) (lf 1908841) (lf 1908841))) (node (node (lf 11745353871) (lf 3195235) (lf 7674584203072756809742) (lf 11745353871)) (node (lf 11879702673) (lf 9297942718657935556624) (lf 11879702673) (lf 11879702673)) (node (lf 53331750363153) (lf 14228111444) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906709681) (lf 1130484879725854732) (lf 15906709681) (lf 15906709681))) (node (node (lf 1237015) (lf 954852740864573456) (lf 7674674287159932289060) (lf 1237015)) (node (lf 7010591510958326464662) (lf 100066027552796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967253) (lf 7822230230848925761582) (lf 8120967253) (lf 8120967253)) (node (lf 136905775538391) (lf 936833944711200790) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1581215) (lf 954857684640227372) (lf 1581215) (lf 1581215)) (node (lf 16980091053) (lf 9298167905236374257692) (lf 16980091053) (lf 16980091053)) (node (lf 15101305041) (lf 9298276004821570879540) (lf 15101305041) (lf 15101305041)) (node (lf 8389599329) (lf 1130538758749208632) (lf 8389599329) (lf 8389599329)))))) (node (node (node (node (node (lf 155653) (lf 1729451534465302592) (lf 1062957274601717828) (lf 155653)) (node (lf 1581213) (lf 1135001675037114412) (lf 1581213) (lf 1581213)) (node (lf 4362592287) (lf 94568603549726) (lf 4362592287) (lf 4362592287)) (node (lf 827459) (lf 7822284278442500816950) (lf 827459) (lf 827459))) (node (node (lf 9740205138888510980100) (lf 3457325) (lf 7674728314962298044424) (lf 9740205138888510980100)) (node (lf 90673421238059478307602444) (lf 123156242088032) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027399305) (lf 98967589650476) (lf 14027399305) (lf 14027399305)) (node (lf 1621361843598311496) (lf 8265105227498765598796) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 44531361898509) (lf 3228009) (lf 8560036925811680657422) (lf 44531361898509)) (node (lf 1466419) (lf 7527082309176361648144) (lf 1466419) (lf 1466419)) (node (lf 1513262256791027728) (lf 136354475212896) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1071986469257216176) (lf 792718755963994124) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10256632915856606773254) (lf 1116971880478433296) (lf 8781587017975575740452) (lf 10256632915856606773254)) (node (lf 1515577) (lf 123155772080156) (lf 1515577) (lf 1515577)) (node (lf 1549304248285167688) (lf 810743598894448686) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 135805995245751) (lf 1130534358420930582) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1204359) (lf 3227913) (lf 1107999867945271376) (lf 1204359)) (node (lf 10773132750418740527108) (lf 864790095440904244) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362543153) (lf 9297933719155262193694) (lf 4362543153) (lf 4362543153)) (node (lf 1990891) (lf 9298167919530025418806) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3309881) (lf 6493920523659648335884) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 7895909104260166680592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710733) (lf 136351119769646) (lf 59928551710733) (lf 59928551710733)) (node (lf 59930162339885) (lf 1135023662786642004) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 97316511015049) (lf 3195253) (lf 9076734911060837531662) (lf 97316511015049)) (node (lf 31339638464533) (lf 7527136352371890192400) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206673) (lf 9297969755648862617644) (lf 15101206673) (lf 15101206673)) (node (lf 68727329415221) (lf 1107970729880502284) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237141) (lf 900805692213452828) (lf 7231952435987167510576) (lf 1237141)) (node (lf 16711622837) (lf 8264925057125391384604) (lf 16711622837) (lf 16711622837)) (node (lf 1826971) (lf 9150485876150976970798) (lf 1826971) (lf 1826971)) (node (lf 8121147497) (lf 792724804284579878) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 4630814725) (lf 3162391) (lf 1130538762238869612) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 954868685058244672) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747322053) (lf 9297978755151535980574) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 7896161332227578953792) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293049483) (lf 3375437) (lf 8707655913298387664908) (lf 95118293049483)) (node (lf 97318524510351) (lf 100065222246416) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323589) (lf 123157516910646) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 1130481580922486792) (lf 15906480301) (lf 15906480301))) (node (node (lf 3422740499) (lf 3539325) (lf 9076734914359372414996) (lf 3422740499)) (node (lf 9002857885867424759972) (lf 9298077826646756917264) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 7822320301741961707564) (lf 134704470319301) (lf 134704470319301)) (node (lf 134706483601589) (lf 1130533258372415502) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269907) (lf 86869874860062) (lf 8707800052675719594040) (lf 1269907)) (node (lf 2056383) (lf 7822284264148849655836) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 1008901982499110958) (lf 6241755165) (lf 6241755165)) (node (lf 136905708437736) (lf 1130538757541249062) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1543626759) (lf 3490079) (lf 7231763262812585050120) (lf 1543626759)) (node (lf 15772016811) (lf 954875276826345539) (lf 15772016811) (lf 15772016811)) (node (lf 126458200129670) (lf 7896161313535881281566) (lf 126458200129670) (lf 126458200129670)) (node (lf 7986798631) (lf 8265060189303468556360) (lf 7986798631) (lf 7986798631))) (node (node (lf 25839664226311) (lf 3277145) (lf 6124994650483552600078) (lf 25839664226311)) (node (lf 35737416622125) (lf 8264916043329066860560) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730767) (lf 136352864600136) (lf 16040730767) (lf 16040730767)) (node (lf 16040911023) (lf 1130531058946473992) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981059645553156100) (lf 774708755769425936) (lf 7231871364596804927524) (lf 10182981059645553156100)) (node (lf 93696104730988573316399126) (lf 1134986279391297552) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134423) (lf 9150548925446248644652) (lf 14430134423) (lf 14430134423)) (node (lf 2023543) (lf 1062934734143586324) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 1335422) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 918820094346887196) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 8265060178308352278580) (lf 6510338079) (lf 6510338079)) (node (lf 1139548161054572732) (lf 1130538758212337712) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 155655) (lf 3219847) (lf 1098986071620747332) (lf 155655)) (node (lf 1843393) (lf 810743601377476654) (lf 1843393) (lf 1843393)) (node (lf 8523341879) (lf 105563719991326) (lf 8523341879) (lf 8523341879)) (node (lf 843843) (lf 9298023804341949300790) (lf 843843) (lf 843843))) (node (node (lf 9731907719) (lf 3457327) (lf 9076680864566774104072) (lf 9731907719)) (node (lf 103915728511141) (lf 136350381621368) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595131529) (lf 116559775957036) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016101) (lf 9298167931624653324364) (lf 16712016101) (lf 16712016101))) (node (node (lf 26939175837705) (lf 3178861) (lf 6789194530728616263694) (lf 26939175837705)) (node (lf 12282405043) (lf 9150395787665754980368) (lf 12282405043) (lf 12282405043)) (node (lf 14027432081) (lf 16644030584) (lf 14027432081) (lf 14027432081)) (node (lf 1990771) (lf 882790748511567884) (lf 1990771) (lf 1990771))) (node (node (lf 10671546515) (lf 1134986279256612880) (lf 7674638259462424887334) (lf 10671546515)) (node (lf 66524816023605) (lf 6420241642551826022428) (lf 66524816023605) (lf 66524816023605)) (node (lf 1007709) (lf 819750798149206062) (lf 1007709) (lf 1007709)) (node (lf 1117028513516011702) (lf 792723704772952100) (lf 1117028513516011702) (lf 1117028513516011702)))) (node (node (node (lf 1335443) (lf 3195149) (lf 1071984265065775208) (lf 1335443)) (node (lf 99517413499013) (lf 963869282075697204) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953526449) (lf 8264925058224903012382) (lf 12953526449) (lf 12953526449)) (node (lf 1876069) (lf 7527172407557188288576) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3506491) (lf 9002677717688710758412) (lf 1155085)) (node (lf 26941189316623) (lf 702640715162943504) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162573) (lf 105565196386356) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429720636300764741676) (lf 9298276023513268551766) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9731940489) (lf 3228023) (lf 6493992585651732906004) (lf 9731940489)) (node (lf 93089501971846011145191444) (lf 9150449830861283524624) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916691) (lf 9150404810258172526636) (lf 14295916691) (lf 14295916691)) (node (lf 68727329300533) (lf 1130485979371716622) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1515671) (lf 1116978477548462108) (lf 7674728336952530599984) (lf 1515671)) (node (lf 499755) (lf 7527082315773431414812) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 918829989951537198) (lf 2056395) (lf 2056395)) (node (lf 991349) (lf 1130511269750145062) (lf 991349) (lf 991349)))) (node (node (node (lf 13221568645) (lf 3293463) (lf 5239505895649074839560) (lf 13221568645)) (node (lf 127005875364007) (lf 1008911876090257472) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276964864197) (lf 7896071241543333707806) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15906676933) (lf 954868682575216704) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835717) (lf 3539277) (lf 8707691942095406694412) (lf 112711552835717)) (node (lf 105015240155279) (lf 116557896908816) (lf 105015240155279) (lf 105015240155279)) (node (lf 121509793800333) (lf 109964048269376) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 738675560167014408) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013723795) (lf 3441023) (lf 7674584207470803320854) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 9150539902853831098384) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 900814491930394668) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205973) (lf 1130538755930636302) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10478164980977407000588) (lf 11678277678) (lf 8707800059272789360708) (lf 10478164980977407000588)) (node (lf 1400987) (lf 9298023790048298139676) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 7822239241346715402292) (lf 16980386013) (lf 16980386013)) (node (lf 136905708339384) (lf 1130511270421233712) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 7674512142180183867400) (lf 11208302727)) (node (lf 26941055131685) (lf 1135019264605519939) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 954849990877544478) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 963880279876485192) (lf 15638257831) (lf 15638257831))) (node (node (lf 81604190059559036492267526) (lf 3391835) (lf 7674521152677973508110) (lf 81604190059559036492267526)) (node (lf 1369129474381430828) (lf 7084333429808762830864) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1826959) (lf 123158993305676) (lf 1826959) (lf 1826959)) (node (lf 16040960233) (lf 1130534357481406472) (lf 16040960233) (lf 16040960233))) (node (node (lf 10537312389) (lf 810727102260609040) (lf 7674638258362913259556) (lf 10537312389)) (node (lf 135802102669479) (lf 7526983236581629083676) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510272597) (lf 9298167914032467279916) (lf 6510272597) (lf 6510272597)) (node (lf 69826975260727) (lf 1098963531162615828) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10551960982613777399830) (lf 819749701120606252) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 9298113862040845713436) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 8265096207105371308084) (lf 15101321431) (lf 15101321431)) (node (lf 115457101795695841518534718) (lf 1130517868027969592) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 1044949473161969744) (lf 286739)) (node (lf 319523) (lf 954858784151855150) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 136350046027806) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 9298059833138968330294) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13490004101) (lf 3244337) (lf 9076734907762302648328) (lf 13490004101)) (node (lf 130304007577741) (lf 138546921832515) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679563) (lf 11543756844) (lf 1679563) (lf 1679563)) (node (lf 1925227) (lf 1135019264740130892) (lf 1925227) (lf 1925227))) (node (node (lf 10035244958226898321416) (lf 3309933) (lf 8781442890692871716878) (lf 10035244958226898321416)) (node (lf 16308953267) (lf 7379517363785671557136) (lf 16308953267) (lf 16308953267)) (node (lf 1712273) (lf 7822203208151649861676) (lf 1712273) (lf 1712273)) (node (lf 16443662515) (lf 1044920335097200652) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282224791) (lf 10940022812) (lf 7674728331454972461094) (lf 12282224791)) (node (lf 106115288719541) (lf 7822194192156302082076) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 7896071250339426730030) (lf 1827037) (lf 1827037)) (node (lf 2039929) (lf 882795697320525860) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1409359877) (lf 3293455) (lf 1130538761970434152) (lf 1409359877)) (node (lf 1026915284114751620) (lf 98964502765620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 680003) (lf 7379508364282998194206) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 9150485886046581620800) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217674763) (lf 3408193) (lf 7231862344203410636812) (lf 42334217674763)) (node (lf 61026049810471) (lf 7822131135164449013776) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827885064449117683724) (lf 123157382692916) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639757) (lf 1117015861346893920) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14026940557) (lf 3449251) (lf 6789194534027151147028) (lf 14026940557)) (node (lf 101716973740197) (lf 7822320286348798918672) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 7527136367765052981292) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582258228) (lf 792718756098211854) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12416360585) (lf 774708756708950046) (lf 9002947953457562779696) (lf 12416360585)) (node (lf 1564861) (lf 810733703289798684) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 9298113871936450363438) (lf 6510321749) (lf 6510321749)) (node (lf 991337) (lf 1130531060959739942) (lf 991337) (lf 991337)))) (node (node (node (lf 11074183301) (lf 3440925) (lf 7231754255613330292744) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 105564056043584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276964839556) (lf 864777998329970718) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369543845) (lf 963875881829974080) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046280383705464964) (lf 3293521) (lf 9002947933666353479692) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 9664708624) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 123158187999296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438291503) (lf 1130500272620437512) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 29139004465171) (lf 3342721) (lf 7674638250666331865110) (lf 29139004465171)) (node (lf 31339772698647) (lf 9150548910053085855760) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 9150503889449974857772) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664461493) (lf 792718756500865044) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537312397) (lf 13423108168) (lf 9076861041537218084932) (lf 10537312397)) (node (lf 1548349) (lf 8265042150715703230492) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 7822284277342989189172) (lf 14832803997) (lf 14832803997)) (node (lf 2072827) (lf 1130531061630828592) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1171591) (lf 3162407) (lf 6493992579054663139336) (lf 1171591)) (node (lf 59926672416805) (lf 1135023662652096579) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047094345) (lf 963857190132301854) (lf 7047094345) (lf 7047094345)) (node (lf 2023655) (lf 9298276015816687157320) (lf 2023655) (lf 2023655))) (node (node (lf 11745222795) (lf 3318163) (lf 6125057700878335901710) (lf 11745222795)) (node (lf 106114751783085) (lf 7895990169053459496976) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 123159530176596) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040927409) (lf 1130538755527983112) (lf 16040927409) (lf 16040927409))) (node (node (lf 14295408773) (lf 900799095143424016) (lf 9002803831672416895012) (lf 14295408773)) (node (lf 105015642742935) (lf 711654511487467548) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967255) (lf 1135001672554086444) (lf 8120967255) (lf 8120967255)) (node (lf 113039213253971786519461942) (lf 792718756635082774) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1302685) (lf 900814488306475052) (lf 1302685) (lf 1302685)) (node (lf 12685058205) (lf 9298122869240100470812) (lf 12685058205) (lf 12685058205)) (node (lf 1826975) (lf 9150593965840568942644) (lf 1826975) (lf 1826975)) (node (lf 8523817057) (lf 1130533261190987832) (lf 8523817057) (lf 8523817057))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1071971070926241872) (lf 1138821)) (node (lf 1400995) (lf 1135002774548742190) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 7527046288075924013086) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 954863185017077814) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 3424567) (lf 7231763265011608305676) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 7084252365015470014480) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663115) (lf 112161863598126) (lf 1663115) (lf 1663115)) (node (lf 9224444023324234301610) (lf 9298167936022699835476) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956877) (lf 3260783) (lf 7674728318260832927758) (lf 9731956877)) (node (lf 31339638579221) (lf 9150404794865009737744) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101206733) (lf 783720901618548780) (lf 15101206733) (lf 15101206733)) (node (lf 9224480056519836713138) (lf 1130533258238197772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429905047) (lf 810737553593761820) (lf 8781587019075087368230) (lf 14429905047)) (node (lf 136902151184567) (lf 9297933718055750565916) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810587) (lf 864786794422992942) (lf 1810587) (lf 1810587)) (node (lf 66528440393785) (lf 1044925283906158628) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 2483134469) (lf 3457297) (lf 1130537662727225452) (lf 2483134469)) (node (lf 30239724199943) (lf 1135007172595253302) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926090784102505085681668) (lf 9150395795362336374814) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 8265060184905422045248) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217707533) (lf 3227973) (lf 7674593209172499939340) (lf 42334217707533)) (node (lf 91276186993368266130636814) (lf 711647914417700880) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912724082885) (lf 105565330604086) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 129752774959212) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 3416479) (lf 7674674278363839266836) (lf 14027202705)) (node (lf 134702591025317) (lf 7822338300747308433424) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704818709) (lf 9150449846254446313516) (lf 5704818709) (lf 5704818709)) (node (lf 136905641320661) (lf 1130517865209397262) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 237595) (lf 954849988058832926) (lf 8707746009480191049784) (lf 237595)) (node (lf 2056381) (lf 9297978754052024352796) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 9298122879135705120814) (lf 6241820749) (lf 6241820749)) (node (lf 136905775554793) (lf 1130534359494672422) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1105927) (lf 3359007) (lf 5534662808028219293704) (lf 1105927)) (node (lf 11745468587) (lf 963880277192015939) (lf 11745468587) (lf 11745468587)) (node (lf 15503909065) (lf 8265060166213724373022) (lf 15503909065) (lf 15503909065)) (node (lf 7986815079) (lf 9298276011418640646208) (lf 7986815079) (lf 7986815079))) (node (node (lf 1171471) (lf 3424599) (lf 6124985643284297842702) (lf 1171471)) (node (lf 8781505959783715651726) (lf 7379472327789397770256) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712331) (lf 112163608428616) (lf 1712331) (lf 1712331)) (node (lf 1648386740300070958) (lf 1130511267736879112) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 10182836931262867980292) (lf 711647910458277904) (lf 9076680872263355498518) (lf 10182836931262867980292)) (node (lf 65424633159703) (lf 9298167898639304491024) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376054807) (lf 8265096202707324796972) (lf 6376054807) (lf 6376054807)) (node (lf 9298276040563618382004) (lf 936833944576983060) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14832607389) (lf 16643981347) (lf 9076861061328427384936) (lf 14832607389)) (node (lf 8389140541) (lf 7896125283639350624284) (lf 8389140541) (lf 8389140541)) (node (lf 9298167940976408625308) (lf 9298023803242437673012) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8389566573) (lf 1130534360165761072) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1122313) (lf 3309863) (lf 7231916385199915925512) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 1117015863829921888) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399365) (lf 9298275992726942973982) (lf 14027399365) (lf 14027399365)) (node (lf 13282196222757368004680) (lf 8265096220299510841420) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 6420178585566483398790) (lf 3228003) (lf 6494001589552452780046) (lf 6420178585566483398790)) (node (lf 12953460909) (lf 783705508455759888) (lf 12953460909) (lf 12953460909)) (node (lf 1513262256791060552) (lf 123159664394326) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 15906513073) (lf 698140415009931276) (lf 15906513073) (lf 15906513073))) (node (node (lf 30238650327059) (lf 954842291477438480) (lf 7674728330355460833316) (lf 30238650327059)) (node (lf 9076653869361651925158) (lf 105563585773596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120868937) (lf 7896017207143898185774) (lf 8120868937) (lf 8120868937)) (node (lf 136905775538359) (lf 1130517865746268182) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1843359) (lf 1008900885470511148) (lf 1843359) (lf 1843359)) (node (lf 16980091037) (lf 1008892086894460956) (lf 16980091037) (lf 16980091037)) (node (lf 123709958095056) (lf 1116991672091082804) (lf 123709958095056) (lf 123709958095056)) (node (lf 8389599297) (lf 936856485035114564) (lf 8389599297) (lf 8389599297)))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 1130533261996294212) (lf 286725)) (node (lf 1843357) (lf 1135001672419401772) (lf 1843357) (lf 1843357)) (node (lf 8523358271) (lf 95668115193886) (lf 8523358271) (lf 8523358271)) (node (lf 827427) (lf 7896071254737473241142) (lf 827427) (lf 827427))) (node (node (lf 1188989884648439812) (lf 3506477) (lf 8560172030501967134728) (lf 1188989884648439812)) (node (lf 97318390292645) (lf 123153758814275) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638012041) (lf 105564659515436) (lf 15638012041) (lf 15638012041)) (node (lf 1621361843598295112) (lf 9298122895628379537484) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 26939175854089) (lf 3260777) (lf 8707610878401625505806) (lf 26939175854089)) (node (lf 3691421747) (lf 7822230214356251344912) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 138553498501216) (lf 14027432137) (lf 14027432137)) (node (lf 130857723101360) (lf 792710508485935116) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 10256777031044682629126) (lf 1116982327450206224) (lf 9002947946860493013028) (lf 10256777031044682629126)) (node (lf 35737953558581) (lf 136349911810076) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549304248956272712) (lf 7084369475098456277038) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 135805189939383) (lf 1107970730551590934) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1335431) (lf 3260681) (lf 1130538760359821392) (lf 1335431)) (node (lf 10773348923200854310916) (lf 864790088998453300) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11806208975238779568176) (lf 774706005782396958) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 1008906380545622070) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3359035) (lf 7231790286609372577804) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 8264843985735028801552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132727140421) (lf 138550143057966) (lf 51132727140421) (lf 51132727140421)) (node (lf 68726792233005) (lf 9150593984532266614870) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114908697059465) (lf 3309941) (lf 9076861011850404134926) (lf 114908697059465)) (node (lf 64325255864357) (lf 7822284257551779889168) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 810742499382820908) (lf 5839167571) (lf 5839167571)) (node (lf 68727597867093) (lf 1130538755796418572) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10134659209) (lf 954848888547205148) (lf 7674674293757002055728) (lf 10134659209)) (node (lf 16711688377) (lf 9297942725255005323292) (lf 16711688377) (lf 16711688377)) (node (lf 1728715) (lf 9298059828740921819182) (lf 1728715) (lf 1728715)) (node (lf 66528440295481) (lf 1130500274633703462) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 9463472261) (lf 3211543) (lf 1130537662861443182) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 954868679756505152) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907840344261) (lf 819742002056183838) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 8265096213702441074752) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787525) (lf 3391821) (lf 9002803818478277361676) (lf 112709673787525)) (node (lf 105015240155303) (lf 105562780467216) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724033677) (lf 136351656640566) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 698139315229851656) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10134659219) (lf 3359103) (lf 9076861015148939018260) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 918813497277120528) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 7896107278036934131756) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028069) (lf 1071941932995690510) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269899) (lf 11543085091) (lf 9002947957855609290808) (lf 1269899)) (node (lf 1466539) (lf 7896071240443822080028) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 9298276001523035996206) (lf 8389369885) (lf 8389369885)) (node (lf 1121531563521933496) (lf 828759098861748272) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2617368583) (lf 3522847) (lf 7674485120582419595272) (lf 2617368583)) (node (lf 15771984011) (lf 963882476215304259) (lf 15771984011) (lf 15771984011)) (node (lf 1646665) (lf 8265096195010743402526) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 9150539933640156676168) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603766799) (lf 3293529) (lf 6493929531958414721038) (lf 25840603766799)) (node (lf 26941189365777) (lf 9150359758868735950864) (lf 26941189365777) (lf 26941189365777)) (node (lf 1958091) (lf 138551887888456) (lf 1958091) (lf 1958091)) (node (lf 1958063) (lf 1062934733338279944) (lf 1958063) (lf 1958063))) (node (node (lf 10537312403) (lf 774698305241579536) (lf 7674593222366639472676) (lf 10537312403)) (node (lf 101717107957927) (lf 86871887822876) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577716439) (lf 9298122878036193493036) (lf 16577716439) (lf 16577716439)) (node (lf 69827109511255) (lf 1130533258775068692) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 34636696838159) (lf 1032259) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389107757) (lf 7896161312436369653788) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 9150503893848021368884) (lf 8523604055) (lf 8523604055)) (node (lf 1139548160517701820) (lf 882806692436803640) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 286727) (lf 3260675) (lf 1130537660042870852) (lf 286727)) (node (lf 1008911880251736208) (lf 819750800632234030) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 4228243487) (lf 116558836432926) (lf 4228243487) (lf 4228243487)) (node (lf 942187) (lf 864791192469504054) (lf 942187) (lf 942187))) (node (node (lf 13490004103) (lf 3506479) (lf 8560226073697495678984) (lf 13490004103)) (node (lf 97318390243469) (lf 136347898544195) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249731208) (lf 123156845821996) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638241481) (lf 1008918475173527628) (lf 15638241481) (lf 15638241481))) (node (node (lf 44531361882121) (lf 3195245) (lf 7674638246268285353998) (lf 44531361882121)) (node (lf 12148170899) (lf 9297969740255699828752) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 16912466044) (lf 15101206729) (lf 15101206729)) (node (lf 7986913395) (lf 1130511268005314572) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282159251) (lf 89619862372368) (lf 9076590809066900946982) (lf 12282159251)) (node (lf 1405189058262908980) (lf 7084324429206577840156) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1007711) (lf 7379562416274619760686) (lf 1007711) (lf 1007711)) (node (lf 9150697582724241866934) (lf 792723702625468452) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 729663413244969092) (lf 3244301) (lf 1130534363923857512) (lf 729663413244969092)) (node (lf 125906229502117) (lf 1008905279020490804) (lf 125906229502117) (lf 125906229502117)) (node (lf 869299194305118384) (lf 9297942726354516951070) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315726437) (lf 7822320312737077985344) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944059559947) (lf 3522875) (lf 7231799293808627335180) (lf 15944059559947)) (node (lf 61026184060967) (lf 86871082516496) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 109963242962996) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484331) (lf 1117010363788755030) (lf 16980484331) (lf 16980484331))) (node (node (lf 97316510998665) (lf 3252619) (lf 7674584206371291693076) (lf 97316510998665)) (node (lf 93091568025198314593337380) (lf 9298023783451228373008) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 9297978762848117375020) (lf 16309215443) (lf 16309215443)) (node (lf 68727329169461) (lf 738675560569667598) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12416376969) (lf 1134992876326379548) (lf 8560226095687728234544) (lf 12416376969)) (node (lf 516147) (lf 8264952078723155656732) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 7896161322331974303790) (lf 1663131) (lf 1663131)) (node (lf 8121131113) (lf 936839992360697894) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 10000375941) (lf 3326231) (lf 5460866824533992112136) (lf 10000375941)) (node (lf 1035927981531652258) (lf 1116998268757762112) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 954875284611965060) (lf 8265006123018195828766) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15906676901) (lf 8265105220901695832128) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552966797) (lf 3211601) (lf 7674728317161321299980) (lf 112711552966797)) (node (lf 131403519221903) (lf 123154966773776) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886822541) (lf 112163071557696) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 747682759421771784) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161207443) (lf 3506559) (lf 6494001593950499291158) (lf 14161207443)) (node (lf 1499191) (lf 9298113855443775946768) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 7822338316140471222316) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641205941) (lf 738675560972320788) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10478164998020038606868) (lf 12080930868) (lf 9002947964452679057476) (lf 10478164998020038606868)) (node (lf 2056363) (lf 864776898818342940) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 8264961099116549947444) (lf 15101304989) (lf 15101304989)) (node (lf 136905574121656) (lf 936845489918836784) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 1122439) (lf 3260709) (lf 9076464691784659927048) (lf 1122439)) (node (lf 59926672416811) (lf 112158642372675) (lf 59926672416811) (lf 59926672416811)) (node (lf 7047028805) (lf 8265105202209998159902) (lf 7047028805) (lf 7047028805)) (node (lf 16577847527) (lf 9150593976835685220424) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961448974183116652550) (lf 3473755) (lf 8559964868217642598414) (lf 9961448974183116652550)) (node (lf 1369121227842879504) (lf 7379481334988652527632) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1958031) (lf 136353133035596) (lf 1958031) (lf 1958031)) (node (lf 16040960209) (lf 1098963530357309448) (lf 16040960209) (lf 16040960209))) (node (node (lf 12147990677) (lf 819744752043212816) (lf 8560081973902582349860) (lf 12147990677)) (node (lf 135802102669463) (lf 7895918118056491204636) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839167561) (lf 1008900882987483180) (lf 5839167561) (lf 5839167561)) (node (lf 69826975031351) (lf 1130537656821645332) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960982613777399822) (lf 864785697394393132) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559197) (lf 954848891365916700) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 9150539922645040398388) (lf 1843423) (lf 1843423)) (node (lf 8523849849) (lf 1044936279022436408) (lf 8523849849) (lf 8523849849))))) (node (node (node (node (lf 548883) (lf 3326211) (lf 1130531063778312272) (lf 548883)) (node (lf 417827) (lf 1008901984982138926) (lf 417827) (lf 417827)) (node (lf 12953575599) (lf 138549069316126) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 900819989488533558) (lf 1892581) (lf 1892581))) (node (node (lf 13490069641) (lf 3309873) (lf 8707908112678497615880) (lf 13490069641)) (node (lf 103915460010125) (lf 5829873768000938803216) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772262603) (lf 100067235512366) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 8265105231896812109908) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605750796) (lf 3162479) (lf 9076590795872761413646) (lf 10035389090457605750796)) (node (lf 8929043885775664726162) (lf 7822239221555506102288) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556937) (lf 7895990184446622285868) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577880275) (lf 1044912087619141644) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429708439) (lf 774708756574732316) (lf 9076680881059448520742) (lf 14429708439)) (node (lf 12416639157) (lf 7895981168451274506268) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 8265006131814288850990) (lf 1810643) (lf 1810643)) (node (lf 8121147509) (lf 936838887815544859) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 2483101701) (lf 3326223) (lf 1071986464089030764) (lf 2483101701)) (node (lf 1026919682161262724) (lf 1008906383028650038) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 7822230222052832739358) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 9298059838636526469184) (lf 7852630117) (lf 7852630117))) (node (node (lf 15944059559941) (lf 3547567) (lf 7674584201973245181964) (lf 15944059559941)) (node (lf 61026049810447) (lf 7895918111459421437968) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947084) (lf 136351522422836) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 1135030259856408672) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11879456905) (lf 3187075) (lf 7674638249566820237332) (lf 11879456905)) (node (lf 134702322573477) (lf 7896107262643771342864) (lf 134702322573477) (lf 134702322573477)) (node (lf 5704933445) (lf 7822284272944942678060) (lf 5704933445) (lf 5704933445)) (node (lf 112434528969722038816768052) (lf 882790748645785614) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1515657) (lf 864780749256523806) (lf 9076734929752535203888) (lf 1515657)) (node (lf 1548467) (lf 7084369465202851627036) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 954858786970566702) (lf 6510321741) (lf 6510321741)) (node (lf 8121032761) (lf 1062940781927301158) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 13221666949) (lf 3473693) (lf 7674476113383164837896) (lf 13221666949)) (node (lf 1400875) (lf 105561572532288) (lf 1400875) (lf 1400875)) (node (lf 1761481) (lf 9150485867354883948574) (lf 1761481) (lf 1761481)) (node (lf 9003074085041038983332) (lf 9150593972437638709312) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7527046286980976582794) (lf 3342673) (lf 9076734909961325903884) (lf 7527046286980976582794)) (node (lf 7010555477762724118670) (lf 6420241635954756255760) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132620) (lf 136352327729216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1648386740300103782) (lf 828747552714588168) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 46731190509587) (lf 1335363) (lf 9076590800270807924758) (lf 46731190509587)) (node (lf 65424767508519) (lf 9298122862643030704144) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653250196) (lf 9298077842039919706156) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664330421) (lf 1130504671472320532) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14832345237) (lf 13690830883) (lf 8707908152260916215888) (lf 14832345237)) (node (lf 4362575925) (lf 9298059818845317169180) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 7896071253637961613364) (lf 16980353229) (lf 16980353229)) (node (lf 2056435) (lf 1062946279485440048) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11208417415) (lf 3211559) (lf 7674584199774221926408) (lf 11208417415)) (node (lf 59926672416781) (lf 116556688949315) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436416009) (lf 9150593953745941037086) (lf 5436416009) (lf 5436416009)) (node (lf 16577781927) (lf 1117002667207360584) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671480967) (lf 3514795) (lf 6493992582353198022670) (lf 10671480967)) (node (lf 11879702701) (lf 8264925050528321617936) (lf 11879702701) (lf 11879702701)) (node (lf 44535388905489) (lf 136353669906516) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040730801) (lf 698136016963354636) (lf 16040730801) (lf 16040730801))) (node (node (lf 14295670933) (lf 900809545336029200) (lf 9076590807967389319204) (lf 14295670933)) (node (lf 135802505322663) (lf 94568469331996) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120885321) (lf 7084360467899201519662) (lf 8120885321) (lf 8120885321)) (node (lf 113038991888536552793096246) (lf 882790749182656534) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12953313437) (lf 918828892922937388) (lf 12953313437) (lf 12953313437)) (node (lf 16980091061) (lf 963856090620674076) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 9298167918430513791028) (lf 1843297) (lf 1843297)) (node (lf 8523817025) (lf 1130534360702631992) (lf 8523817025) (lf 8523817025))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1130534362313244752) (lf 1204357)) (node (lf 1466531) (lf 1135002771931029550) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 7895981169550786134046) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 8265105215404137693238) (lf 1925351) (lf 1925351))) (node (node (lf 2885804043) (lf 3178809) (lf 7674485122781442850828) (lf 2885804043)) (node (lf 8707709976289488486564) (lf 7379400270195359711248) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772246155) (lf 116559910174766) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 1008922873220038740) (lf 1941613) (lf 1941613))) (node (node (lf 97316511015053) (lf 3285391) (lf 8560226076996030562318) (lf 97316511015053)) (node (lf 29140480991253) (lf 9297978747454954586128) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432081) (lf 7084360466799689891884) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 1071941932861472780) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145171) (lf 819744752848519196) (lf 9002947947960004640806) (lf 118209782145171)) (node (lf 16711622839) (lf 774704906270769180) (lf 16711622839) (lf 16711622839)) (node (lf 1827027) (lf 7527172397661583638574) (lf 1827027) (lf 1827027)) (node (lf 8121147497) (lf 1062939682415673380) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 4630618117) (lf 3178773) (lf 1108015258624950299) (lf 4630618117)) (node (lf 56628540203047) (lf 900825483422752832) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681079912863791333380) (lf 9297969747952281223198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 9150503900445091135552) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217805837) (lf 3260741) (lf 6789194529629104635916) (lf 42334217805837)) (node (lf 91277957943850287122169894) (lf 94567664025616) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886871749) (lf 109963377180726) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676909) (lf 698134917183275016) (lf 15906676909) (lf 15906676909))) (node (node (lf 7674638247921714299016) (lf 3441021) (lf 7674728321559367811092) (lf 7674638247921714299016)) (node (lf 134702591025301) (lf 7896125277042280857616) (lf 134702591025301) (lf 134702591025301)) (node (lf 7852433429) (lf 9298023798844391161900) (lf 7852433429) (lf 7852433429)) (node (lf 136905641320629) (lf 1044920335231418382) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 253979) (lf 1008893184392585246) (lf 8781532985775163473976) (lf 253979)) (node (lf 1564851) (lf 819740902544556060) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 963865986225324078) (lf 8389369941) (lf 8389369941)) (node (lf 136905775554745) (lf 1098969578946330662) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1006706695) (lf 3408159) (lf 6124958618387998687240) (lf 1006706695)) (node (lf 11611234443) (lf 1008916274136809539) (lf 11611234443) (lf 11611234443)) (node (lf 14430052487) (lf 9150503881753393463326) (lf 14430052487) (lf 14430052487)) (node (lf 7047274535) (lf 1116998269160849472) (lf 7047274535) (lf 7047274535))) (node (node (lf 17043571204107) (lf 3178841) (lf 6493920524759159963662) (lf 17043571204107)) (node (lf 8781505959783715618958) (lf 7527046280379342618640) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1827025) (lf 116561655005256) (lf 1827025) (lf 1827025)) (node (lf 1958123) (lf 936833943771676680) (lf 1958123) (lf 1958123))) (node (node (lf 10182981046450943836164) (lf 9663963152) (lf 9076734915458884042774) (lf 10182981046450943836164)) (node (lf 93694038668630720082395158) (lf 1008885489824694288) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7986667543) (lf 9298113870836938735660) (lf 7986667543) (lf 7986667543)) (node (lf 9150688575524852891828) (lf 1130517865612050452) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 103914386137229) (lf 16644333688) (lf 9076897090125446414440) (lf 103914386137229)) (node (lf 4094074925) (lf 8265060165114212745244) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 864790092957876276) (lf 1826911) (lf 1826911)) (node (lf 114852565098911132447113276) (lf 1098975076504469552) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 40133315338247) (lf 3326247) (lf 7674638242969750470664) (lf 40133315338247)) (node (lf 90673421184014633310388236) (lf 1117015860944044099) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15638012101) (lf 1116979577463177246) (lf 15638012101) (lf 15638012101)) (node (lf 1621361843598311524) (lf 9150539935839179931724) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1187857) (lf 3309923) (lf 6789149494732342476814) (lf 1187857)) (node (lf 11879686289) (lf 6715425569931664982032) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632368042000) (lf 136353804124246) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15638077617) (lf 738675560435449868) (lf 15638077617) (lf 15638077617))) (node (node (lf 47830836371475) (lf 963849490866135056) (lf 8781532974780047196196) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 109961632350236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967241) (lf 8264952088618760306734) (lf 8120967241) (lf 8120967241)) (node (lf 136905775440087) (lf 1044920335768289302) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12953313425) (lf 1008900880973979692) (lf 12953313425) (lf 12953313425)) (node (lf 1564735) (lf 9298275991627431346204) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 1135006070600597556) (lf 843877) (lf 843877)) (node (lf 8389402689) (lf 1130517868833275972) (lf 8389402689) (lf 8389402689)))))))
set_option maxRecDepth 524288 in
private def p36558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43c3b6834f00c2018c02f805d249a45548a990ed247d49361a7806100c6017c92d90e483bb07742fd820ea343086402c802ea22314a42d8450788aa141c2294b7f864a2dfa883c16324ce22825bfc00f0002196c3dd863524a91db65bf834f021a043c03f80ff00c6017c02e876d247e441c8ca8faf22063ec40f880fd09d213b40d281ad003a00a48999193034615642b4856508ae46842d887a92222114c32886470f963392883c34f247e4934271910108fa06b487f926f08ca19d4335910b0f5249b23b6d26916fe0d3c086810f01fe018c02f805d220e46548c68faf22063ec40f882cd058a0b3c27484ed0eda068c00f814d029e0f4c2d8842b03ba083c2e585c908aa488c32387008edb018c087805f24d204345bf9107220603fc03f82a9232a069489981ad232607c48c682cf233a13b42748fb11f5e15642b4856508ae46842d887a9222249c48cd876d2332191c22685cb0bb20be410752718c9a132c22652238c9a132c22a51118a6a15249118329233d441e0d682a900fe018c02f805d2222138c88090ff08fa1384884926f08ca19d4335910b220a1ea43b686fd220d49be23e81ad21fe15a488587a90dfe49b63e68ce4a4d717442d85269869e496a911c00d0002488a933c9391081249e49b8916902b205449352659e923d1c2d852558d0608a4930890291f3195402c84508edb1984008800f0c5e1a5c3418901101223e448b86150eda1b62913c8f511812dfe5bf834f021e0184031805d244e495491f9152a4ab06940d6810f00fe03fc031805f00ba48fc8819133232607c407e8029034615642b4925d0f524682913c34f16fe489c030806300be017491f90e589c64392913c10d034a06b49139254a4bb14f4006800124b9488e0b192230b09498649c886aa44f01fc031805f00ba48fc27184e1244d497e2ac8584a4ab018c02f805d249b48fc888c4e321f9437e388878e96ff2dfc1a7810f00c2018c02f805d21be444487684e324a6439290ec65b0c66003c000921d0d0602f4485822710e720644395111a1be06940d6924d24aa043c03f806300be0174006800124b6440c8999193059e14f48ce9111233219ac23285590ad2497c8d0525b80ba494a92ac10f00fe03fc031805f00ba0034000845724a63ebc8818fb12266464c16681f1058a13b4274853d034605340a783d30b62077410785f70f72162492d9230a49b437c0d681a500fe018c02f805d09c613849299227a1fe4374884853d22221bfc8825135838e02aa88bc53d2221445616382c307a5437e086810f00c2017c926810d021e437c889c06300ba495286fc1ad034a445486f511180220004319865b0f76498286fc10d00fe018c02f805d09c643f488690df0cf214f423285590ad2445c3d49227095e02ec88991350df2444288ac1ad034a043403f805f0022000427184e10906443486f9111222a1eec29e86330cb64982931c63324c31a0c90c8440a4bf1ea492ec585244e496e4708939017621040af52518b0a48942205239920e453e48f88e49bdf0ca46f751358c6600440068001088222ec45f880d10222384421858502be1eec89a50eda1da0b248a94b7f821a043c03f80ad24722dfc05d914ea477172c24a850909a5453e20b834f00c2018c02e82f9247649748a7820d24a2496c6a9525d841a105c92e8495086e142c8aa84d3034a175c2e891370a7a35743f88d5ea4b71fc421783f11aad48ee03082f9069e018c02e925b1ab2453e12e83ed053a08648a7923aa4b7105c92d925d87da097414e821924ba48b48c6525d84ba492e271924aa4b7125421b8d4d0a0e455426981a50ba244dc29e8d60a29f06b48a752598b8e16ec6b652578052068a928c1ad1392453e916914e96ff48e41a7810d021e01fc031805d040a49445bf9255a31a494e10d922c96ff08142888b7ea477105c91d525185ea2dda927c66d04a548e6086810f00fe02e405e9238a49b4554873c4e321cd48e61028b7f00c20be42888011001a00048aa81a5226e14f40af92390879492e27082dca49302ac017524781f60b720bac16b02ea00ba922c4e31f9d490e2e88550a48317442ab523f843619e412a523d917624e4450523b87da10ba417c92f105d487632d921ca47322fc91bc91f108524464978910a46b1c443ac5223a44621024a9c92f12a548ce3ea87e6a46300440008589244a10f2917c939117548b633c825291bb244449788bc910724f4441481b9036237290fd21f18aa08145ba521f83f6487a915c8c111ea21c2914c3ed2415489e0088001087a1614912c8bb244724e44705221913224d442a521f83ea2f3a90ec011000218cc21f921b8d06486645d89391205485e3898532927f226449a893ea42b097416c52138c2e1e2a908c81f1285483e1e382e0a41b087410f83d2a4170974151520987720b62903c7d507f61b343f4481d903a20f408b5205916a480e49e885292ef25dc0175201819a08b415251ff861a47f612e83f307a547ee0de85c7039d47e63288452a3ef21a48fac93710e947ce40488f90c292236491888c9117252444551f1828e00ba8f7c5290aa524ee49e893a916722cc42ec94910b9219647b8864928f25244a351ed920224dc47c481f903e21628f5c1bd017207448f4c11723cf214c49e883aa3cb47946aa80bb15cd479605c80bf1685) (ReplayFast.packedGroup 6 0x43c624090f0a56714a42b552b18e22194431552af836244ba956c53d08814aae0308189000a021a954c04f254f07548f652a586ba4a52951c8b1121619fa950c037006642da94fc909010e4a7647a8828870719d4037846487030e041df8382a537011c08d9230a53314a42aa52978c8a1f0c34950e38426438a94ac215250d4a4e10a8357048e4a4687f8684a51f21e4419c92f10654a3610a928b848a4a2688b8086a50f197c0348246a50b1c443df878ea50708540a18355048e062443d834d923e212a1a4c34d076e0d22916c07b24594a060b885d50aa549fe30a877111f624e44954d259a4a37741f38d1e9a4b0f741eb83d91a4949f693c927b8ffe1fe468752799a0e1fcc684476384320144118475d8ec6186c3ae5277928222164918884a4eb1ca43958e4a911322dc444526f84b20b02936c6550471498e2a385b0a4b7028c06852538e221d6a8e3c41b06f5470e8e39253238e470a929c7b323b14946458890a844f084c01e8279044d471e3dd87af238d48f605180fca463028c06a47918e221d7a3c6c78d0c421e4290ec21b242f19dc12a44bb882e12ea4a8c5c90b961152457c951076622dc457494d86c6253444ec935113947b605180d2a36f071c0e080d2a33f14ac38e519d927224928ccc21d04be00ba8cac357048d4636013862aa2ab0eec1e6829ca2a7086c339862aa26f091c88bd1f510414166088811320b12d3e5a78b0f0e4e2c1a5a7c7290e562d3a885c08510d721ac884c939104544164828895925e2252881c6812203091487fd1f51201235647a88d4a1eb24dc44850f384ba0b5a46dc93511b543c602684528e2f18ac3eb87170b6143be02b8452a1db00644348937100d08ae109922b045543ae218843ea1d316742d784d29033206446150e78426089a389c7d70e254396218863308d610fa389c7130b61438e1928635008208a2870c63308de1a0a86fc38f10ea24dc44f40a984ba02a407e50dd8eae1f9206dc1970be607ca06bc0d7003a036a86dc4f9022d3cf634885190e15162e3a987410c5512ee12e82f505b912d625a858b09751f9e2eb87e69e5b1f543f287e70e22192c3154f2b8432012c329833d046d203602b844e9017208c404c019101a202a163c01100024942161c56910110a66323844c83bb18d4113414d84360dac129407f829a0434087806100c6017c02e807f22aa454c87680ab843619e4128407f829a0184031805f21ca01fc0a6806100be138c27090f080ff19e410d805d04a23cf40a6806100be0174164807f24a61bfc87787bb21d20db43cf90f280ff3cf4164814d00fe018402f925b01560db40d9839f21e6436c6728661090611f487790eb0a7a0a62055cf3d0592496c0a6805f00c201f426e84df037202ac37f90ee8157053402f806105923cac16381f3015a0b0c0558f2d043601fc07f805d03ba00bc02b805521ba43aa0eec2c3058e0c4c0a591150856077286ed21d21c53cf60a6810d00c2017c8734b7f8a8a15242d849298bee083a408c21b0cda0942404c37921bd1db632d8684859b227c4518809102224a448382c58eee180c341429980220004931414d85321db4087807f00c6017c0d68f3d21ba440c8c987b903e206b48c981a522663ec47d780ff015a017487084e909de05348cc866b08ca11fc8ca923d0a7a459c88382190c920c6411b8233003a007c143828d052203f40d1869d059a18ac18a83d2829b13bc8ce8fb11f5e01745bf911722ce465410c80590caa43d407e91a1059a0b140a691ed07a543d6277919d222e46545bf91670caa016410c84ed09d200a405490ff21ea116447c84530ba2135a87fc65500b208647d88faf052208e418c91070a6a14fc911919f242e16c287ad19d1f62466c34e9136a1c3067422b8cbea1bb06b414c806300be017427190ff21ba1ea43dd910b220a15a488950dd8532017c03184e3035a43fc0d290dd00fe017487084e12212444c8828b7f222e43d4880821908fa016432a846519ca141c11b867522431d443e55113890643f63358464a1c30a6402f806309c6069486e8f3d00fe156492e926f220107762d881dd07a53cf614c810d021e018c02f90fd09c6463214cd25b053249b433c821b0eda043c03f805d236e094402f8379224a0dac88d87a9034a438479e8f3b0cf201740ce846506e2086c16591152242444c23f911d247a14f487d91070c920a3418c8232a227017c03e911f091e444c87d865500b247b61468234a36f19e410d805d23670b2412851378c561c3432d8011001e1a5c317861523da1a12889c1a516fe438214cd26d0cf2086c3b6810d021e01fc02f910f222646b492d836b06f20dd41b891b7234e3f3c7e8805d034a06740c7913708ca1ea4277847f236646bc3308b7f22da195402c91a101520f4c38286850532241c11c88110632228c1c751138cf2086c02e8251021e017c086926d221e07c47e78fd10cf2086c3b6807f01fe01f416882d322260dac1bc8371234e46dc1e9843700ba06940ce913708ca14f43d4848f247a45b43249107063208cc1fc829907da083c8d885f7095e48c2883c00d0002441c1c75113a4da04340879112a4db017492d8679033a49b2939c21b04a549b62888464a47b190400880010a7a0c94220923d071d49a68f28be1017a2e6a92ac907249b247c451476d821a)) (q (ReplayFast.packedGroup 6 0xd489752a78be216c292fc6691f363e6410d825104a64c741b9837922fa4534218803900c2021c411893911764b9495c8441232a461c29a916d0c8a1c443ac83f72229465601c8431021a42dc21f8441094214f48979137809e03fc08392a721f50dd60ea804f01a502268c0808906e91de698e917d0df618e48c140898c0e180c2ff93070f2a46548c1925f23121de48b38063226e45ec3e191870cd6022431e882b22fa22c423f893308ca15643b887eb261144de0318357226d1de6983877925be45ea3bcd19523064c1c348877915924c2e1048ccca4bf4c1c3ca862d0cd21ef48c3863d011645f441588b111d211fc92f5195a60e1e5430386030bfe18dc31c918722fa1ef43e1918922f6022c4158829116223d4499887d08fe4c2c8b3806323294c2e10d866d08ca15649858776a60f4c1c9889328a62b10941c853078bfe4ca4303930722ce018c98a53078cd64ca410d86fb22da4c1c994808b105223d444b88a5043619ac3bc92dd05521ee412a834f07214cae1b9837707a54ca68c18639264f4c748be5325869e1e2a98cc06126314c8e4588932a6431bec8b6531f927223ec30a4815902a230236cc7eb0db14c76335847f2637191c349531980724c5e95c92e7a212020a96bc00301dd1c36323917c835306a48974289809e04cc0ea80a505120342308c70d0c2a1bd496b4375a3020dd432186110f2a4b9c8bd87c3230e4b7c8b380630112208c4158939116222ec47492b6a5bf19ac10d92dea5cf18443ca86430116208c4158829127222c447a88bb11d221f49739167042a018c95b91870f7a4c348c452b78cd6497c23f917d086200e495b525f88ca4bec92f52e78cd6086c9738252a5f714d497d52e78c22022c41488f5114a1e541a792e6a5df19ac97782528c2318449885315811220a447a887d25da0912989d18509de43ea988d1890dda46143f587a11a194c3e10a8063261b19948ca530b869e094a045c0890002022a973c77907211846973916700c602244158829116223d4490887d0dda1bec8c2916d0cc6184415786daa6131bb48c252e78cd6086c9739307a2f64bce1b68252a5cf4b9c000806101164534411856906f224e445d92f2a5cf086c3dc92e724594c162128392a5cf02244108937108a20a447a88a5105622c44748823127222ec1c2807d069e0de48a6838f06324b9c8be843125c94c06218803908814bb637686fb2602461296fc39f04a528ee8c287eb1a191de637d92de86eb46048c1837522ce018c3bc917b0112208c49c892525da4ba43e087c32312461c38787dd0e6214d429d853f22fa28ec89752e9a5da208c49c88bb25d24c1467250efa1de0abc8c252ed904624e445d879525d20d3c976930588fe45f42188039088214f4971912f23120d74981c1a922994bb633592ed23121e6c94b9186a6030abc8b652ed8f2a1e2c38887ad230d4b8e21892e2a5d3018c10a882911ea21f412382410cc643bc8c252e38072110495c853d25ca461c19f912ea1df13bc87d82ad1c271bd48b6477980c619ac0448823105224e447a88bb124a21f445287b90ef2384c1aa8357229a46242b492ec9c270854123838f0c1619948c487bd230e1f741948731225e14d429d917d147711fc32390ee8ef31de40318089104624e445d882911ea21f43dc88a525c6453451d8357231215a49794a3b80c608541238a3b071e384c332831908fe4624972917ca5c7018c0448823127222ec41488f50f72208449b8845114a20ac45888e906aa0e3c18c92e88ef3018c0448823127222ec41488f510fa1ee445282150cd60d3c3bc8247071e453430686650632462497792f525ca4b8a97fc34f06aa4bcc97ec56922990dd6335821b06ea45ec0a6914d04a601841a7836d01124624410855f126e21140c48143036644ba1bac21b23060dd491652fb8a7614fc8be90ef225d4be6901885ea5ef20a447a889725b94bce33584650f1e11fc388917d25d6461a1bac21b0cd60d3c3dc8779229a0dc41ba92f322fa11fc97a52f380724bcc0459109a21222ea97ac19d08c94bce7cd8f99086200e4220843f0a7a022c29a84af225e20a485b814711ea013c452802f071e029418c83d325e3077c0bc4779869e01840448823105620a44108939116223d449b88bb11d224cc452884507220e3c18c92e925de46242af85870ff21dd63bc860b0ee94bbe335878325db1ef4232918708fe45f4975c03925714ba6030838500fa4b9c8be84310072110421f92e50a6a14f42579189225e42dc2af804f031205040ea8178a5cf05ec335847f08ca2ce42ac81b90b0a062410180570a6a05040bc52e58072110495c8535230e19143c852e388fe45f2970c66d02994b7e212916ca5bb109417852db842a0d5489bd13701114b661568244a5af1a5c8c252d5873e33fa969c2cb10214b36966806f20ed4b463da8682a59b11ec96652a3a54621fa966d18300ba01ec03c9167229a197c966912f006a4b3e9638086a59b4b2c0d9917aa597197c1aa87bb252a43fc95f52c9926e208404352c7905622c44858680a58b0a4c14483d2a58716842684295852a035425084cf22fa00e421f52c18036008c31791830c660a548be84cf01a94afe3178682a56b00d495a52bd83be496a308c6110c124aee1578244a57310c431e92b78a76110295ac1a5225d) (q (ReplayFast.packedGroup 6 0x1ea498e869322fa19148c3853b1cce069c94c50f5836e45ec8a68487249e459c1aa90f4a49f45ec335848708ca1b64349917d0c8a461c3d9853b1cce06c494c4557a2ce086c92745558aaa165c2ab52b7828614f40c48585109e22c447452578312050c9575241836e41da87acac91bc3459c09b812322da43ec1568cbf1936471c20d83c705ad28ee91e90fa925b0ca46f0478fa1ea21d23bcc6450d251b66336848d2635181e021853d028611040c488b9058f24dc4224089a302022416386d90c0e1f0c8c386370c7a460c8be9333216e043499046078db20b1c40c86070bfe1dcc8b38063010e20a447a887d048a4bb49944773843648b498e836d22fa18e498891828db3206416386070bfe03fc8bd86d9216e01fc080933d21f6459c9468087055220a447a887d2516091c8a6834f10a607c492b80fc8db345ec3bc88190cd60b1c30385ff0db2459c0318087105223d443e925f048e462442987bd08ca461c23f863d22f91b663bc879510320b1c30185ff01fe086c3c7914d1082462451d808700be43ec36c891b09de24bc8c2892d0fd61dcc1a7922c947721048c4821b0f2a19ac30185ff105622c44998253069e1ddc2ac869108c91b662ff860103e248f427782a90db24612420c21b06f248b23c7c79510320184043882b116224cc3c792b723111e3e41189391176086c977477990320b1c3bc90b700fe4cf40439167105223d443e928b24be45343c791888ef30b1c420914d0f1e46243d4877900be43ec2778a3a8ef30b1c420914d103217fc30080ff010e20ac45889210ef245b408390fb03e248f427782a90db646123c7c8190cd6181c2ff856908ca11fc8be863d230e1c443c7834f06f2459c031934090830b1c40c86030bfe01840438823105620a449c88b111ea22ec420893310fa4a2c8b3877922da49048c487a9256f157c1ac8776a517181c2ff928986aa091a920c8190cd60b1c316860501fe086c98e917d0c7218f48c191870e2218ac920912f0a7a050c21e815f02c612840e4831901ae1adc3ad5241820e43ec07f804f03aa44dc35c925aa32b014c998470d85521b6a169c49509e10b1e163879505a649048ca917b0f86461c40c8087104620ac49c88b1117623a4386524180c6017c99d9166a32b20641638087105223d443e91952312497c9209166a4bf08549865241858e20640439195231220ac45889330cd60b4c10d825325a60d3c8c29241229a1a4497a52418f2a157c3f58774a32b20ac45888e9104624e445d88190f2a1ef48c3870da56e4ae4386481990324a82429c35706aa4bf48c442d3858e45b4083810d21f642dc16987c12312206496f9167042a018c332928b231213bc8c288438fd60abc65442d3a2da043485b810721f6028c16387951f363e648bd88432312214c154866b103249048b3821b04a60b4c1a784230722228449c88bb232a13b4274933f22f94906031866525190b4e3358853058e210c8b6810721f6086c12982d305a2086c08690b71032041c87d9241229a01840438823127222ec99b52418436043485b810721f6028c163879501fe3e6c7cc81f106e20f4c27684e903b24cfc107917d034a17dc8ca912f1f2f22ec29e893911c21622429c2c7108646248bd916d021a42dc08390fb0f2a03fc91e81f1229a01841ac8819010e20a447a88a507220ba43488c9a908745ec8b6810d216e041c87d80a301fe1ef48c3842510a6210c20b842f03b20fac1f680d701a2014c027917d225e14ec19492411965210e07f884290a71a44666484383f648f2308c6970d5910fe10a86f5230a198c15d8611264a09221a9c14303110b1e07f8f9b1f323e5c92f91890cd610fc031806100be01fc8b3914d21f642dc10d814d01464ce48bd916d03e213a4276933f22fa465446088bb117e23d449c891f114a238442182c7225e0c8e02791f0858f1ea400680010a7a0b1c0af81630b12072419185f70b76083c0e8842310a60e4449e83530ede217c0f58c7e887f497c8c4843f22ce4cb49509343229a4a243328215048e0d5c0d6917aa65b10fc8b3925f231220649a290fb020e45b49448665042a091415d932ca68b206492f9189087e459c332821501fe4d148a681f1247a4a2e154928aa68b20649a1c665042a0d749a0d289048d10fe99e90b7087e20663358f9b1f3200c401c803522fa44bc323847f08a2114c26684c108ca151c953443fa67a42dc07f843f267a42dc10d8f9b1f32028c99c916d09d213b440c933f8c8e014c23f845108a61334017852d0b614cf6086810122da4cee99c90fa887f43ec083916d010e4c748be84311022208c49c88bb087e1104250853d225e075417b80d6a6730b244085337814619ac8ca917d00a611fc017846509da14c42b5533580c6021a999c64300a611fc998c4cf08a14c1e08690b7007200d48be912f25d3133c89b525fa4be459c99892e9260d4cc63348f9b1f3200c401c92a122fa191c23f846508a2158c2b392ff899a13042d852e980c64bfc974917aa5ff018c0438823105224e447a88bb10fa4bfc0318215048e4cbe331932d8dea4612983c6691f363e648b68107021a43ec85b9307007200d48be912f08fe44dc23284cd098213b4984c5630b614c1e92f9306a5d34ba40435307a2da459c031931d1033021c8be882b10324652972c1b3010e) (ReplayFast.packedGroup 6 0x1b768c086470112119c7cd8f990db91dd687791808ee721d449b87319042020236ec107021a43ec85b84e900a616c426684508db313b42d842f180f215a4232414da5ae020200ac1070101003e8b38547230219ac03d821b04a60e7c17890770a8e4604335808908ce4a5c8c3807b0436094c1b691890e1e0d3c12882a908ca15640a6914d0db21a4c3b9917d0dce190c21891852306198434b86db1232246c49c892f11f6212430a800f00290bc62a391810cd601ec10d8253073e01ec8c0866b0a8e05348a680610112119c94b91870436094c1b691890e1e0d3c12882a908ca156498e86930ee645f43738643086246148c186610d2e1b6c48c891b127224bc47d884905e1151e8c087750c8a461c323917d0a76190c8c187790112119c335854700de11942f8917b0dba459c4298f9b1f321cc43328663231246142b1878309ce330c2d887dd0ba63322398d1810eea19148c3864722fa14ec2188643230618b43bc879522f61b748b3866b0112119c2a3806f08ca214c2ac8215123a46243878777125624c449c891f11f622ec492887b0c2a1cc412386a10002110a48ed18122f61b748b3866b0112119c2a3806f08ca15642b4891d22991dd636e91671b9a4624332917b230219ac04484670a8e01bc2328853042a384c8978775048e01a40d3914c9c271b748b38dcd231219940448467230219ac2a3806f08ca45ec4298559042a4a0c8a68775048e019c87d84ef230a1fac0ce8cca8eeb37348c487790f2a45ec36e9167230219ac04484670a8e01bc23288530ab221fc43a88b1126e24cc44f877507221fac2128e1323094a0e03492829b9b151c0d8808908ce1de48c087bd230e4bec335854700de11943c1856322f61b748b388531b9a013487884511bdf17442a94dcda30e45ec89783490aaa0ca46e6491d80d2229a3bcd1810cd6022423387790d251e7615793128027004c07747798a8e45ec3bc91870f6646043238dee8a8f1b748b3917b0112119c8c0907700c6247400d8079229a0d542a391890cca157c238879d250645f48c3912f0c8e15342294547923a006c8c0907701124bd4238917d0c8e119c22984510ba21ef48bd8079229a1b748b3835500ea1e547cd8f99092a4a6427585b10a8e06e294cc063042a461427886630b3e17bc2fa824710ea24dc410889f262a0e448b6842325324a04107529981fe04cc9508080923b41dc36e916722f64604335808908ce3e6c7cc84650ab2214c2f8891d230e1e748c485690ac611c48be86470372015c22984510a964bb248ed17b0dba459c8c0866b0112119c23288530ab241dc40c92f50f2a018c32287bd231211c492f917d10fe21d4458893711d224cc410889f0eea02041c887eb0ff246142c184ef0a6a43ec229810100a642da3cec0630cca1e7494c47798112119c8c0866b0ef11b768c0866b0112119c10d807b08ca156497e825104a60d3c3c1918905521e5437391850cc21fac3ba86dd1262247c48e530d869e43d297ec08908ce4604335917b25ea1b643498645230e1ecc6f7c1b11bdd4bbe9779180a5eb460483b92ef811211c4993443f8cc210fa487c939121d4bb624a85b0a5c718f42a08736a1bf0d5c86f925ea5bf03bc418c9371061399e13b8639095e1842490c78f05dd229e94192ae90971b6c43f88b11241061600981848aaf252445383b2887f1a5c3bb892b126624e445888fb109e0bc630a8015802a06220c5c84b123e209a044d1810112017403d807900de01d48b3914d20ee43ec10a92df05e21e543e087c32312461c1ae86650abe1c3c3bb89311266247c458887b104e213c124818903160014073808285e34b7c03a90fb00de41dc03c914d00f6459c335805d00360bc48b6931d22fa155c22f843f2312157c37a918511831e843f58eae887f10c437d91830c724b8c46088bb127223d443b88ff087d155e7cd8693252e190c8c391830f5a1f7429d8e751cce174c3f042f1820e0ab496c855701160d74411882b1052462449c88b111ea243c45d88e910fa225c95b86090bfe198c971918522fa11fc228845309421bb429a82f123061aa43fe87ff0b114b7e03c806f00f6459c83b917b0036017403a90fb25be4534976835525b24cbc8b652ed8f2a0d5410a92db048e03fc080887510f642dc49b891f1042227c42580870722001401c8035084606148be912f03ca191c23f8451099a075492e820ea5bf459c8bd914d06aa4b648b6932f06aa08541238875126e20840438039264d4b6610a8107055a022c88b8240a5a7050c29e804302c54ade10a92d8a4bb17bc2fe5249806a021a6f0c3f70685155e323864522fa4c648c34089a302022483b8de1036e06ac335848708ca15648a6917b01fe02642ab804d0092011c8be912f216e492492e87950d2619144964defa2fa44bc29e917b230e0d242aa8dee8aaf0d3c1aa8556925b44bc8bd918706921ecc49652498f724ada6f0c08920ee46040db866b090e11946f0917b033a43d48b38853197d43d610d922c9bc343d43358487036211948bd924922ce493c4298de116294926232912f0be23e6410d8251245a106c3c1837f0ad60f1c18985a70a52492404c8b35009a14f48be5249812204b40919248a533497c3878777264621fa927c783070143d687a924f035e45ea927c66b090e119487a85692312)))) (q (q (ReplayFast.packedGroup 6 0x139e8bd821b22ce214c4ef878313a10b368bd9077001e1eec144912f249220ac458890b037215a48c4865d0d090a2614481ad229a0a2427391670ee241dc03082cd25c914ce9028426859b003c32f882b105222c447a890b10fa1a0c952863123120b348c344e7923a0a22166c00f059a459c41488f510fa4a541a7867525090b3633b836d25090a2614481a5059910ae01c929f21c10b3683b82cd22ce018c007865f22f61eec897837786ee4922166c28900f241dc8bd800f0f7619ec10d867908ca123c166805f21f613bc8c2842b225e051c02b802f0a66028c48490b711ea01fc414808a88570a2433c8079043606a48b69077059a017c87d82c904aa0d3c277918509d213b4007867b08ca123c8bd87bb1f363e642738533120e242448f88f5114620a41c7808b065201fc8c390b70ca210ac02984cd899a1152299c76d001d139e7cd8f990a6a441c1948b7f230d0b361449077226e003c16691890cba45ec3dd837786ee20aa215c7130b62053c29942cd801e19ec14480790cf21194247821b20ee45ec3dd81a922da0b3449982c9230a43ec32d805f24fe44da144d07722f6003c3dd914d00c20dcc8c4828922ce197c9488a3a86ef22c4485868486e7157c4954289801e19ec03d867908ca123c10d917b0f764944483891f114641dc8bd9263011603fc8a68061010e4a840189249225e003c33d807b0cf2119424787bb035245b47cd8f9903aa0ddc144842b06e643d2215c54d0f9d0dde03d821b059613ac273921724820dca144c28903aa2394451807b0cf2119410d878d26560dcc215928286e70d3c1bb8373071e4b1418c80d1005205e2941c1d50a6a05ac2228589005e47b42fb80a709e217d4107527f905622c44859180a4c720ac458890b001e19ec03d867908ca123c10d917b0f7649463ba9180a30719348c152418a96498a8c0c00f0d064afc3189183230e4ac434c876d230924ae3d3835912560b1632e82c49c27085415d8244888310c42204ce1842a091a51dc2150cbe4a2214ac29503ca039c51d493385960b323cec10101090b3603b821b06f2485a14ac0ff035245b483b800f00464b0414a92cc835341dc0d4879d0599246e0018084858b242c49982c48f3b003c2ac843f22ce246c23d92e5001e197c10a882911ea21f43ce443f801e11ec10d922d12320d3c21f914d125722c4415884f25551dd62ff86868ee31ed4007443f9266242c007834f06da462432e87a505890b3683b81a9001e11ec8bd87bb087e45342b491890cba0b3487a916700c64a4a166c00f0ab245ec21f914d0ad2462432e87bb08f60d3c1669314887f003c23d8061087e459c10a865f10a64b2c96d8247230621d498392c8887f01842ac800f08f6086c916834f031644bc21f808b010e1dd401c917c887f0d3c00787bb1255062e030924903160d4a0d4c00f20ee11ec3b8891b087e453448c916719c221d449b8821249206a248cc21b123110fe48d800f08f624748b3865f19c221fc43a88b1126e242c21f4ce1801e197c10a879d848a23ec3ce491d801e086c916836d23121e942af92d48ee3003c83b847b0cf645ec3dd891d091e338402b8e13229a01e40a3877100c6017c8b390fb043619e412890ef81ea00ba3b8c14700f2003c87791890cba1dc494991668ee3015c10d867904a200bc154809b01ea1dc487d8821020e4b7a877c84122ce43bc89bd2b5010d43be007882b105222c447a890b10fa1db447d93129c27003c3dd847b00c243bc7099166a1df0184007847b0cbe4b2c96d9183021a4ba485b4e13843648b403d834f0ee224ae49588288ee3015c0458087020e4a8487d80a309da00bc0a5877099c3003c83b917b0f7611ec89781b900f23384031805f22ce43ec10d922d0cf2094416a834f230a1db4483891f11464c52670c035001e021c4158829116223d4485887d114a1db48c284ef21f623ec8b3821b245a0d3c98a491da0ee45ec00787bb08f63384709914d00f20694232912f0cf200d48b380631239384e007847b0abe01848c4867508ca01ec03a916721f6197c08392da9b9b085495d492b91ea229498a491d801e021c4158829116223d4485887d0eda24748c289258ce2119248ec00f00f601d48b388fb21f5246e031891b0436459a48dc06300c2459c8a6891986d648b247dc65f256d21ee319865b0d01206633b92f28eeb015c10d8f9b1f32041c08690fb216e01cc0519137005e1334260814b254d1dc67cd8f99021a42dc97f91368a8f4944415443f9042021c0459307230602263178680802f4424043400f8a8e005c8a6800f035e41da007c547230223ec3e0808908ce19ac00b914d00f211942ac87c3230e4624387800f0cca1e5410a843f22da1bd437d918523061a5c3f586370dbb279c93f443fa302151c47d808908ce19ac00b914d00f211c48be84650aca17c440c800f00c615643e191870f82462438786650f2a1b74040882b105222c447a893310fa1dc495b87eb2625005e3ba916d0a8e460447d87c12312003c1ae866500d21f0c8c3870f0f2a157c3bb89331162213c0c480170dea1bec8c291830c6e10fa3bac00f00d2151c8c088fb0f824624332821506ba1f0c8c3870f0f2a157c3bb8931123e21ec3ba824891f7151c977924090930c6496945678ace4c223bcc08104ee20a417788f5112d) (ReplayFast.packedGroup 6 0x12ac87249358f9e1c443e649318c621ec4343492f8c9a1142496c7930e221f3a495c49d005d248e077928f0489247e165891d8ce6094248bd237003123fe3d388fe921719e423248a78902229a47fc65f252523f6031928c91ef0f948f5442b8cbe10aa3b8c65f0ee123d603190de91e7017c47d48f180c64ada472c0692515077610981dc91971f5486e41cf837a073a0f5c1bf03d507be0df81ee8fbf1f443ef422584260892114c213045107460de81d083a706f40e941cb837a072a0e6c1bd039910ee218843a887b10c421e44438862110a0f6c1bf03d9092610a8248848308541204245842a0912121c21504851fb63e987ec916f11bc4724867916e219a42dc8b710b522c647b88ca902f22c440b4837916220da415c8b11055204e47a881291cf23d4473484d91ea213241ac8f51069232649188c8907b248c41e4899926a2262455c93d1155203e49e880e918f24f446348ad929222b244dc949113523be48f893091a324bc468482d927220b2403c937100d185647f861491db23f430a459391e6164a475c8ef0b2522b64758592915723b42c943b3915a0eca454c8ab0765203e45483b28033203c00c4807900e0062409c8130031205e40b801891470864936484f8fae467a113c63b044d036e0e180da8fcf1f543f34151838a054238ec7d70e3909a610e826884a3086c128424f8436093a0f1c1c103c508e610c8238846f086411b4233843208ca11ac21904691a763ec869c8fcb1f543f247e38faa1f8a3f0c7d50fc10c5e10f83168463086411841f3838607ca3f4c7d50fd10bc633a82f08eeb01dc970458580e64ce21c8c07b247d0dbe2eb920686cf131c22842c5878e0f041be418d831a00ba153c46f06cd061e30086da801f061c0d5800e852b0dbc94242478cbe085414a8246801f0e448a682c500ca43ec2c28679030e01b415384ef230a11942f8877522f6003c3dd865b1f32061c7cd884f22fa229c8c386310cfe241c48f88a3071e0ca4957484f801e11bc48e4391801e1dd48bd914d058a161433c818700da0a9c232835923121eec2b1806521f613bc8c2865b0be200340008f991f3623c41c8846f225e45f4453884f230e19fc29f83291206499c0b148f1801e1dd48bd914d058a16140c3806d054e0d648c487bb00ca43ec1a7923f01f6060483b8c56854f4534162806521f613bc1539184917701b410d91b2854f061c240917d08ce1dd448e917a85430a841dc82a68d2b166427842c5830e4abc7cd81871f321dd416284670b0a19e403684650be2003c237917d114e461c34a917b0f7615648a683530652213447a88a5071d229e026865121e211442a4854525d91a560c38695255d21fe37387048d2b16140c3806d001e0d3c91f86950cb6229a34ac15310fe45343ba82c508ce161433c818700da11942f8800f08de45f48bd83592312158c427834f247e0aa402687bb043619fc4808937122e1a54453c6e723091a5636886db09e21a542cc84952562154c227484f830e01347cc8f9b0c5a213c976845090ff16140c3834f0cf201b43ba82c508ce11948bd914d06b246242b1923f0552003c237917d009a1eec2f8821b1f323e6c16a84e901ea46142d8802f0cb6054438c884f0cfe240449b89170db61a5434b91830c55213e0c3800f0c5a18c48788549230d16163ba85849033049407e46078b260ecc40c88f0859b11bc1664585830e45348b38069001e197c8bd82c508ce229c3038186858b45340c3800f22f61eec1629167042a197c1aa928710fe22c4474890b21c21a0c8be862d090243c429a85850c0f15642af838323110b168a6917b001e1eec0c3806f043619e4162922d04a20d3c16582c9109e11942ac85f109e2169c24d856b0f061e14530862b0c5a06c4897892d0c0e19448be484f858a061c8bd848122fa003c319821b0cf2061c03782510596461432d87bb0cfa22ec48143918362061a162c679229a45ec00787bb030e01bc1c884650ab224ac83b918906b20b14458884f24ad41de33c818700de1194499c78321e922ee49c88bb11ca4aba495c00f0f7633921c8c00f22f645b410d87bb030e1204916917d069e18cc1c8491d801e1eec0c3865b06ce4aba1c8c4250722495434348e580860b3243ac02901a121663269194908b106c8ff482990b20ecc40cc8f711591dd60db81868ee308543b682af2201139e24a84d688570854157910286ef43fc34043738d3218aa1b3c04321c248641664295a1fe1a0a144c21b06da19dc12742538436094c1288367222906a610d8818830f41dc007847b001341dc1b9916700c606a41bb912f26060dcc8b38771001e197c3428377225e003c83b828906e6459c3b8865f085645f402b82150ab2240c4808909127224dc47a88bb108a21d44148245010e022c1548009000a4a8407f8295030d0dde83b837322ce1dc4007865f06ed10fe09480fc86e706a41448559087e41da166c4310c664ab212ac039010d06a61448559035245b483b800f22f61eec166805d00c6018402f9167229a43ec10d86790ad20b248c48255069e068416288b11056022c07f807f247a42da166c2cd034a0a24007917b0f7641dc8a683732312139c33a88e50eea003c215918122f923960079077229a0a242ac8901121224dc47a884510ea20a451d92ab261a459a429c1e5041d)) (q (ReplayFast.packedGroup 6 0x4abc09b918b0096111c82290410c92121c3c48237046a14548ed88a723aa4bbc66e84ab19114bbe06484d4914f17c402588a6a55f04dc8c5804b088e41148208467255e47743248789046e17c428a91db08d24754453c8f908a6229c2e892e982ee47ba957c1372316119c223846f08ea4aba96ac19102a14ac61568c9aa55f47548ed850d11f14a9e3248234826f111c0918137255d272e29492a6826f111c096912700ca084c110801923724364150803d04e602740d89147028606dc8e48325139604da956c5d109cd06160328831058e06140764c89825a4362439c0450c8222ec19288c310e608a245dc53d0881111e0d5844721b2011c03792b100de3224893801923724114820867b255a197c32d91a323c206dc8e487bb25aa242c2f884e123b611d40858687167222ec3e588a723a94b560db91c90f76119c24091d511761a1a14bc29704614ab695684670902475449c88bb920648bc45d52ad80de111c86c92a5808e026245dc8b71175322622390d9008e01ac04c8c892346119c240848723aa4ab48ee4c8980d6111c86c80470146086c33c90f5005e094420d8313036e0dfa223c447224e4a9464452c58c82439c9158440991301ac056801923720264026804b23aa462c1508273191211a443752a5815a4a94240848523aa476c26a84ab15954a9600c91b9022212148ed4447888e45840d89147028600ec95280192372040c04e8065258a121c8ee52c58f76258c86f895f100d437e23390dea53719b4324927304a208dc4228234a523195411b4447888e22ea941c3c10545111e0db9161028600648dc8103013a01948e48447231643b60259166888f00ec0568221042609cc19282a112ce04de8768224803304dc8d1806d00324a4409d844723aa11bc9415291a3b64b1400c52838dfe4772223c04d09160262123c6550469006609b91a3220e478403681b1228e006486c8047025e0264240848723aa477432d8633116e48bc481929b0cf9006609b91a321ea0d3c03681b1228e111c893809d0076091c09d8485121602642ac804d009606748ea918b22c210c41098065028600640c44247826e468c88381b1228e111c89391db020a091c240848723aa477494188b6848f01b448585f103564a442b54137826e091a309c28f0469091e0d5824723ba4b540d8914700de19ac243848d08ca47542f8853d0ad614a466f42478cbe4b54223912700ce06c48a392e92316012c30991c90f760a9c8ea8655046a0a3c86c809d007606ac8b08143048d184e22391270362451c96a92e92316012c32f8067042a3cac8f187af0a7e18c4153868323aa240c32a919d046a08dc147831921b21cdc04e803b0c2620240a181af22c14ba632f8067008218d497090e303ba472413592d1120247d412282a925cb10b418152e18cbe4b6e93092d792064b4296ad2c523b604ec23392d523ba11bc8ea806f009a026296ad2c5259b1bfc8ed52c9808610c40a1891725a54b16233844709e611d423491dd23aa01bc87e91850dea4b062f882d2917706c48a3486f89c6476a223c12500d606c48a388bb23ba12348ea8043088e012c8c58641036e4724192822910de48dc96992ae888f0494035809908ce111a246c04d091a026245dc8bb25494aee3da82a6917722ec0d891470f760a9c8ea806b024a013495ac4810131111e092806b088e4ac68ee92ab890e0262223c4471177196432f88bb2345111e22392b12556476a958c12500d6121404c529b8f764a92223c047024a01ac04c844709024752223c447231601ac02381250132119c956929b2346196445d444780d6011c092809908ce028c14780d5046a185c22388bb23aa4ab48d1529b808a18d43408903245e498487590e7094209ac94d52af83564582956c65f1272240c480922f23ea22dc8a381b5034e472490b9160a5570a2c86c4a618cbe2982952c1b72391136e031924889ab13542cc84daa4ab010c92a491d8cf203c4128469b8d8a1c1216ac2d512390a2e7cc8936814b0a2c34d80a4a543221445452898c024a2294fc30d068523be33b82508eef19f43bb88ef120d4a66132862aa5270b741e38263005e05442cf92918b4e13c2947d2190d0d4a2e481867ca5130ac436d52878a9a1152942c5f503e502960528268a50712ac881527f8bf21412936c69115a1498e32f8836a4af12a48725103a206140292ac53d0879494624a84d0a45b17343f0521780d228ea7cbcf97116d481e2e4855094c3298447d51ffa3fe23ea0bfc17f101147fe8fa90dea3d71b9c38351b38c621ec43414937807e24da8cfc42f076e0dea8cac63d088146262af9176a30f17d420e81f28a07140c0775185809a235e3238450906f0ab449147c18cd21f0434945038a0620dc46b51838f761a1a8c0c12d013145f62788495014e034a8bdc53d12910d36334834ca2db011c8b3c06f0131453610d802ea26f0c4c0a8512f8bfe43aa883c06d123d440e46888bc997f0d5465f510190ce164a87dc39f0701437e48086878d0e17fc34250dd8ce642de37382508c0b23442804247842a0d5451d824710ee181440450778a9a47e23c4c06f21f90d3638887bd0f1100661a680189f3712ac87548b9900e22e27ccd2191271298687f8938929324e43198043120648bc22048fb80ce23ea49ec65f048924e63198680926f) (q (ReplayFast.packedGroup 6 0x138c36c91db03c2140425091eca07f014407f92cd10dd13b60288003207e13b48dc503f8032426402f91e10136477432d82b1020e0214412929d112a242417789390d0209ac8ea863111460d048f144ed8032426402f8003010e027e00c909900be014404d91dd23c2208494e91f51212027c8d184cd857624f2001c0192132411482080010062000c01b8039006a462c8ea91470caa4a6c8ed926d259a133489384ed051e40fa276d1e1003242648dc82b101de20cc412808a899b195405180752342052c27484ed0db2490426652cd803242640848113224e46e40ea828f24b54a6e23e8366a4db026c8ee80310032426401b918b0072475401a9147049e478c31880ff23c223ae32d86810647242494e808a849f19542a6834108aa032411c409fa3c2026c8ee865b208a41041478235049e18b432991c90d061ec48f1409b8032426404f91b90646044c8ed84e301351526323848906cf014c1b34369919223aa191c09b013e46e400c9099208a410403a84e323b60da4000806100c645848d184770116208c4128549245e23448ea832323164a6c02892e521b10c8e27191db0032426423b821b00ea204493690d9228e028c19143698136138c8ed8019213211dc1b4529384e60bba1b4d1e1013e46e400c909906d2451c01a8081104247d439891a3104a2344411922f0136138c8ed8075208a41042a491d525ca4364936918b00a24a6a936c019213200d4821c6411175152641288d11046498427191db00ea4114820864708fe43f4274850109420a6447c85031396462c029854921b2478c31f92ae86d3026c27191db00ea006484c90452082094c1b48031006e00e4019918b23aa4364324847f08a623e487e854b0982272a1b4c09b09c6476c00c9099010a208c4108825245e47d444a88d120860da486c5043a086015402b918b10224752821c501094212ac8ea86470a050da68f0809f23721cc48d1809b00ea19ac1b482509b9b0a7c28084a101b11b6627486d88e63198c6e64369809e027c8dc809b05520bbc13581d5023a496a04dc09f2372478400c9099224e017c158810720864724966873123ea20c493691a30cda03bc04d809d21b201ec87a825106d20b7412e929303aa013c06c80d1094204d48ed825325ef021496fc50111a22092949d1272086472400c909923c2027c8dc873123ea49b48d1883100be041c15880ef013a436487a8369069e19b403d82510eea458410d82c7259a451c0a18081104648bc0c4855921fa444c233847f2526475402888bb0c82462a398d04323924b3400c9099013e46e4083805f0e614b3600c9099006200dc01a918b228e4a363249115867608da821c0192132027c8dc810723c2445486c90430062000c01b803923164754324928d1042022c233847706ce476a946c0192132041c158805f25bd49b633188f0a087027c8dc91e10562006484c810700be4bdc82151158032426404f91b9020e4784158805f0066027496690438032020484c4caf8942061632090ea829b198c01981010309027e00c9099013e4364019814d0dfe476c0878477010a2094468927e91fb0c9465748118c823e6a29cc177068d10b624b869c86730c341bf4293895604a4565409f8dfe027a0a6c0192132018c02f91a30b0a449a099c53d2589027e8ed809f239205348d18585224e094c03d881100324264084829302661ee4936429385f62b220a6d1e10032426403186630526449c08482bb048a21e443e8833253a0532149d1e10cc6006484c80632392047c0518253052601d423f91d50072021c47e8821055247d407e910503e24582149c9d5052607c4051801921324114820807521fa17c4274933f23aa00e407e82a911f90a4e11d91c922c20e0465f4253803211dc84c409f885a476c88a90452082027c1498339234619b41294339803242648ed9115013e0a3c8c5803704d647840318663010e006484c8063006e208c410926123ea439c1128ce10c7e0c641a791e30f860ea214bc66b08fe4a5a04fc09f067240fc14b8539234540fe00c9099006200dc11a918a8673445404f86450d1e1a343f18269999a33943fe8ce6813f006484c809f0672462c01b853904d2468a29cd1e1003242640318663094e449c08f830305524a32253c66300c604240c2c2bb0143021488b8244813f0f5400c9099003600c40298051009e47548c591470c8219ac04f91a300c64bd4043409f8c82084c2188019213240fc8218585102249cc3ba912705520d3c8b0805f0212050c0438823104248bc9308809058e061487584410452028404f81890bd2079c2538539063e181a97ac823245e22ea979d11523714bbe8ea801908e24262972c019213204342558500a59b4b7c41051158032426423b92cc86730a3419c82308a0711fc2284269803242642c2912700be0a5c099826903b20aa406880d70dfe026c25091db021217e428142978cda4114820825380f6094a134c13325c9093e14b828f046a1d8c30b8619066a094c88a8023049e09a41b483d2852f0ce414b52b189e612ac26a8c8aa55f00f413990e6a20b01a41aa8ce09913194c11b487f861a106c1bf444785de441434341378b2a15aa00cc019012e111a00cc01900de04dc957887f088d229e1f9920a90ff1454382867123721c1443f84ef04a2449c95891a2826f) (ReplayFast.packedGroup 6 0x223a197c93f065d4bbe1838389065d3cb63578f2ca5cb1a9c2e187dea5c30ff491952cf8a2a1b9c07884f0a59b1d2c3f252c784761d941c0424b8496471a946c8130c2947c635f86b30c5547561fd91d4a3c7168426b51dd82ee154a8edc89d10c147562e6918aa393194422851b980e60b72296c52d02a1468e0b78346a32b1184315518b8d8648ca8c1c6c501920a8a457c7d30ede0c1c457516187820a7a457c8af0fd9451e20b82dca24f0c1c2ab50db86420a0a83bd077096543661ef85bd017e42660ad81d2a0ef232442b492f8aa6153c02b892ea08b0154118503f8c9208ca51dc0bd01ce0b9c0f790db107a218a454c641255d22063248789809608d2339c4870f11005602f801483c3013c0bc81c103c216c22a5c07123e1140e957810d221505260a48316802718d401b8823104249848fa81dd045224f41ef8259002513ae01b810d2216228a03fc07f010d004e32f8063127a13ac6704003802613bc00144eb860e1024160888d1151130632f86350d01005e01c801725710b5601a924922120b3215cc5412329006603982d48027004c0d980188473197c3dd90e08033472415c80192132449c02f823923aa00e42608085104247d433991a3000613ac8b0835514764b6494691dc89d7069400944c1a24e006484c810923b6138400142b984724bba159c635006e197c02f8823104249848fa81dd045223cc49e8ce1060e0f7c15982b904a7155c44082808473152c86c91270032426411c91dd0a92476c084825309d508e6260854b21b2004c33991a300324264893847b047213ac07f8107021246e48ed81d5098e035c135828f231600dc97081dc89d7130481f42398a9643640098057224e006484c862d0c6a18c48c591e3068208e414791b9020e022a260c6732346006484c912700be20848fa84c123ba197c83b8ce1259a460c8e444c18a964364009805700064114820864708fe140c22984c109d6490283bd29d121219cc8d180192132197c23d92d08a97004c02b86732346449c00c90990a96477432f914720ee478c318847b0f5e13b42a38682a28f19cc8d180192132152c8ee865f224e119c276882123ea017c6709183228e47228c1c6732346004c1aa81a522c1451e33991a300324264893854b23ba197c276929d12124b3a2a5c6470026015c28184950026191c02b847f08a6152c2818003015a138426b46f7806a11c445d4013a28e006484c8013239219cc8d18035224e017c96385ff0dee476c084808110424a748fa8909256e46e4001801921321bd48ee847923054b6e1928224a58f4b6c8ed86f7a28e000c37b86f323724b1c8ee52dba28e006484c8013239219cc8d18035224e017c00181090102209494e889512124b6c8dc86f523ba197c96ec4790d014b6e33991a3224e0ab496e4013803242648a380350ce6468c00991dd0cbe11ec26d8823253a48bc48482cd23aa4b3e34092cd8c5a18d4318918b23c60164168424f8caa093a963c6732346006484c8035224e017c083877311f54af694e80808027006484c8035224e017c0098081010e041c9794013904247d4411922f0ce6468c00c90990026462c0018667006a449c02f92bd2372041c95b886b0bfe478c14b929723aa119c45d52bd8dea000a009c00300264a3637a91b88027449c33991a3055a006484c81070c9200d402f8081104620848fa8831256e183400992670032426401a867323460854893805f1012027486c8051046e0c6419e81630a7e478a435c63f065602044358228a513015494647158e2a0c5a936c04f25e14786128884524e542de029844ea07f00640459098914718d4957486f8caa016422a479d8f720e4a339c00306e319cc03d90b685974a744848686829f2254177409f8c6a053a04dc2cb0ce601ec1284003813647748f0809f06e2462c31a865b0d02027c00190d900324264484929d00fe006484c800321b2027c484929d09da449c8f0809b23ba0dc48c5863502ba21ba342c6350cb64b6c95744ed8066017c3ce437189da4a74484809f23c2026c8ee865b12721a0434291d50c5a18c43dd805906e113b604f800321b2006484c84ed00ff01fc04544ed813e006484c800321b200cc042810f0202476c271912689d301541a08c8886e347248f182d1867a08da127c05908a50576019865b021e053e9638084813f006484c809b08f64772001c09b23ba006484c847b003242640a7806100c645848d18919003242640a78063234619e402f912700c2458402e809b23ba027c8c586350006478432d90452082472487a82510d02106c1b882d1120624241e99261253a0774871808b04d6451c07f804f2579053e04d91dd013e462c31a800323c2196c00c92cf2131051e25090ea813f000c00c9099028e449c02f8087028e449c8f0809b23ba196c410929d013e249c48491b925121a020a3c11d00a2086403a80a3005e05040a391470006006484c90452082138c274824f23720a3c918925b0392176426886d91146053c18c916100c2021c0ae9237104d093e04d84e302970b8c382414780a2086400191e10136477432d8019213213b489380a300ea00bc0a3916100c240fc042929d1212052c49c868123aa18c412791e28297006484c8051043213b48938075014600bc0a3916100c2000c81f8085104a23440a590452082))))) (q (q (q (ReplayFast.packedGroup 6 0x154429e8d4e8d0b0774438922724ae1384788463b80161a148a68031038a071c2708f11022618ec8d08f0d268e18e4236910321d518ee342800b229a00c477f863b255e21c494e84ef269d4abe99e90e71dfd1a1600584e10d09225e11392bd10e11aae438929d00fd1a1638586850016453431d92af10e24a74436882f021a09dc018935b006212b431d92af10e24a74379801509de3cea342c27700160eec1e682a30b5e167434286f309ae003c2568c8a8d0b09dc00583bb079a0a8c2d781c50b3a071c8d084d919161bcc9a3412b922a489c875400b879a04ac154914d00620eec151800b0d0a1aac3bc82750c76439c4368911112e3bac0269008912f1de431d8275079a0f0c34b86ad0f1e013492593468f1f0f341e188968d570eec1e682a305521a141e182dd0b5e167421b84d90d561e3c44bcebf0222492c76f478f8b3a16bc21b84d900964cf49a98efe8d5718e4018827521ce21b448886ab26a63c7a355c639086e1a5c35586ac8d0b00c4342878f1d7e01340258f0d267a3bfc31c82ef21ce20b693088928f1f09dc1778893121e498473382270ef31de402c804d1d991de676d804b1f291a162d7859d1e3e3bac13b804d09b240242578f4680170f341e1812b05ba0aa48a6803100164cf4342863b21ce21b444a82ef079a0f0c3bc400b879a0f0c09582dd229a002c3bcc113021a492c788400b80aa071c0e291a1055200c4005878f0ef220b23c7c1c7038a46843c780848017071c0e291a10016022c3c7c823104a48bc44a82ef04ee3c3477c86390ded002e005878f1059212e271901c905b3c3423684e31e211e3e13b82ef112620b406086ab89c64d1a342c031267a3bfc08682ef1126225c416929d0102002c06084ad09c6003a095d14d07760f34151884b267a04ac9ae93410d0a3b3408686ab0f1e3e22355c84b26ba1a149a08ecd021a0eec1e682a3267a09449a88abe8d0b18ec9a0935d07760f34151914d109604ac34b933d038e070c113886d12222254356935f095a1a1476f93591d851a169a083bb079a0a8c8a6884b02561a5c99e863b044e21b448886ad095a22549af86ab1cce21c40e381c3021a0bbc17982af26c21a149a393591e6d1a16086933d229a00c49b1839126ca119c23f868520294d9694e890b033a02040308f7aa6c70eec1e682a30a2a1fcc5755361838e070c79893591f5d4d061dd83cd05464534425812b267a4d029a7c0151ded4d061dd83cd0546071c0e1934119063c0415882511dee19b49a780fca6bb0eec1e682a3229a212c095933d26ba3bfc31d804d0d2e00c4873886d12221ab49a393431dee0ac46415343838e070c9a1535d8b3a16bc8a6804d09b20eec1e682a3109604ac34b933d038e070c9ae863b044e21b448888951cce1ab49a3935f26863cda9afc2b102060bba9aec04d26a63e527a3c09115bd04ae99e85af0b3a3c7c7d0812b1dd6013426c9353201104ae78f8031021a2afc113886d10e220bc94e8f1f021a4d7409580151e8d4d7678f901d095a4d6e060800b0101212e1dd83cd054616bc0e2859d038e468426c884b20123c7c9a4c4af04ee322a425c59d0b5e071c0e291a109b2453402583bb079a0a8c34b93491d7e212c0558f00a69309dc9a49353895e322a9a8c66d269f1454382534984ee4d040558faaa6830abc641478f855e198c03182ef0f1e0912425c2af0cc6018c4258244a29b4d2c8a6533f810a151c49c514da6820eec1e682a3038a0f0c0e3934f26a24cfc8a682d8a67f4cf40e281c7267e4d4c9a49037055e45347db5349a67e4d240e281c7095a4d749ad901d055e45347d7535d838a071c8a69356a6b7071c0e193598a2a03f29a9d33f038a071c78f82af229a3c0299ed359267a3c6a9a8d34f26820eec1e682a30b5e07141e1859d038e135c017821b05b24d449ab933f26b24d4c78d535984e609dc7cf5357a6ae0ac41568fbaa6af16bc2d2859d0b563cc41579264a6a3071c0e19350a69f0eec1e682a31fae4d3c78253518a1a03f29a0c3bb079a0a8c9a08fd71e0a4d2c9a7cf8d04f24d160e281c7269d4d069a583c307760f34151934109de0b5c9a281c5038e4d4c9a8802ea6ab3eac1568f36a6a73c0477b8eff055a09d499f5351a68a09dc1dd83cd054627229a5c1c5038e4d2a9a7c9c9005d4d3688b8084a69708640175349838a071c4fb802ea68f4d1c25684a91e194d1e78884af1ff94d161dd83cd054607140e38f1b005e08647cf827313914d0e09380fca68307140e3914ca67f07140e389e9005d4cf613a8efea67700542718ef69197174c1fb88caa67302fc0e84b398af215ec59c53378d621af431553318be61e0c0d0856aa65f0ff42ed931924661cec993532d843a086c16b532b8bc61f4c0de85bb11554ca62948550a64f1aec357862aa64b1d0c3aa862aa647188430b875e875b16ec99042858b4e16842b5427f850a0eb413f42d38a160b4a990c3e50172074298dc5d50e924c661fe87e4a5c3176c970531187b20b9498842df8c4a1d8216dc2df07820b6a98ac5f1032215aa989c0f10dce0bec16e531184b20a020b8c1710aa10b1616282d8a61b1fd43fd8e78a6131cbc19853078a620542981c04901314bfe1f89232a5fb165c2b552fb85e2242c1be52f3893a44d2978c64f046924fe136832c8467193c119488f90ca) (ReplayFast.packedGroup 6 0xf340e283bb038e3c5477190151f6604348fb902d255e40048d0829d1f3a09cc1a08abea55f47dc8168063021a00cc255846d010a208c410922f23ea43ac2ff89d591e227528fbc063021a00cc0e281c7055e1cc443c887d112a4a74177808504e611b47ce91a1200120ce2718f3e802b06bc10888971dc63f7c2718f151e7e027481682b100be043401980ef1066209400a50e9806600e478650e3a3ee09127efc6ef0015350e01b80331dfd27562778f3e8423002c4ea86ef0421345668a847308f23ff268acedf08d63b6a4eac9d50423084423d84751dbd275610881af079a0f0c23d8ebf1dd6138c76182dd02060ac428a8ac092af1894367437382260434788434189de04fa108c1af038a071c10883411d7e3b6c8d08ecd1146498448187b50d0d0d063da834105963c321a0c1af038a071c8d082cb1dfe00dc3438909253a0d02165c2cb00ff00cc03f4341a67608e6045807f02263c42108c1af0f6a18cc0e281c104721a0c1538903121248bc930929d04223afc763803f1152110495c8ecd0a6a3bbc02a8297868205e211cc23912061a1a11cc65f038a071c9179261116e1a1c484929d04223afc7678ec71152086c7668055005d084601c808b00fe044c99d8f10835f002c78282971fa606bc7e382111da600cc23d807f10464a74917926112121eec4ab8fcb0c664ae411c90e11e5a3f7c7d286590cb63f8c325871104360dcc7ed4957838a071c8d08d151f1a00bc31a821b0d06197c7d24211852e3f4c0d78fc70f763c1400583cd0776255c6a1821904360a747c68fa5007a18d432f821113aa1a0c4e48903017e48bc87584811f95350e14b8fd3035e3f1c00589571a8639960e281c7005d350e026804b00923f2c7c688731ea9255e23790e9255d08460e08994835f3c1414b8fd3001606bc95781ad1eea0f340e283bb0382071c01782190422086c14e8f8d1f4a00f403481b703663b4c7aa807f132a27244ab8143104602c440441af852e3f4c78285a50b5600c46a190e31f4a06a47f181af0ad63994233890a9ccb350c7328f2c835f3f8c0d78ed308f601fc2a38f2ca563048c07e52af88ce11bc23a8fcb1f9e4536326851aa1c7438c23d846f1da643a60268fcaa1c7197c6a18f0525a239960188903121248bc94e8e6500fe3b4a7a3c36d0f153cb632e87a50d05399602680491f9622dc7aa4d438c6618d47e580591f19345602c80571f1a438c7aa451b898a114214bc1c5038e0a5c28d802e8d0b1d243f2451b852e002c2d785a50a363b4c24380990df21bb409184f08a373c1410c83bb079a0a7400581c11392265434280bf017227644b0851b08fe43a214bc00b0df20a5a355c39f085d0a5e3558fcb052e3b4c238802100163c147e790e9095619ac3768d151fb63f3c1dd85a50b3a1a442fe85f91d1e3a2c3f587ef1fc63cb47464d159f9e16942ce85fd0bf2399214bc00b0d563f2c02580491eaa0eec1e6829d1e0a07042ce85ab0a7a154437c8fcf21d212ac234829717b6398c05c809316792b7e29e8cea912f1be400546ab80163c141e683bb00b20a7423f86aa905f1bb47ed46ab809a3b4c37c8fcf021e11dc045882511a23f3c0e085a50b3a17e42fe8bd51a9202fc27f46858b4a167437c85fd1f9e17e423b8ce2801745340058fd71e0a1a147e5804d1da601647c680310d5611dc7e784e31e6a017c08088968d57013476980591f1a00c435582268d0b002c7828fd7229a00c431c868504f23e3402580551da63d5423886f7118620ac03f46858b3a16bc21b84d900163c147eb84af229a0eec1e682a30d0a01547aa8437255d1a162ce85af086e13640058f051fae12bc8a6803107760f3415182971da63e342578639044e21c4913847121d50a5e7c680491eaa0a5c19281b71f8d0a5e1dd83c9269d030608884ab15bd002e00583bb079a0a8c8a68297200a1a14773804b267a16742d784d91e3603042778f43020620bc2709019095611a46a1482f8126121456f84ab203104ce2718f428183002c8a686851dce012c7cf83bb079a0a8c14b90051e3622a4436882f00624cf40248f65206e04cc1e1859d0b564ac480c84e324963d0c15880c10aa210e468a468580160eec1e682a3229a0a5c8028f1b00621a147cf80551e8e40a4239934709de40dc32d828b0c7d4d1e00583bb079a0a8c8a68297200a00c478d86851f3e01547a3902908e63d947a1805f05a93d1e80284711e8e208c9178f65200a07042ce85ab0aa2495429e84ab2032120c6a280bf17a51a164548871253a01fc00a846d0d090a5e78d803100b2013402b933d1f3e3b9c7b282971e8d4af603080809e8f01fc00a84770d0b3d0c31fc4e320310a5e78d882324c2439c45192db0c7e40a47f98297207518ee233808a801745341dd83cd054616bc2ce800b0c761a1413b92bd009a13647a38093269212147fe934702222b7a7a3c5ab0b3a013402485510b5e1364025868504ee3d1c2578d431a9e4d4423484e11eb94d460e08b9307760f240ad934f9a424d060db83429e8f013413b84e11ffa4d1c0888f46a57b0eec1e682a3229a002c31d868509c24af2060c09d0206030295ec27707760f3415185af0b4a167426b8edf095a17f42fc8d528d0b00c42d7859d1d7e0134025804909b23c3499e8eff0d0a3c5437993471df23c34957c59d0b56)) (q (ReplayFast.packedGroup 6 0x11bc29e809519bd08961dd81c1079232345bb815b268232120a7c049009601f40e0859d0b561de477f8f4f0272154429e8c8d170602e456640c181823f7c04940c181823c540498015035e053c27183cd07860b74055414fa05a0f341e18fb305b20abc9a18f3f020604e456040c1912e024e04990dd044a16bc2ce80150126086c77e84d3035e0f340e283bb0382071c3c780c11e224054055802f0552012c14e800f11462ddc645886d0176053a060c0150126086c0e281c706d606bc00a8093044a1e3c2d7859d04363bf426983cd07760f0c14e8e65009202ac15482dd1666044441680f1018120b68008f9513e620b44514b339e2a3c342358b328f1f08e43c7821b1dfa0dcc7b9846b1eef3c541398f9c9ee7086c77e8373038a071c017803100922ccc088827309563e7488190e496673c5478f8ef9106b196c8bd4225802a024c00586430cda0894939478f9e2209cc00743738f1e3c32112c3c3079219cc243869304230e7c0ce878306fd024e00a83cd0786071c0e1809304220b6495842118126071c0e182250126048c00a409387760f341b9829d042200540d7800b1666024c9ab86ed016209cc07788a310e2489c41a893726a920d6026934481df3cfc1568fb281633e241568f2e812708440d78b3302220f0c1e682d707760dcc14e800b0b5e07042d2809313d2266413980b11f123cbc03384f101de20d443e86ed1f1223ec7ce4093842206bc59983c3079a0b5c1dd8373053a00540058efd01263c9464182731f2a11ac7ce4f258b5e16946894efd838a071c026802e812708440d78b3302220f0c1e682d707760dcc14e80150b5e07140e0859d038e134c049802e9a271bb427840938126326a599c211002a06bc00585af038a16940e38f011dee13c4689802f009a3c3459986ed14c23c52689c3c3079a0b5c0d78f0117233bdc15689cc96673c34376846b1e292b5e5998a9f017e2b72049c09313eb2a6456580bf157d224e37382d88f1f09cc7ca437384720052108c015038a071c108821906d7012c017421184223ebc7888015035e0f341dd83c3053a003c139812305ae3cec1568c8284233c440d783411e76040c1084341879a0f0c0e381c301fa13bc16c423980964d2a112c6e701f908467d78f11002a06bc1e681c507760f0c0e382d71e760ab44b4802f00960a74007827315ad062e0ad8cb0830f1bb47d04015802a08440d781c5038e061c10d802f0062089478a8ee3202a0dcc1a091a100ae3e747b0827308ee08e4411882524c2225496d82ef1fde0aa41c8834f06d60db47bf90330abe062a1a0c1af042200541128ee3030e40040e381c5043600bc0188f15202a12ac236837306811b5e23686d6844b002c37682248a071cec38e4225838e07140c3821b005e00c400a81af0b5e0f342d283c30b3a16ac11284d30a06246405581a905ba15ac87e891d0f1e0dcc449901d1ef627d481248938b4a16ac2b58893201240444fa8f76912716942d5856b08ce224c7928f870956018497b4893912612ac78f8efd13eb157c3f58b5891272cfc5a387670d222d0a3c7c5a50b5615ac2d7859d09a63afc76f8edb1d961e3c77984ab0abe2cfa448c47108ee3ff2281c0150b4a16bc27881c3030e0eec0e083c30b3a02ac07885fd085e083a1a0d2df047108960e381c5030e00540d785af079a0eec2d291a108fe0a74278822506e60d0405580f115910d060d78015030e0eec1e681c7038a468414e822506e60d0423b8f10868316942d7847f09e2242c0e381c5043600bc02b91a100620eec1e48477001e3d7413983410eea0d0c7f5832515b203c40ce8390868316942d58f7b0ad6018443590210f7a4c72112c5a50b5e11fc278890b038e071410d802f086e3afc76f8eeb0ef2044413980ab21ea4c74078878315d61fac7794187802a06bc0e281c7044a3afc76f8ecf02220d042818eeb055e198c4fa91a11d9a00f413982ef112622449308927030e439a4facedf08d23b6a1a0c34100161bb41128ecf002a3afc1a081af079a07141dd83c3038e0b6477582af13ea468423f829d1d9a09cc68949f59dbe3afc2d7859d09a63b6c2558c9c844b06bc00a83730682002c1128f0100c627d45c890e9010a20848fa87310dda3c7a5c8c9f5044a3c0403181af002a0dcc0e281c72342140c6a18f1f010a445c39849f5844a3c0400a8f11035e0dcc0e281c708da3c348d085031a861dcc78f4225802a08944fa84771f5d27d600a82250a0627d423b901c8a07140c1a049f5806606bc00a83730ee527ce9498f948ee7018c3b987308a071bb40054225835e00541b9834100160894376850291531cec3f24503806607140e38503043200bc02a88a900c602144118821245e47d4398901d20123da4255925491533ebc7d584ab25be022a281c0330a063ebc7d58f890daf22a491588108a0700cc03180851046208493091f50e623e844549008844b06bc00a83730682002c1e681c50776071c8d0847f053a1bb4112806300c23eec7c48f7304e60bc47e187eb1a9908960e381c5234200cc0428821104a249c44a88d1044a3ebc7dd8f8904e6140c28282f30c0217fc3fc86d6844b00cc042882511a220848fa882324c2071c0e291a1038208543988fa104e608944fa89f3172200bc02b8f6902aa2024059850120390d0600a8211035e) (q (ReplayFast.packedGroup 6 0x7148d08f9f027a049481480132032070402680571dce3d94236844b09c63d0c23d805f0202027401e821309da25e454f8b351046055c404446d809a3b9c1e6815d0776071c0e291a1054a04f478d81252052004c80c81c109c63d0c080847b15ad0b3656c80bf160904f609e815d8026406409a81252052004c80c845f200a138481b815d0062011c0278ee71eca11cc166865b0026406422f8f992009057609290290026406427090370cb6117c8028633038a07040e380d1087e00bc271826b1f6e08647a18f9f00ce0aec022815c88bf014c26391b6859f0f341dd81c1038e034c06b8051053d04f60058129802604f480c412580264064092812901363b9a094c12502523edc00990190a9240141e683c309c613847a1903705c20aec2388c9a8253004c80c83cd078619b412886ff2495049600990190dfe002a04dc1312549004e0098f1b024a014c04d806f0902460204dcee708ee04940098f1b00a610fc7db8ee7059e04a47a1805f0212026c7cf80371d7a06ec04284a7056627cc81b42cf9dce11dc167443f838a071c10d807b005d0b3e04d8f9f006e04a47a1810900be021441288d1038e004c78d812500a607041e683bb1b99049604d8f9f200a190402284f30b3a16bc26881291e86004c78d81c1038e049407f82cf1dce11b402f80850526208c135922f01b2013c37b8f64859f0f341dd81c1038e011c097829f01b10496279859d0b5e134480281291e86026c7cf80131e3604948db826b008e3b9c084846d00be0a4e32080452216439a0aed0e321cd04a60098f1b09e604a47eb811f024a071c0e1807505ee03f2094c09b00263c6c27983cd07760b8c14f811d024b16bc0e0859d038e035c068805309a1026e0098f1b038a071c10c8051005e01e47c180751e8601bc773805d013604a47db80131e3613cc1e683c3038604941478fd705ae0ab46038c9b08be32840c192d881371614037809a825301ec04d412580a216bc0e0859d038e036412384d08137004c78d80512695004e00981251dce043c04d8f4309e616bc2ce80ad09ae07140e38075001646841499004802704947738033021e026c75e81bb1f3e04a481484790c6a0b3c7db806302ba02142758012859f026c7a180ad038e070c039800b059210fa094cf9f059e401430683cd015a0eec15281288c1b04942c2c4771dcd04a60928ee70c8e043c04d8f4309e616bc2ce80ad09ae070423f845115ae006c094800a859f04947738033021e026c7a1846d0dae20447eb88c30b0a20ac7db824180c60212092c09b1e8613cc2d7859d015a135c035881900160b3c1648125206e3edc12090050956248c814860d2555248e331828b88d60a2a306c0491eca0904802859d0b56154456f409b8c1a13cc2d7859d015a135c04d8ee704824014255810508ce121c8149103126d183627985af0b3a02b426b809b1dce169406e8241200a01bc00584f113e612ac2358cdc848301bc0268efd09021874228409b815a090404d807b0029026e12080dd09e616bc2d2809b09e1090623b84ed222e0274082805f1f6e090481b860d1f0600cc2768823104248bc07682ad1fae248c94a89f38dea40a2491c03309e616bc2ce80ad09ae0d547f986f5205224dc8028923013e3e7a491c59d0b56016432a886f10630b4411b833b0aa518367db803300be11dc2768823104248bc41891f519c20d3c30648318bfe197c332902920820bc423f8f9b2009183602f81c5038601e40d185690006497c0d68ff284830aec331892282fb119c04140ed842a20c48fa8245048203b4306817d100d027e23c865f013d258e2f581ee9033071c0e1806b1032002a4afcd15267e3ff2490ccd5122f34243fb8d049147225c5958b5b0fee2d7a44bc897166220045b148978ff21fd4596486d9f9e40743988fae815701ec0554837916a109a416d1e515511e3e3c7882d0202041476f482d9d7e0424788478f9d863bdc0878f3a89170704179c1c3041d02ce2458093159e1bb400a805d077607041e181c3041e108c21783a7074206cc0db8ad11586089405987b51e2902ce0e08a9912c6257c01980811046209444a80b315961b043fd8ad2816702fc05982f3101205547aa47798b5e1694278448b8b3a16942fe436b855e24843984225802a089403a8ec2844b3afc7698093002a017404e807b1d9e0dac769801500f601e41e180dd079a0b5c76782ad0f1e08547658ebf013a017400d83bb091608943218c83053a1de411b478f9d963b3c1e183c91dae0dec1aa8c968ef30c642ce85ab25120cf476385531dde14fc0a1803b142a146e48b816289173b4c00a807b1d9e0ab41e180dd079a0b5c75f83bb05463b9c13b8c8286d7498c771422584d609cc9788ecc8127024c06082250206041c75f4225802a089403a8ef6844b0304049810d1d8601d400a40c180de0052049c0151e0a01d479a810100de3b4a00ac00b002a024c0a780c0835f019c41b414f8c9a0134245851a8183024c00a81af079a0eec1e180c10432086c14e89c9029e09cc112934309ca0b62112c21b1e020f0c9968b90829f07044ca82191dfe02fc05c89d90a1a2582060c3bb079a0054732804b053a030404981af029e012401881c10272089477c8f5904e6228c2378abf16ee21c405d9227030908962d5859d00921544025822506e6) (ReplayFast.packedGroup 6 0x772275c4c7020e20d404f44c789de13847e7845f820e3cea168c0b3087e013c000832305a23d7443d84e11ed108a62708fce83bb0b74055409f8b5e16942ce85ab10964992000c0b300020774029804f00a2027c22f822909de1304191887b1ed20b4616888b689833e5431a88eb201108a6029845f00a2013c00584c71f2a3d6479b863500be0214411929d24c2242411486810656197432d900d2022130480444c780a6117c028804f05a213b419192610c66110429a800b12721a1c32e8795116e3d3c7b8822906321cac7b6864b0f21130634c87110c96454a22fc00b038203fc08981091f963cd42778fdb0cb624e4481922f24c213ac26380d6813f077400d809f01fe044c08483411e69027e04580b303ba014402780530042000494e890908be1304031809e89834a744848823245e002c7d582391ea21a6433882b912723efc32e864b1f861c44315445f9f2a3e2416bc6330cbe1a020eec0010166002c0e281c7087e077425084cf0a9a0b5c26080851046208491791f509d643947ca8fab043223cc017807508bd13060e281c700ba018c01782191f110b5e059800103ba153421f84c1010a017c16b454d801607040e380ff02260344263922b09d50b5e16b80848983002c26784a110464a74917890921ca13047d542d7838a071c02e8063005e3cc408e896083bb10fc00080b30382071c06c91b704d603fc16b81dd10e24a74042806300be047479842d7a36e03fc00581c70382036414d826b087e3e347c480630cbe0dac0428fa110424a748fa890911e624e42c240018166002c0e081c7000200c401c8037006a0dcc21f81130a6e1934267845501b209ac14d8f4f1f1215341b58fa305ae1ebc8ff858589de117a29bc1291f2913b6411808a89d7128426484cf1f9e43947e544c7801609ac14d81dd1f190dce0e081c706e5128e13580d888db13242678ffc85af07040e3900905ae3e8222fc1c1038e3cdc16b8f2e86e700c401c80371f963e3416bc4cf05360362144c4a103d318cc87540ef8dde002a059c01500fa002c03a80ef027e02cc3bc40ef802a01ec07783c300ea0f3416b805d0036002c270829703d23ecc7c48fa51e020a247d5429788fa45320f4c01500ba07a47ed902d1f423c7c804828988e613aa0f4cd4322aa005402e809304e221f494e808503d20aec641828906e611cc7bb42899fa611cc7e542718cc61cc412282bb1e6908e67d98fbb10f63eaa0f3c47d03cd07a679f84731e6d03be00a8075012601f40778fd303d23f3c3bc8479047107a6782801500ea3cd403d8fa500ba002c0f4814d09c23f6a0f4c46708e63f2c0f3c4c511f103be00a807500f6024c03e81e701de4d5c0f4823980ea116c270813f159107a69ab847909c23ebc1568f3a83cf0f0c00a8075079a01ec16b809300fa2b0428a813e8253014409441e1879a0f0c14491b9035104961e185a503c23f8c3ba8f75079a16742d5807b015610fc376801505ba15ac9258053009e4914092855f0bf217f42a78e9683c33f8c3ba8f750b4a16ac3e186ed1fb615ac2af88c082bb01640094133902a4b8a094c64f053608d2092cf550a7a3f2a05ac12d011a005201ec4c9236d004e14892f0801700f4009901904720494802815d1f3e011401e84670266021c09982971eca05747cf8013203200f42419029024a40143208045042610c42338ebd07a216bc0e281bb038216942d581c3104648bc930844121d608a40ee85350b7a14dc18c83df02f2078400d8f1b001609c405e84a3017e02d4404830909c63d0c0948a9703ce06947c141e783ce07a43034133802604cc80c42978026406401e848320520494802846705aa04ce02f813282bb0494802803d08ce004c80c815d009601547738f65090640a445b829705a3230c415808a852f05740258ee700a23c6c080846d1e8505760099019007a0574241902882bb00f4009901902ba08e62428ee682bb04948028633043200f423381c50382071c01c802f00ba0b547b28087104648bc22092eb0a6a0a5c81d413d8ca60b42092c013203211f401ec03d098e00f40ae8125200a004c80c813d01fe040422f8f1a827b04f406e8fb7002640641e683c309da08e456084e105c108e60099019057608e2276c12901ba04f47db8125200a00f400d801320320f341dd83c31fae0b5c1568ac1026a0a8c123933d1905131e03a8f428473138481b415d80de3b9a092c1251f6e04f603d803c824b00f4092813d00f23e0a092c125086e16742d581b31eca154429e8cde827b05ec092823b07860f247f9837b197d049609284711dcd0496037803d824a40a401e900508de057478d8125205204f401e9005047211b47a1809d0c6600fc218859d0b5e13641e683bb0382131c773810115ae2a7c4ba82a500aa08b47b28b0302b60554220805f1171131e11c803d200a16742d7815d09b23c6c1e683bb038216ac024804b0aa23d94152853d17a6398c05f8d448473004c80c84e3007a401409e815d1e360494814801320320f340e283bb038e3d0c27684731dce13840178239054a131a276c13d02ba3c6c0e281c712ee040404c8ee6807b04f40ae8f1b002640641e681c50776071c8d082a5007a00bc23684e1098f3d0c10d8fb7079a07041e1903705c20aec4b48999017227a2236c0130c7d00f60ae8f1b038e)))) (q (q (ReplayFast.packedGroup 6 0x27e65282e919ad00f632e87990d0500de1bb8244801301c40d140018002002c01b809f1e4900060008009013e3b7c77184751da600dc761810b044a002c0e081c7007a10fc76782ad14c223ec76d8879099e225406c826b05dd00f676f8ee308ea3b4c112801b00a6013c76d848f1d8e298401e853d1d9e252432e865b1de63bac373836d2439027e00586f9013e0004004822500163b8c0778eeb0cb610fc0ee804f1db64aec763409f8002002401b8ec300163b3c0338ecf044a3b4c0ee84e11db63bac04f86f91dc5027e319846f085500de03a80370682138c01b8009000208940e08edf087e00c4029804f00a23b6c7638ecd08d214f432092c5088209ac45e80d711a21284045c5f909f900de0008009023a0892004c0b50182002c01b800880bb06ac2b5403d9dae08941dd83c9009e0144763834311fa3b3201bc01b008e0052004c1c1038e034436280d28003000400585af0b4a002400a80750dda027c2784009807a10fc00480750161002601b84670016216400484e1112100262d785a509e2002c01e8008806f002c00086f9024a00f421f805d016200f421f803700c6017c7984037807a10fc04581c7038a01740178219024a000400593330dda00da02ec1250002002c999803d087e022c02e80750dda04a401bc0b3006e04d47fe886d00724d3201bc1c1038e3e84804803705260214135882301b248bc65741358382071c09a826b01b2128409f87310c0a21e209fcf891f5600dc9738184826b0dac7c482931f55049600580010b5e169400a80751a2502ce089845e813f002c37c8000811700f4005808b08ee11c47e782971f95022e04f80751e6a00f421f80791eea3e94031821500fa070c05980931e0a022c019809d029a208c7ed84e1027e118c22d8b37156625e40bf40b3813e00f421f80751f4a018c000800b06e6021c41091f504e220ba04fc03d087e3e940318001001607140e081c7002a00bc1b9933304323f2c7c6864108e2021c411922f24c2061487384a1094500f600d801500a600f47e5847100360054027803d1eaa01447c680531f96000400580b3013e21cc7e340b3807a006c00a80310002002c37c8fa51f9e1bb47ed84a701623cd204fc1a9024900f600d80150002002c01e86f9013d02c608e8340813f018c3358051009e014c01880210016190c448809f01623d740898085104247d439886ed1ed102c6029889100c649244118821245e47d439886f700a2002c3208186813f2244031800b1eb23e547fe811324921dcc4358821201240348fa86990c561c44808866511e213bc79b403d8002002c37c80b1007a000400d801500a2013c029800b0b3a16ac2a8809f02263ff47ae80b30a7a1bb40f0901d204a1fac67d409f8002006c00a8051007a02c40298031013e04d40458823104e48bc92681471fce410c7c9414780360054029804f00a202cc2d5859d0aa2051c7ca853d077616941e1859d085e17f421285f91c8d051e19284250f3904d62d5859d00360054029804f0aa2002c1e681c107861bb487a80ab05ba24745668a9902b60e5c561409f807a006c00a8051009e3d3c0298f590c8200c4000800b0b5e07042d2808b104648bc930818521ce128413586ed013e035a059cffd1eba003c4398fea816300f4000801b002a014402780530062002c7d58f511f12190437c8faf02264bd4045409f823a13c201ec01b002a014c000800b0df22242000c00108f60004059800b08ce21642389000801304d401e4001800206ec7d9806301663f4c00490010072002c0e081c7028e006c03a809f01623cfc0428f9d1046208414d922f23ea036495b84a1225d051e00080b3038a071c0a38f9d043201440174147816606ec0008fb31fa6018c00490010072051c0428823245e1904058804f11763d820ddc00101663f4c0049001087e013c0288f611f3a19040a3808b104648bc37b41478226041c41990148163002480086410072002c0e081c7013e0214149882304d648bc0a380d8813f03fc089803d2029002600581c1038e014c26780d9236e09ac14d8f9d001210fc7d94009806e03fc03180851046208493091f521ce1cc42ff89d520590006059807d001607040e38001013e00c401c803708da14dc06c81dd0536002204fc0010166027c0588229087e014c2708ffc816302cc000809f016210fc02980511ffa3f2c260810709c63cda058c0b30002027c058800b038a071c0dd91a103ba003c80e8fcf1f5e18d426341bb9f560b440318fcb1e6e041c0dd808483bb193494d41bb9f964d5c11c40b1801611b405681bb0382071c00d805d00f601d406c91b705aa0a6c07f82971f2a021475d8fab05663cda04fc0010166002c0e081c7086e077404f801b00ba01d416a84c909c200f406c80ff04d60a6c04282931f1a02c411c42d59f9e0b547d7409f83ba000404f822989c23ebc031822909c213bc16acf3b020e4d34479409f83ba18cc21b80010166027c7d28fcf00c613ac02782d51ea913ae00584c9038a07040e3803d005e036407f821904d60a4c7c6409f85a24d5c04f805f0472041c042423990424a748fa8909127a08e204fcf31013e131e031842a85a301f406e8341013e03fc090865b1f5e018c4af41dd800202cc21f804f05a2131c0ee810709d63d742718f2883bb0f341e18fcf09c6) (q (ReplayFast.packedGroup 6 0x10ba765d0612136043c8874ec7a0c24144082907e9d870bf40f9406b80d6026400e80fc925708948f3811483e725e466a41938bea257c0f984f1032624aa74bc7ef1cad3996023829c80e301c40544d4981ba2fe637382dc80db01b49394365a3b60d924eac4670d0525e6211807284730bdc12e822d883e2752067c0cf0bb2139a039c07324f2117c3a5892082cb30844488d1880e701cc4858073045a34242038165070a0e9476388b5240608e43fb8e6485e7051c9908d52847314cc93c416585e605945c292791a1201cc2998407047222d476389790e9608a419b821f06224c9c34486750f8d275637392468ee71bec3e7453387ee3afa245cd531aba352405d816085e749e41fb8ebf1a1201cc20382f3061a248419bc3f70e9608a435d893885e72e1411c88b51d8e25e46518ec3191d08e6901822d1db61dca116c3db07b22e62039c07305c649e41fb87d501fe1b0c0bf87e310d61d0c3aa89db0b4a3a5c1164073a4f23bcc0398d090472101c1c287f71dad08e693c83f702fd01ce93c80ff05e6342493c848b0a660c3436183f70faa275419b81c3032a08e420e837f04360f4c33b826123c201cc99281f30b2a1fa24eacd0924f2122c299830d07ee1f5407f8ecd06dd14ce0a983f7080e25e43fb8f0d17f20f6c29981ca891749e43ea8f11091649e41fb8f11061a0d1c3aa87430faa03fc7654605a5f2224219bc407170a328c6098ced07b63b9c44842f385e609741fb87d50d860bdc302829f0432083c20f91fd06220cdc1b785a513a93c4693c83f71a12101c4bc87f702fe3b5e5fc8e8b07b63b5a786c7f702fe2fe405d8e8a9e0b17c422d4f018ea205dc1a44eff8eca1b443f64ef98fee3aca77bc74b08bd3b0e05c83f7119608a475f8ec30d3e2982779c6c304513bbe13288a69dd71b0c970458f90ba039c491858f03dd122e07f848a9dcf4be40a34ed391fa19dc16c4773a4063b4c1ed814711060fdc7618d530eae02e43b94edb82a605dc0e781cb0b8202e46ae4ed78a66051a769c5d70ba63b0a3b9c7e906921a7c3b94ecf817647a2766c7430eaa3b2e10781c3032a08e420e83d306fe19dc130918d04a13b1e21382ef07b62e62761c3db0eea051c16a8d529d7f1b043f34ebd87b6051a75dc1ad05a13a5e20f820e8f3b1b1428585d10f3939965fc81471d15398e65180e71825059607f8d1482c313dc21c84b4800b059400281609a8b17d43738d449b9b165c2d384d89a8b03ec1694d43832e0b4268ac977041d344e25791ba908b16548f1448b8916211266fc0ab070132fe3ec826107a5248e0df885d1116248c2ab4caf8be20b4a448c5eb11212fa66b7879117f906360c9818c97a701ac04c4b918e7e0d1a59bc74f0d1a1f3a40ec81d10c52cce68c87911749285650a8d2a92bf03dc4af4b038a524a0256fc0ff041d2b5e20781ee81f303e48774a9781ce103c4194a61a62228ee4428856942b1e445dd497992f234124f9c5190d3501de03b825091bb237435649d585ee08b24bcc38b198925de0ca82d092eb111426a495f81e600ba478c0ad04490f361e383b9079a23c24a4c169005d24f6188871c826704cc15c4939868a0d1c02a8234914f126c34e422d84ba0fcc90a82dd114e0a7c10d80a300e60b3c11691fd061e00ba491c2bd06b607aa48ec85110ba07ba485c2eb191d23f616c88c105b923ce029848e91e3483494c83d291d70ba41758d189173100c45c48c180e649ca45dc6910e1122e62008d889123039c0f74879830607aa3bacbe9028e39f21a5c77506950cd61f9833490e733b40a38b8490e322cc213486d80a61152435c2e91945212e22284d0906b11142aa4335853e0cd41e946cd8d4e1b32419c5e903dd20be130869c90331ff475a461380a2184a40ac1830bd207b2408c1770aa91e7605684e68f23171c9904779849a0df23bac3c705491c8e391931e8ee7088413f46d78efa1e0431546cd817a0a02332c6df0c7f1b8c315460d8a221c22303c5f109e118161f982f7045e097414f45af8a221c022d2c6e10dca18aa2c2c40f14750ace2f782b28527105c14940c188f603022a6c65f011111ae2358a608a6f11bc7cb451b8cb64afa01ec631007913f6298931482e314a40b844ed806a4af21fac3f5234513ae17f918289b711ec26d404180824b6a266c0630999132e02188ba887f0f9421f43418bde0d02264c5ef030908a61fb8228844b0fa411241dd8b96077204dc06f0135130e23892ea8573010c15c44c187ce4b92251c649046d11b634b86da85a317d416840b58ca202d2123c059048d117e2ed931888b701ec485443f8b8a4ce21bbc5c50a664ce21b9c77d0f024cda1a0c4950a1213c2177c3d905d6109a16ac5c12641051e2e2814685a3107c07d81f2834306848c342b38a260a6e27885990bf90a5e04e803b0a350a4e17c9209085d09c62ca859f048b1d448ee4239832a10741bd42298e961f8a112c5c703a1078636282a283bb125428484d683772f0405d8e2c830f144c2fe41858b9614242fe413f827e13c20bfc6cd0fcd053628584e6828f02ec0e8413f80ea48f2009c04b002504d624a85b1098613c2092c4bf099616c208ec11d255103be031893c818318cc97587af2435026e242809a816b015c94340b38ce617c4243864721e246142e8852925d902c62e884951395) (ReplayFast.packedGroup 6 0x21d4936481787be205a7ebc71126461e2a18fc31f04f522ce45988149fa70e1c71342ef88020bba49fc85110aa155c44c893e84db09b42ab481790a2215c2ab888506370ec418d827a82b305540ac88169f9f09b41d94fcb853e01442514fc7862a3f0e39e884e99bf1e0c0ce8cde9f7f192415049758a3225d27ddc6fb0f993ede38f87c89f6706742f892b2847f1b1411f4faf82b64c227d5c6450ec13b9e3738ee6918319b4460474d8e9a1f3a7d2c3e10b82056c0e74815881620527d1c05925210d8e0c185e906c6476c0f64f3185f23cc27d0cdf90fe637627cfc0bb16650cc691083309f3b1d343154b338b8e0fa459982249c3f0a8c14f8c8980a2322239cc02b0042034a39ac7351c3e389a39ac7351d6a1dac75547358ed21dbc75346038e72180c39a4f9b87b20a027ccc74b1e213e5e2f5841303d93e561fb87570ba61fa24b1c41312c53e4e90282ee9f1321443c842d38dce0b4a7c3cef10fba3ba20f9c401084d01ce03981f29db71924322834880e701cc17c8eda9edb03ec7b64edb83e60e8476d4f7581ba0b6a7b6c6e705b53da687a82da9ea311149214f4f8d123d3a525ca4b0fe62a12131c26325e53cde24d89ca9df31dbc3f64edb83e601cc1f58f309d970fdc9664e978ba2444240cc8191d2d3b1e7638ecb020204248614e979d6e3be472c481990321fcc74b407380e60e840f94ed78a6216c2731c23b06f52fa6278849b232905961a18653068d01ce0b2807302ca335240cc8191cb528ee24a850b09e21b7c7b648eb8eea2242125c8eb0496365a49ccd6d0fe635ba0b2c20502c91dd643283b28c0b0d1432789388b231a4428c870089170a0412988870b2222c425b416582ca2e12125c2e905ce34ea0b2c60502ca092c1fb8e6311961f8c3f2869f0bae122c7c346059eea059612583f71cc6232c3f18ebf0d3e18140b2848b87ca02e417382590eea078651d828082cb1814731824b07ee1f942d987e30d761abc34f8ebf119607846b784110916217c0fd8164891707846a989fd2406231c0e6848b02a60d1c18884590c55181612583f71d7e232c0f08d1901721dd4428885710ba22140fd8dc51cc6092c1fb87e50fc61a7c0f08d19142e16642ca86bb185a17ac20981ef01ba18141a282211ea209fa302c3bf062210bc33286fd09e1092e12586051f1125e611d837c849725e4125458f8d3e08fe28592ac847b08fc11e928c85e7139c268805324b5092e0de8e6303c20bcc72c8d971a761f441f3879101720b9c12c885110ae221413d8221069205cc0b4858f068a0ed452580ff0495163e182830d0aae102470442f387d6328c17981fb1cc6078476b8be907ca0b9c12c8edb060a0c342c74edb81720f940f08345068e08847668eda97d307846b68d6b0fde35ba179cca307d6398c0f081fb1ea23cdc76b821f060a0efc1e38311061a10bc17983e504b2163e7b48eb717d231ec2c788509ed30f940de87d30aae21443c88d0685e73b5c6b692591ade05941f4885f24061f3c179868d1ed13cde1a2834702e64a9c3e74e639cc63cdc7c4c07317913e1e0f080731a753dd60398d969e6f3dd473180730eae391c3a58f371cad3e0e3fb8d6a9eeb398c7ba4f7fa47a006c92d4f7583c201cc72c8d971a760f9c3c882e704b202e442b888505021a7c72d871f1a76365c17382591eea38f452580ff0fde395c3a7873f0cca142c7bdc3030e0d3dde2e884d09eeb0f9c26092770d993dce2fa82d29ee319d43c54e6383f618147b88e630eae0fac5c28ebf1dae1dd4428885d18262244684458f90ba163c4488e268eeb0f9416a87749cc73dc43ab8db1174a0b54428885d185a37142098e6312c53dc60f08c8e9017202c0434f618b1e2142766ca3b04f52cce42d8ecc8c0b07ec3024923817224aa302c1e1124610545998ed71a0e323c5c28d09182618143c84ed7881e104463d4b3383c2370c6e28c2d1666104c2f5885110ba07b40bd80ab1dad285632586450e01248e0f08f511cc63d8450a84091a0e323c5c28c130fa20f9c12c89230f213db628584f10dc618ac99b865109a13da637d86890dea10b43154f619b1237142068f609ecb09644144f619b8637146168b3325f2258a7aec5a90b36154250ace25142a389c6218f5990a2104442e88909247248c4284f558172426a7a8cca305ce323a7a7c6770f8d092e125820e9e87479c08c4f3fa47a006c8f64f3b81ba045a79bc57d0ae238cc22b8e4e9e6b2444482424b834a257a0ccc199049521ae4358cd483c307840f94f31882e10ba797d161085d07861d083f303c2105c17a842e83c307ec0f04f2587e61d5436487e283c30bf460981e107e610bc20a8cc483c307842058ca31a1222442f58865129e276c1f986c31de610bc3f192ff1a0a0f043a187550b321da43f686d11e493ca63618702839b02ec0e64f258e061a7478fc66b0c553b0e1f4814683c307844bc8ec3082e335278dc6910c1907860f081f29e2b0fa48fd4f118d221f3a786c6890f993b9e2858706927b14bc3bd873f127921ce8f888a70c55078676184191dce0ffc1e08d0707e6328c6098d091122217c9018205170a0fa41128873015a0782773c4291d850b8607d82e09c3f388c3b38e1e9daf0c341bd4ec392f233541d08ec29d9b25143ef4ec392f23b0c66a495f92be4a12761cec307e6))) (q (ReplayFast.packedGroup 6 0x246a918c26b261219540318fd50ce240bc9188f192536405c089836aa4634c24338902f04d6018c7ea810d06d53c7e3ec87d71e3d047e028828f023e48c299ec7d90b5a0f442d1859b0e2e404a99dc033006a3bea99ccfb90006018c23d88fea667242494e8254a65b12bc87547a38f4623d2988c67126124c42991c4e11dd909562398254a63318bc33f531588de11d47ff531189c23ffa7fdc7a50f763fea984c7d90fae086432a862a85af18dc29d84a9087502260448fa905ae3fa2044c7d90b5a1f5c1e885a30b36086404487170c56196433893092016404c3d3876ca61318cc43d86830f4e4122498d03910f6401a044c64f0ca6022432f89311f81022604491b3207900de03382ad006d4bee32f8682a5ef1ef492952cd86761d8a01bc65f006d49ae1fb85cd2599441624a926a991300e431c84408457190411548e5867a322244fc355071e227c88291f511c94416450889f233a47d488252f58a7e32ca733c28f048d04ae257803f0256399a882c7370c164412976c59f0bf94bae2e8854e845708ac22149339266116a797c3ed1e5d4b0e2e592c30bf94b9e1f887e2a5cb0e9c78852e39e2a4be40f652df861a0e5c29c52db8d823f6a939c3f11d7d2a8655092730d8249cc2dd92db153a0fc43f38aa0a5b716ec96d880115514b6e2dd85b5154649cc88892d9953a46363fc8aac8d6b1ad421648538bee214a794c3e1039d3c0617e8f28839b17140e64eef87b63c02457c3fb231921e6205887884c703d413146e98dd23bba076c06501d9103620688ae86ef0f941bb52d580f24bea968cbdd0ada2f6a963c40d1b0d4b16666857319a54af620384030802363295dc3e503a149b61da837e9e030f94936430f874a3c020b4c169061d4ade2dd85b717014ac62f185e50bc231d2957c5e30bca2af256bc0e715ad4ab676381070206042c82b52ab88420f4a954c5a30b5a13c2826c11302224132953c02300360342952c6790c554a866da856d1b794a66639856d18d54a4e0298450a523181c232486d899e21b2946c5b70b6a33aa133c2670d394a263a7928880af015c2275289845e195a439c62b04c221ca943c61708c94a062d385990aa549e61738d40a4ef0ba41758d1ca0431074810402980c623fa00fc029003e035292cc21924b149ce2dc85bb155549b61f48d3e97a313e427d8bd0954316ec2db8aa09f2b1b0c7ca52658b7623da931cd0d0afe33a292fc3db03a1496610e829ea3cb38d43fa8e38a1a7193c367430f8a620c3a5c6d0d3171e0ba45c650d385d60b9c5d0427584ea09cc869434b86964794564525591f211344068651069149263238452a48f2bac57e82e5166149162dd85b70b6a2f6a02bc05900ad319692285750af63192922cc690ada31c2829d05320f60444841522b8bae13424abc61b12ad2da605d8b68a443031c01747898c9e1e22187c30f25a948762dc85bb0b6e2f8a00ec01d003603f290dc5b90b7616d45f64d139a264712904ce3f1a7a10fc5e551ff8c9a1132436c64d10d925260248948a3fb303460a838b181547ee1ed83d907ba2e725b6c0bd01722db21a5c4fb09ea2b2a02bc3f300a6015c1a54ac1958239442bd8e448ac7158c36c51e381762e3a641c8151625301e1738d94967313744e54abf957e301a59acb39169a15fc59a4c079932478c6434abf99062afa067c6c50a16033a557caaf181a0ba460351f7a3ee39242bc8e34a3ef15fc2bd8e2ea3cb13e466e51e385ce2b1a560c5750ada392255fcabf1581320e17582e919052afe1728abea3c33e948eed2f910290096012801b02f13e7639e8f9c9fb7174c7ed42bf8bd621744a3888b03da1fb415f817b258d24fe203840518f51bae0de815b127e3e9216dc24d0dd60b6a8edc72b213546e618390e2a087194c3ad4ded9bda410c6fb4ded8e5237b20b8c5d502e146de828862aa347194c3b04009a32a00228d0ccc5196a0e1c66a4e259c4a37da8cac029004a03f218bc31707a5463636487470fc5461e1938325227146163da916ea3070e6c21747198e320c5a8c0c30706c7102c1b1509987c2170484c5161837a06fc5b851558c961d8240bc7510a710c760de8817063a074a8a6c1a503c53be62068ef891231044448512f8be64aca6f6c7271bd9449e1f886ab882a1aaa88bc307213544461f88684a21f0704058510b8a5e16c2877c77b0efe47c2874c5d513951c5e33a8716a1cf102c2098e26a1c709641ef880e86430f8c3ef427d9106203c190827c89170c1c245497990be218c407888d060a25e415e50dd902a33f2454c3fb1151426e1f0900d1f49418697c8a96a0a300ac01380fc9cc70ec41828e630579410e3958e9ca0831024893503b88120c1c4144faf87c23e949108fae8e371c6c2988316a06f0e9c21750338d86387c3f14c798fe631e234ac5950d2924b649687cca05b00a400f80d29df3179c77c50298d3e1c7c3ef50258e1613943814e25870e38920bfc3fb02fd40860ca9284a03b1c9498f50198f061f32808ca4b15013e867d08df68d0b174c342500d82b60cc2804c04701a5401636087e0a00310042038e268d8f175c3634ffd8bd23aaa7f9c7490f913fbe11083329fd71c443c54fe38d3e4bfa363c6c70e8e1f827efc5d70d820532179c5d70d8212541794fdb8e921f8218ec325063a4a8413d4875809e) (q (ReplayFast.packedGroup 6 0xf1407f81210482021416e805f014302ac799403fa212090201ec0110fb21f5c10c92fb007a400c81581290c9e1bf478c876d0c563f5401f8fb50cb219c481782af01363b94025806f090a43b414b82368137043403180a0807b138401e86fd200e40e432d809b1dd200e48038011027640f427484eb1ece1e54153413ba572486496e409b890a04ec876407f890a04e4876403d848600f403f8fd905da4864144407f802201fc81c81290f12275c7908eed0a32147c0868ac880ff004443d8903121248bc94e828900fe00e401f8ee901363c7203fc289002201fc11a8653257240f203fc01100960144774807f1e390a2600892f113ae00c4144424380220f3c1e28219200e402c7e6864f0eda4cf47d682d9027a0abc3b88c9b00c6121476e403d80221f642d683d10b46166c10c8243126221ec094864f1e421db438b803f1f7a0224824891b007a411a176c01110f63f72121d2fb00221f642d683d10b46166c10c82431fba3f64094864f1e121db438b803f1f4e3f943cf87eb1a1a1f1448d87cc848724048fa8219048640e4327876d1f7a23ec2718f488487196c3ec83cf0b5a1f5c1e883bd0b46166c10c82430cea1c5c8f88653054640f404d80c11dd1090e482889504d60f3c1e287d510860b641218fc5055e32a465387f305d9210e1e783c50c17492c0554243879e0f1416c92fb0022210c3db87eb19d2343424287cd08e63b42117c0110fb20f3c2d687d707a2168c1e2859b0432134c7ff92fb202e182c117901b0c9e0a448f8876d0e2e3f4432c86711f620b64813901f055e21ec6548c9b120211748fa8ca10ede090a117c60b1ffe4bec80b863300221a7c47690230f5e08bc80f851b120648bc7a38f130d430a3c382422f8c1608643eb87d90ce218ac11792fb202e23b481187af1ffe00443438903121248bc94e82b91ebe1a8432f865d1f62409c4208f7d254a06c477046a1a0463ffc91790170c6610c42cd87d50b52153c95c853b000e10ec67c8cb30d424072476d2fb202e3ffc3ec85ad0fae0f442d1859b0faa086432984e90e2e18ac7af865911da409c7f687a7054d182e7ff92fb202e18cc26980110432182c78989d720363d1c9178903138e408c329876d0a9a3ec24ebc7d90faa434a4e3cfff095e1f7438f8fff0b361f542d4854f0a763a02305c051046a194c094901b09a6182a351c6a31916271c35091f28d471a8c35389d723e5182e8118fff0b361f542d4854f0a7633ac64686a719f104ce31982b9026648bc305928a91bb23747a347b78f2a3ed43d587b71f821cc47d442918fb21f5432782910d9d3d7681e81291e453d1e01f932c9df712a425589499ece04a477d4913836a3dba275c65309d5243632984e911db0cf47ae87608f4749f43d143f587ea035a33bc7d70cee3d1a3d1ccdb19aa1e5e3f88cd880ab015488a47598f3e1e5c81844eb8fae1f542748f5d0eb104c61e783bd0261134e2d6859b09a604a426844d98b5a166c275824709a61be426c44eb879e16b41de859b0d8a135c37f82a2826304c409d82a283cf0e3c47c401188ce079c00890ed0a2a119c4a481e700221e6498a846703ce004487683cf077a13aa3ccd0ed25f60f3c1de900309d7091c27588f88cff4bec10c86550eda3ed49188246871f16b42cd815d1cce135a0f3c47b25f6252480185a30432166c3ec85ad07a2195438b90350eda3ed4233824f11f23e8c0f3838f2061079e18c833d03cd0e3e18c85a90e3e37bc19d81e78f463fc209ec7950f4e1e647f48731201d00464a492fb08ce3b9476e824711f2004431786c51dd1004697d8ee5266604f44a48edd2612168c10c859b0fb216b41e886550e2e3bd43b68ed108ce196497d8ee52682243448791f512060044670867f0ed2279a09ec21912923b7432a876d1da2085498486711dda168c2cd87d90b5a0f4438b8ef50cb23e8c18c846700b24bec77284751dc2079c9a08ee91226244434b924d11da1c3c778813d1db21e9c1ab838ea6834c243388eed11f21284123826b03ce18447744c979dda3b441e783c505b2325c76a494988de252299fc3cf0b5a0ef410c90ed013604ec89a82a3005e05a41184949a5f6119c2388ee521da14542349016852f085418c8431079e16b409381311e823c6489a8067005e25240a08f630a7a0a5a97dc2190c923c7a64bc2af192d4a960308254a347138c7a544ed8d02240c484922f253a3cb47e68f5b1ef2044c2764f2d8072495a3b6c7d90fae4a92191cfe920063f3480781130f620c8c3434723921e1c8c354447388e61f642d683d10b46166c10c876d1f8a1c5c3298fc109861ebc947476d88e618cc01c87d70faa19743d28f2d054e240c7a9922f06764bec95c853523463f0223cc11308f24c243388fbd0b46086432a859b0fb216b41e887171f8a1e94191876c9ee31f5c7b847318fae1f54398533388ea3b8296ec7af21c14a6e32a87d90b5a0f442d1859b04324b74318929b08f21c5c34387a520954c063d7900ea5f718cc2399300a5bb4b743ec85ad07a2168c2cd90230e2e409c3cc867ea53718bc318903d03ce408a341c65f00c63f3401c863312363f8499987af0d05246e31987d70faa0cf43298761208614d43ca844124324bea2a3c6810a8e0902398c33d208506be03184e109c640bc7a086630e62041c43e81af253a) (ReplayFast.packedGroup 6 0x25c33e8903245e24dc45b80c11eba13a44a440c18022196c01e8633012e19f4481922f057214ec21d81b11df5025e01e84f309a61f5c10c879509d61ebc3d2903d2096275c33a91f080ff001c01e84f309a600443ec83cf0fae0f1410c902b20063b94094864f05223c643b6862b1faa12ac7da8671022240bc16c82af1b3e025c5784007807a00443ec87d7043201fc00380c1200640bc338862b0ca640c416b88bf246e06ac0d881b71f023d8c7f8832925a50306060900b04321f5c3ec86710c56194c80780110b3616a42a7813b1f5a06dc7f492cb1ef2069c7f483bd07963d6c0b2832925e904ee10c87d70fb219c431586532602403c01e862f00de004405590f5220e0064154834f1f9a3ce4085813b123206a47bc90130cba1c3c2af877682773f340258011077a0f2c223826b046206c41a340c1807a01bc27980c1015604ec0a8c91f02970b24954413b818200f434f84f3024f0dc438240c1802203047de81ab036e3e149658ff6818300f4254862f09e6134c3ec87d7043219c43158653014203047e040a184321f5c3ec86710c56194c01e84f309a6168c2cd85a90cbe02841c2854f0bfa1f3c6758ced0af633ba050c2190fae1f64338862b0ca600f400880a121ca48bc96b40a18022010c050922f120619f43d78913024d0286008843b0a763dbc0da8288800f01fc34f803d09e6134c00887d90fae08647728eed1dba18bc3388431095218ac3298ef10f5e0284760813b257e240c4808905245e467446892570876001c391860f02963b440a88ed5051e1d8c18c86a30e65054623584ef1d89052e03d891f00323b54762810b0a0104ee772865f1da201ec48f870a814312a43178937117a48bc48889030cfa182432f86ad1da209dc03d891f1da901fe01e80a11dca3b7432d807f1daa04ec1458ec0827700f436884f309a6047c954407f807a1b4434f807e81df046c05191ed005e059c0d581508143028432d862f007a1a5c27984d3002204ec329814b01de403c980851b120624044878927035e3ce408f8f0f095a1f7435441af8db60aa415d80ab1f5903be008803d0276194c0a580a10cb603bc48192bf036e049a077c011007a03bc254862f009613cc26983cb121e48bc3088937116e09ac7918f6f046204bc0da83f481df03bc16b414b8da21a7c279870482770284025803d0da21a7c27982350d42012c11a826b0c5e00f4008821902764cf4787813d095a146c79a86108277012c11a826b0b4608642cd87d90b5a0f4438b865b0c5e00f400884a90c2224544879227120624dc95f87a51e4d0286025803d0d2e1a7c00890030c7212a40508fd5027608d4309826b11ba3c6209dc653206200f480184a909e6134c060c59b0faa16a42a7853b0fba3a02050c6d1007a01fe279814a807b08bc050803d25f601fc772403d8182028497d9003045e00f401c863925f6004409d8fb500c64cd400b8823206248bc32984e91e8e132c30990aa82774bec008821901561db416486531e8240c402f801681834bec050822f00220f3c1e2860b1faa06bc7da40a181420304988900a8183028411780c100fe4c8a098ccf90fe233ea060c0a1045e04c414b84e1208e04ec7de865f018104ee87a836d209219740604131814208bc27080110fb21f5c10c81310ca613a43158f6b0cb245ea098cff7208e130c3dd928e824f1ebc3dd8ff8814308bc01e862f0022196c050807f024e3f3476a803902761a049178909253a030445b933504823f82093c22f0142049c03f865b007a04c409d922f048600f4317801104320a243408901121247d494e81e9201e194c3b6933d261e3eb20f4c62f00223d1c008803903d2128445b933504aa017c1208f23023e3d2a120c2190ca613a412042899fd23fe445b84e91ead090e117803d0142049c32d807f026204ec917824309863fa2121c71f0cf61f543d887dd0f9e342a09dc65b0c5e004496b4131807a18bc0088ed90262240c3dd867c82633b7401e862f0d3e0044917919d1e8e3b0414786130ec6194c18c8ef10f7614ec7c38602824f01fc32d803d0d2e18bc00881311206240491791f5124e04ec14b8289024e3b747788f4705723b041218ec885131c340554127852e48bc01e862f0022049c2668fad1f823d1c15c8f031ea6090e14792cc824f00f414b865b0d2e00448d18243042a018c670834f024e0a2214bc7d70faa2432144c65b0d2e1f5c3ea82890cea1e4c3ee845719cd0a2638f862f0cf60a24387931f0f8a2782144c4e31e99049e917803d0c5e00443ca81270e623dc4809904b08623224390931e8277004476a88430d063e9a098c03d0c5e004433e87950e6200f400881270f56412c2a686771f81049e3ca87310cf61d62077d22f0f5e240c28d40a1845e00f434f80a1009601bc24290ed024e04c499f92870469028611782e30cb600f43178011079e0f140508edd0d0224048fa80ef0c163eb2077c2af01dd04ae19d9044814308bc01e80110c5e04ac43d8901124e028409d82a9055e02ac781413b8cb611b401e40a1802221ec4808927045e196c01e869701421b6c090c2a9055e02ac76840a1802208bc01e887b00721b44484929d024204ec0838901124e196c34b80a08487138c79942418eda3d4a050c2e3079e0f1436d84e324960abc050413b8a222b22090c2e3079e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b2a041c74b07ee0d1a040c30707121dac1b1407f8d221c2a02cc7511021015617a9228807b105c879403b8b9a00de2f685fc80330fb47984011808a08aa006c0bb20ed001e02388f2800b0404040400384321f5c3ec8007048e19547d183190006006401b803d1fda001429a824f10de0e3c97d800d22a627ca006c7d90b5a0f442d1859b1f6243c438b8ee111ea409a002c0190006001497d9016800b0064001800726120014338901e800b000c00c803d1fda00dc0038fa3063200440028fd10d0e241c9269304800b000c00c805509d23d7c01b80071f460c64123826b0022399c0ae8f13203600ec317851b120624244879267253a18440028163017600340a180831efa06ac77040558032000c01e8fed000e4c2432c8011204646cc0018019000e4c247d18319006e408c3188903233a1cdc3878675204d00f600c80071f464c2432a82470b3616a419e80550aa621bc1c792fb0ce21a6a01bc0030032001c9848fa3007a3fb419e90230f5e1e6c01b403d8f521eec01bd0270cd2405a00cc0071f46195400c833d007a016447c836709b200da02cc007003200f47d1833d091200da01ec03d000e3e8c00c865500b2141c3ea87511a0a343401fc7f11a1500f600385090a4223e201bc7b90f6a3fc2014ce770fe239d200cc0070032195402a859b0b52154c02c85068033001c00c80590caa141a00cc0071f460ef41e585388007001c9848675005200647fd8037000e3e8c33d9121000600442408ce4803300dc00180070caa166c2d48f2b003100de003865521e2000a014c003000e10dc2408798800700f4003803f00064bec33f815d2055000e01484f3000e00dc10c80070caa1db401f800308f23e9a001c00726123e8c01f82190caa1db403f85a30b361f642d683d10e2e00a419e803d09e6196400880630006021494e8909253500fe0038fa300520cf401e824704d64c240088ee91de204a40ae92fb0ce23b0476a8ee51dda04443d78121088d00a600393090caa1f642d683d10b460f142cd83cb043202240148ed90eda1c5c3388ed106fa3bd41ab8c968053001c98486790112001c33f808900fe00f404d81290cf601fc00393090cb2091c135865500221f642d683d10b46166c10c87170ce200a401f80a11f923fdc04b8fa8814302847e287a70595028603188ff1fca0dac824409b800e091c13593091fb23ee4338806306d640e2044c03d000e19543ec85ad07a2168c2cd821902ba3ba47fa92fb0eda1c5c99c902a806f0e3c01b886e80ff00f4089810f1fb204a478440038cf6001c32a8011006a00fc09480031ece23fc02a8ff4807f001c32a801100664cec02a8028807b1a7c2798007261200f422c81e680533c647818f2700523c2a01ec4f3000e4c2497d86710e0900de003865500b2166c2d48830803301542a94007807a13cc01b80ab00f6054410c80370eda18b400c92fb000e00f4008803f20063f5401c84a921d6044c881403f80324bec003807d007a13cc2698011007e12a4050403f807a086401b876d0ca64bec0038011064600f40038fcd0226006410c80370eda18b405582a921ea004448c836d202604f432e844709da09ac095403780324bec003803d002201fc01f862f01123f347d6803700c63ce421584ef2015022601e80190022001c97d807f007e3cb491789030a9a11cc044403fa0063f547da80390c7212a4089803f21d501fe00c92fb000e00f4008807f200600e431c84a921d622f4468850125f6001c01e84f309a604240878f41023e3c6203fc019000e00f427984d300221f5404d8fad0a9a2414468807f095a3c3c309811f0ca63ce480781090a0a17dc3d187dd06022b4a050c48f19b9026e0088007003200f4796922f1206153497d87b70d0d006697d8007007a13cc26980110fb21f5c10c807f0136401c8158039095618cc78e8051014240e4338862b0ca640f400c8fb90cbe018c0608fd9023e0a3c7a2823102120214411929d245e242415c91b31ece0cec7fa40c18cbe044c2a34019813608643eb87d9014240e4338862b0ca640f40039007007200f4008807b123e00647ec8f450226017c98b40a181364bec01e84f30da21c1404d803d01423ee405586d109e6052a050c09b007a01fc80384ab1e3a4bec8158633000e00e427984d30022018c253842b1e8a047c7ec409b80fe4bec003803d09e6134c00887d7043204a4327829113ae47c43b68671013612ac78c8f211e123c0c31984c681370864327876d007a13cc269829125f6001c008900302764cf47e68fad027a018c3b84097855e026a03fc00700fa4bec01e84f3091e00f427984d300223372003d2fb007a001c03f80971dd23b7409481651d82196c1454097807a13cc26983cb0b520864025806f018204ec0b29039034e3c740778f45012e3f642358166812f030409d8165034e3c7410c87d70fb240e4338862b0ca640f404b863300de012c01e84f309a6004448f812f051e3ee411880d701420c640b781331df5069e060813b02ca40e404b8633007a24dc9178903002219f432f816786e23ee20b2c03d0fb21f5c10c81290c9e18ac32c867105163c8209dc7d90fae0864803900b0c9e18fa060c03d09e6134c00882190182401c094864f0522275c787876d267a3f341358fad027a044415784468183196c01e80110c66) (ReplayFast.packedGroup 6 0x8340bc81a905830e5452841a9885605e41718089149615341ca89ef14aa07f420882590c4e188c30e8629236e26dc073889110be218c441888d094e0b040d48a408a9b28443f98a2086e317241b8442b82f2262c2a6842b12e115360bc898b131e1fc4106898082f300844b04089811205e452a454b8ff22d922a3c7090d321c2a29cc14300ca201a10cc313260d012e02588810c920864339866b090e1a4c49e83aa8a3702c422d45178efa0c541bf45098ba61d247ed86bb0d5e1f943e283b70d12213c31545078a564412282c68d0e99140617b920a802f11c400b44ed82860d640c441d382a6074a275c7831f6504ce09990c283bf077c43a40d98ba20362274c65b263100de2e4803689cf1724118433b873e0cea19cc5d30671136632292f6879b0f041e6404b8c92012a097c3bd025d134e0018f90899b0f9437542bf88220afa18ec3e5063908f610a823c875f0ebc73144cb8be22fa2206c5e70819015e8ff805687571994439431b87560c6a253c3e70d9912261d28816879f0e7c80c43cd879e0f321fac7d5221d0b4e2f882d286d70dac2dd85b507ea4a340908b8287eb0dac1fa874908be4b6c95b43f586d616ec1fa848902422e1a244c36b0b762004090927316f90fd62dd85b7170233bc1028801199d0dae2dc836b24f633621b5c5b90b7608145c4421f85ce11b20ecc3fb0d86496206ac38706ed034605d846c804300841fd80ff043a086436182a525c20daa015c2e908d9008607f80210056087c06a80d103b23afa10fcfdf01fe1f54253821f09120fc41fa8429241a167497f86fd05f241443c744c78bca161221dc3e1028d087e25381b700fa0b8c1a081b1043e009c4ca89db13b2273c2dd83e109f210ea10fc21f04323782253c01509130d044ed89d30ff22792242cecf1d790fd60e187d507e911e6056846d84e6039c40e446b873e337a223d2fd0bf910ee21d8f4303a110ee05c80bb13ed10668308790868710047c9879085db0b94213426d8bae40120c3c2e506ed05e63f88a5081131ffc3fc8a92805b17b40c240278bb6022200ac015004e00b41da821f04320e8c1a2874b012b27944f1820d05d900b64f28027074218a400a84150c461e2c0168027076a087c10c834302f2086c4ef8769235602540d2915682f3005420b89cd13920b9c235402d802a10544e8402793ca061c1768015083226cc4f28015082e009c0158419041203f40df841507fe00b40bc820d040a111c23c826d1122261c3fa898084db0c1c3e9885f21c610ea0bcc1bf041200b400a8417004e00ac20c80fd082a008410280d1088e05e44f6896f04da267a223c021005603444f5896b133a09b617380e71ea905e610487d3037e00541ff830702f2217c448898b12ca4444236897a82f3005420a83ff090a438c8888446805b005420b802b0fa610541ff8021005a08644f48a1d141a283c4b483df060e12248888205142605e44cc80d105aa02e40ad826c8913105c50d87f5041a285a242ca3d140a46e4518447994721fd451b447390524362136c851214609b4852446d860e06fc1ef87d304b2438c2ab885f10a222447d2820912b1111e00a8417083228244f589b513d227e44cb8fa510a22174448820912c910ee50087f513f9036628c884a802b083406c801508da29f43f78a84802b005406c820d0faa2a4c54487f5150103661d380d887df2794176c7f113b5036600a83bd085d0056010821d004e087c01583ef07e20bb41e98001002a1a7c3f380d887df10ec4e4820d07de086c10e899513c6276c10485c712c24c84428885d03f626cc2f28ad7088d10ee10e821f07a6082421d446d8ff61fc4546446b84122582223c893139910ee010802700560704068801487eb10641f8920c830f061c103802d004205e416bc5c90679061e106834113c60fd410583410c3a0084314802b05ae25c410389a10bde06140c380d31482172405d8761148a1cbc0ad90ac86c71dbc1b1442b8fe6263a1fac3411462083451287f314650f4629088ba86630cc478a43cb860e3eba1cac2d713c50e3e28b85fc86e314842fe436b804200ac068817f0e710d062e6833d8a26497219dc19d249d0ce63a491ee8647203c41b42ed83821f541fe920c85af1fcc4f242cb870e4602164c387222d0ae63ab92e8855f3b1c956904d20ce043484f42a7817a02ec5cf429780e62d6a011c0230036034a148c05911f20c3a147c7d10b7e22aa145c50d09cd0a2621b854284fb191491a427784fa0c82139c5e515ad090e05c81e10759090612e80c501ea4bca11ac5cd0463143c92e409586b20d548c7408f812a023c017422f8146013c2a5422b87f622a445792330d6e18aa0f4c25d242a0ed414f41e78d3218fa002c05f006600120dac11523ce07420d7c6910f8906a636883408097012c11b41a7809a113a0b7c8ef06fe48fa0b3c7d70b361f542d4875b0eba19442a8406d8cda01b20b2d0e31169058e1e383b90685030e061922082bb057472188011d2505763fa87f91c7d05461cb887e829710541ca8338827b1a443e6413b837e1f4c20988ea826709e413991b0825f0f3c001829e807b0bd401e412987d604a2095c71f023d04a61d1842e82431b04970411f87f61b0c3f140ef87f6462a060c1ed01434be47d2409b8ba6025e36192fe81130ff40f140858bae)) (q (ReplayFast.packedGroup 6 0x1aec35781938efe1dec04a400d801a08743138a7f0c5a293454387d307ea06f4218843508661fcc541819314d217144568851118a23642988a2f04523bcc34f89ff017e12e2298c3f50b8a087429889ff01de047c2e9871f0a8629ca298c3f50b8a08742188433017e436425c8a730d3e3f6a0c9c21d150e18b452687f3150600343138a7f0fa60fd40de843508664b6c2eb86c114e63b2c3f085c1145e1c7c45686a2801b08743138a7f07ea18b45268a870bbe17ac2f389bf14f207e44c187f31506064c534800d08ae297a0c9c7d503861254363850b1fbe175c3608ebf0b6213441da852f0a62014c2af81928c4f087454386270c5b082410e83f5130618b42e38a830b8a49cc534462d843a18b42198435043a2a1c3e983f5037a1ab4456885100e628bc1f081d1015a10ec534932113fe164c43388910c122862356c21d150e17ac31646a391b2150a34dc2e10e0d1a0e1dc88a68cef0c1c1c491da8cdb1b243f4462d83f626fa2a1c3f5086210d40ad85428b7b174433643f5843a0fd4543821d07ea26ac37583f5043a16f436b46278fee29322dec21d07ea2a1c10e83f50b7a2a0c313821d07ea08144d545bd87ea08744d581210c5a16f41fa821d14d21a0c4df8a7313561a6c54381bf086a10cc3e986768d374b8434f845f0e3e10c421a8433118a236425c8543015a054c0134683843a0fd40fa89aa8c5b08741fa89ab040a2934316869b150518b610e83f5263626aa1fac3f50c5a26b43fa89b08c5b0fd435189af0c5a269c2bc856d134a115c4d4462d87ea444434189a287eb0fd431686ad0ff21c5a356c3f50c5a115c10287f9148e15e451f462d87ea29dc2bc856d0c5a298a350c1a5004d188e842911d020e46b21fac6ad07ea188c98d8a948c470fd4356931b040a188a1fac6ad0e420fd43fa8a8a87eb1b3439087230bc61f4c218843508660fd453585b70ff217e49708a4f0d3e07dc25889c10d422312391c7f50e411b3639086cd040a1fe452746cd840a15d43664721840a2a3c4008a568d5b1fc43564717840a1c36524856d148d1c1619b877f1e191bae1028a4c8daf1fdc53f46cd90022922356c2050ffe295a354c5e5220209ca351c21d13561fc44d846a1837e22b234dc21d0d3504f61d3813c8b7b08743508a730b7a29a2350c5b50b6e299234dc7f3150d1a664c687f113211a0e3fc89b08c4f1fcc52646238ff2294a10ec21d041a295c10e820d0992290c3e9821d0c4e28fc311820b03fa25cc4dc84f70bd617141b4c431086a10cc0de80bb06d119fe0fd89c48cdb12544e58529038e07142318175005e112c2a8463f8e0e18e639d842a843b18e4264821d0c4e2964533833d0b9215bc5324639843a17b431c87f3030a0d0453646398bda08740c28a6e843b144c10e85c924b908760fe863f043a26f431c8207134d18e62f581bf0fa610d421985c5115a214421f89fb23aa1fcc53a421d8c7e08742de84350fa610cc33681bf0bd622b4455885f10a219fc10586388cff258c06e85eb1d7a2b5c4cd867d8dce0aca31cc7d30c721fcc4c6466d8c4e264c4dd800d0cd918fe3138a63043a26c4006863e830f100c0c3400d89ee003233bc5eb115919c6227844d00364a1a336c20b12b918fe10589908c4f18fc313823503fa270a32cc5cd0bf918fe31f87f30cb119a690188f08ccb1a7c38046598c4e07f44e24655919212e231fc627041a07f44dc400d886210cc75e85c50019189e11a86268c7310d421986390b8a082c456885123aa10fc4b34639840e082c4ad436986d212ca315c5eb0fd9189e3138639040e082c31587f30fa206fc21a8433132226c42e388ad10a23b0c2648a6e8c7317ac2f4862d88ae29ea315c62b0416083431189730c5a295a1c7c5cb071d18b62df87d1037e10d421985eb115a214476184c9148518ae273820d148d189e1058207041a26344d78a53152a06fc21a84330fa617ac313859310b63af42648a6c8c5312640ba46278b6608c2311c207041a268a308c8190c221ffc40087f91d71184640c86111cba1fd473042978ffa0a5a30ec0731655184e0398b5c8c231fc43fd8e5e8647101c3e9825907b20c8a307c25d05ee387a03ac07521f909d668e87f91a2104ce13a81328c1737b46fa8e9b0e5e3aca262c4c523fd182636280548c07171447b45cf8d861c1a284c3bf241d005600a8508845f0054117408f802a023a0f3c01503cd08ae00a822a8187005406145ad802a3c7a1d5c0150755169600a8f9c8b47005438b418d802a06322c5c01521dd161600a8a3a832700540c944cb802a132a2afc0150cc9153e00a895e81f3005407c4373802a0dca2a6c01523e110ae00a85a487df005436b4395802a3bf20bac01502e90cde00a932e85c3005499342c1802a4cda0ecc015264906a600a858a812b0054315402f802a00ba044c69108a5008606c85a71ea1005604480950042274c0ec80148043025401081a912c1025604a839513a5086e1d283368113022418089d30353082c4f287f913b505e605f8a61087d02260d486e705f205e404482b302f206a417c82c101120b8452a82f713de25c4373821b136e03744b1885f24061e4410389a085c305e41ca421d8b9e0cf210dc21b043a107c17042c1835205e417c82c0835305e41ca81a905fa274a044c089202106a60bc89e307de) (q (ReplayFast.packedGroup 6 0x34e205ac0b5041a16c405ac0b508da359c0328ea908f21b5c5fa83ad10a22174758867f082e0be40fd8c7312c6037437382dd07721cdc218467f9ace2fd41d6885110ba36f4139867e8daf081423c467f83f631ca236c46d041a11b42d8c0b500ca394c758867f1b7a081c5fa81fd18e616c475e885110ba1b9c4b180dd056519fe75881fd18e6224442f9203040e2fd475e85b189923a1a236c0b51d5211e41f6846d0e6e10c475844fb87c20742236c47905fa0fb405a8ea900ca36f40fd8c731d6210c41d38205085e2fd41e080d11d0e1b1425c82a31cd602b427d846c81a313e40684479816a16c475440b588f2083423c80b500ca19fc3f98d028cff39542648e3b03fa313420985eb040e2f1c761885110ba17bc28986e703de14e606e829a816b11e429c867f0dd602d403246cd8d8a211205ac1fd0a860f7428984c90d9a02ec75e885124061fcc42e88b51b7e31d421380e7070a1a8c49581eb09ee01f40bd8e6d03721a4478880b5091d19fe29c8479040e1b5a29cc47900ca14e45e38e550cfe3652347c0ad108919fe2648e3b03fa3b0c7ac8c4c8a73081c23cc5390d1e11e22a1c4070cfd14e63ff847980ca11e429c85430eb2358c1028bf10f22214442e874d05f2105c39b83b903f631bc6a489631d551d662a183ed0e6e1d322a1c759040a150c032876309f613cc17c87f11cda1b9c45d47638a860be420b80650e6e0ee43f88bf71ad202e46a486a28eb30fb42a18737874e3cc230ac7170c2911e639b853908f2150c3a6cea70fde3aaa23cc065074e11e46dc81fb18de1d646b1820517e21d343c8475987da1b1417e8205085e2fc41e08eab0cd30a8c334889088f30e9c03281fb0fe211e43ac8dbf18ea35a414682728eb308145fb447987da1b1417e84b9085e39b46df8c75078213ec23c82a28eaf2b5c146d2f907590a1e143828d07a51cde39b85388e9b214442e88911d551cde0fd820500ca1cdc6dc8e8517e231bc75587399eb23b0a39bc7370fe23a2239bc4f90fe231d45fb8dbf0176039c35147338e6602f405d8b968e67354405c8bdc8a73393c3f88e548803101c2008e20801b003429c4731801a202a0acc00d02b108f6006823c8e4700344034615801a1852390c00d263d1c5e00688128e1b003440446eb8fe61ff475746d78fe62fda366c7f31d1119a6334885e89730bf425c4019870a0062356c7090d1223f21fac3ed07e916fe2df872f06411aa6290807e894f0b9c12c84a68d4747a411246999caa1fbc728468f8fe63aaa33fc4031b7d150e3f885428ccb1b44332465585fa04a2313c2eb180d17e63f887ff1ca916c672985938ff23ac22a1c7fb1d5d12e63628f3c88631fd43f88eac86df307c1738c2a868b176c04b41458d3e05e2032cb59028a2d5c1a08064828b1fcc594820d00cb2d645a987f9165207ec25c8aa506de2d5c5a987f916521fd45aa911116920fc40328ae31de60bf4361811f1612449c81b871f07c210c40ad8b1907822154183829f11323fba032cab7082612e455281bd16a61fe4594836f16ae49cc59f83f10fea2d543e983e5017e10fc428885710ba22147cb8963074e01947988af480cb00341d3806512fe09640748557060a05141a28b09060e2c640c49127108e0b8c404822304f50d161f882290e960a0e34f834504420a0a25ccb530ff20814594436f96a61fc45ac40cd8d8617d43ea81c306de175c7ef84950a1648ac389865116fe03341d5845908a512c634890fc886b1a3438044338a9a1402218c6c3012e4b842e98aa51f4a2d221fac2fd0d550da6328844c82971e0c0a5400d87ea00342dd843508622a3c2f187d30b26216c258854324e629ac21f8a03012e174c2fc83690412189a218c00d0fea150c258927314de10c497f85d30b6110c61fa800d0b7610c4219869f0d8612e22d8c5b10019189e006897d0af626222d8c57b0fea29da2a1c543086a00343fd87f1151d150e21a800d15161fd454a45318d1e1c2a258c435001a12c440087f9151d12c621a800d149e1fd452b44358c4e12c42a18a950fa20fd400685bb037a10d421983a7041226442d88a0b0f2214c442845b187ea00342dd81bd086a10cc0fd8019138a1aa451145438962003431383f5086a10cc3f8932b0b26217c42d83a704121a641d68a0703f600644e18273143d14c62d888ac8963189c88884b110b6164c42a88db0a62150c2ef8a348a8729dc1fa800d0b76150c2bc871f25ca298a2c9c3f5001a16ec0de843508661f4c2f185928963189c88883f5096249cc532843f13f63bcc515843b041225f2258c3f51f4a12c451a82291d96175c537843f0d86282a2d8c5e50cfd12c61fa800d0b7610cc21a85e3037a1f4c45688c51f4a189c888843124e617e42d8865506d212c434f8229041225b232ac5df1451189e31383f5001a16ec0de84350866295c3e985e30fe222b452988510caa1c341fa85d325b603bc521843f13e119561fa800d0b7610cc21a81bd115a214432a83f5001a16ec4658339144e054c7944655948e3e942ef8a268c5b16943e3868d1f8e0252281c3150a05189e00687f913cd177e49e82290e960e94170877f0f9116c600685b114e228ac2b983a50e963c4452d45b1801a15b42bc8a2d14ba0e947cc4531801a29dc2b68a7a8973282c05f843f0caa215a10ecfdb002a) (ReplayFast.packedGroup 6 0x1fd45e54831900235ca408cd11017a36423b8d2791b39127e49e874f0129099e24f82668aab47ec4088d24866b3bbc0e8402b8aaa00ac04d83348aab00ac3b88335023e3bcc79287430abe115c2aa477180560fb417e84b1066a025c08f87711fae20c41e09032906310bc0d68136866b0cd43d3cad50fe22b4a2a0c7190a8118963ec8f3680534c340144335866a18943d345518ba211242a847a782fe00fa19ac3350056115c312803f0aab047c78086450aa91c5e05d84fa8c933a4c75c8ec31801188e6e487f11b8d00fe31187f5007d188e68687fb1a1d15562308692869712bc008433589de0cd433387a70c4a00ac1a586ed1e5e192422b869286970cd433386250366115c98e9297023e155441843358f4e00ac19a83ed036e10bc1e0845708c643b47328098866b1e9c270870b0d86115c157834b10b21c6c329846f0c450bd609783ed066a10ba071c0e301be1c5a130c24d04c1015617a825d07da0152167c00101261a7c16748438e5631aa41bc7d50ba6272a40ec6431f7d1dfe30d92128eef446c8d381072105194e8d7908f020e447a130c7870701097e12f913484330f1c130837f0f0a02520eac0c503aa067e0cf821880ab01543bb829e8c4b1dc431244318ef610c2312c6530d121a34348881d0756189440c88308ca700ac3d3881d0f9a1f3c49a858b0efe3cbc32983aa906304c42bc871a90473f2c151481d874e00aa218c77f0f7e10c240cc1930b4a1f223d3c2fd00550cbe2d5832e886310c43f146b98d721e9a40bcc190fe2305a409cca90fe2329a405cc310fe230ba3e3cc5b0fe231623c7cdb50fe236da3b6cda90fe2369a38dcce90fe2339a327c46324790a76151864f05391c4e3898faa865f14bc38d8cbf012906860c98719197d00ae2fb802b065e228a015c5f7065e00ac0bf861080570cbc01587c7023e1d0c792876c805700ac40580ef0ba60cbc08bc45723ed00ae40586c307f6045c3fc8801101603bc2e9811f0e3e1b0c970832f02ba3004751878f1bfa372427c82c90176215c174802b1c5220f463f8f3b034120461f183e11799202e19787c78bee18423cbcd9b0ff63662197c7710f8e1e5c4054321865e0c82405c7c719b520262fb87a2900f377c3f88ddc8fd311ec23790848f8f1dc493d47b7880a0ba443882728eb31d6471c47b18bee1eae6a1820e8573174c15c47a787e648023cfcb630afe2cea02bc44d0ca2015a3cdc52926611e6689786298efe18a23c7cdfd1d463e94600478b849e0a823c4ce2f17823e946e8477780a247b2375cb4f0dd51dc6457811f0e761db623083aa8ec71fc472547598fe238da24dc5d3093612740d481750aa51bae3758b4c838b071476b466d87f61d1c33643cb870e0f2a1bac375037105b61fc802f018a05b40f146a18336064406286a08b0b161463446cb8d96376c72e872f1c911b2e93a8ddd0e4e3752115c5db0efe08aa0b8c6cb02e11d365b1857b16a104de2cb81368dd72d843978b0c8daf1a7404a46cba3922c0a35cc6cb0d720252364d135050a127c0c946b7880e104496346998a5e15aa152c003054918a629485a50326112497541518a5e1c72065c19d02a1031606280ca8c4f15341d5868d2511183e12e82f70539091629485d1048916c662a87f118a5161639787271879152e2a58b630ff62d922a5c7f10fea2d822a1c54318fe1fec64045438fe21fd463e4541a3320f4a278c4f10ffe152a278cb310fe22cba258c415230511e623c8d030fea33fa23cc0b5023e036417e86c307e23bcc81b83c11c3d11b610280d9816a0d0406c44018abe1c0216ed0d5219e150485442d187f61a1213fc3fb0d86045e307811e81b333f406c80b51d7e0eec1ea85d70d821f84090817f00ca142c0a69251015a4a9c029925b01f617d408b86e70e0212c498e411784fe1fe45fb8c751b7e16ec08b925e84ff2f1c6268d950b76074408bd2f904e503ee24a87130b09036606c820f00ca036408b873301ae03ec3fc8801016a3a245fb8d691d5e13e475e82eb0c06215c06e883d110a232408c807d05ba098c16881a5031a25dc13f84011c421a7c1bb8387045237ca16ec5431b7e0ddc0bc869f045237cc1c390211c41045e07d87f91002036405a8065041e047c38f80ef0ba608e42368e8917ee3abc74c84f901763af477988571be620f416481170b62388207dc0d9041e019405a8e3b01b22f1c27c84791caa1fd472886271a720eb442b88c9110a035c05d85f505ba0b4407d86e704c606940d5818d0c521a7c25b827f09220b8c2788f6d0a22116a314c2291fb6375c722815b0af242a42888e3084ff12d413f84370442016a16ecd39075a21441f287d3037a365416e841104b223dc121855701ba1a7c1148dd7060e4084703462787f61b0c08f88af0d0a1cec72285790756157c71886890b5d036605a80d910021fe4757931b066e3a642bc84591cd9036605a8e550fea394498d83371c8a15e4313402192ea036401092a70c5119fe39d855e8c4f1164718431f91060f5c2018259063e438a065c0cb005d16c606e902088f316ec2db8bdc88631b2435b8094816b02d468042dd8c4e0b7205ac431041a02d43758699016b02d4171843108f217bc28986e707a20a6c03a870888f3019405a8cd305d23282236ce5505d236fa218ccfd0fe2340a16ecd1705d2)))) (q (q (ReplayFast.packedGroup 6 0x484360844b0fc21c7c1448cd50fa616340b28d89059236c20b2d16102ca33122c6cb7112de2e92144c4cd0a5a175c36087e10e3e3afc1da83b7024208445c2851f19ea33f47d285c102b6149c42a88db05124942296c20919aa08240418cec89af082472d80831d1d05ae3f5917681d70c4c0b5852c81d309641ef81e112c2258c352822301d603a430a44cd8412248224cc25907ca07820e2c8b505d9030e2f881c50185112e17d85d70d82147c363863f0fc10ec665a830719890e3620981830ede253477c43659a762f244b481bd04a50ce60c1836510290cb63d09176863f135426b844b093200ba16dc5eb1ff90b6690192bb0396163418f42bf911e49ba11ec23d19690aae6fa82838fee37e210dc6c305fe22dc08f414581061b0c17f8917115e047c39d88ac8107020c0a289170506086c2ca8d2284370aac17d8971074a1d2c114821b0d760efc1e3831105c210ac7a782d885570aac21f885110ba32d466285df21b90aae1018595175d0a0e647828303f2304a141c145122e34243e98319109e46842e280bf2576214442e9001037e0f5c1bb8cc5060e0cb440a84cd02a633f419c8cf483a70c141d883f705061f8a0a2c08303f2106c1018917073e0c345c281451bf2348c61d80bf03a623ba0a2c203073e203c5c281f9083605146b78c211aba3e940e9c85110ba3e5c4b1817b01ba145c0c3c2fb0a2a0b6c373869a828b080c5c281f9127e106c68487d3028a1094479895e828b080c5c281f9182607e468487d3101e0e7c49f841b05f610fc1bb885119ea133442e83051f2e05ec28b91c7049a0b8428a91ea8107328c64782bf0556213c1ed85c5037a0e343e9840305ca096405f8145030e0e94114869f0502094c4438305103e074c04141878e4a213a0a2c2bf05560e34427814504b20f6c2018187071606f43e981f9087e31dc428885d0aae0d447cb472585ca0724201872c828b373c0a287f71c450e366b78df904062ff41c68145828a08a21c6cd6f04062ff41728e2708063ad41c5837685570afc1c68d6f1a56080c5cc87f71ad606f41c383070fa60f5c20181f918420bd46b1821d1aba3e94428920310ba155c45a89630556109a1c6c319057e100c172872512da1f4c0fc820322c20e324b7c1bf12ba2eea1c6c203071925b61018bfc857f213c4b682bf1ade348c1868f82857f342415f87f712de0c344b8c1f918750afe684825905ca100c21f837702f21fdc42883850d3e217415f89630da203744b8830d196925c66fa83f70a2a1a54919496d991e100c172825912d925be0fc8c7692db257c3e98d08909f080c5c2480f873e3f6c4278ff28e5b2ebc392d1a106ed0e360b28bba865b171405f92bb10aa226440f8387060e0cb47e7837686bf0f8484c872b2019096e046802e847b0e34682415587d21f4418381550e4a0ca4396880f06be096c11e496b9fa637e24b4cd3b017e2f22259c4910965208e344854d1045259e344870292cb4be456b48ab84b222aa4acc5c90aa51afe4ac88148b3b1a3435f870a86c747fc14c870a85eb0c1c1b1409784ba105c17e83ed012e1b0c08f859d05ea387a1a3c34710bd258605f8ecd087d165676585950b324b3a0b2c403070e0c1c0b282ec92bf171405f831d06ed25761728387060e0c8a477c5c524bd22068e58471211d0b565a18e7f1aaa0b545f046059aae4c845a243d98fe231821cccc5f0fea318a176c3d908060bb2186c3f70e9608a41cc830d0c0906a61f885d325fe1f9435d86af0e8222040d4489591de1fc444a45f98bf2394a4adce550fea39424acc865129e3be21a3d20312760d1a4a4caa3087e2b8249bcadb087e2a72498cdbd1b5e44446dd491f8da21a52427c6bb0d5e0fba03bc7cd06fe0df434480768f8b213c37285470d760b840c9873b0f8915a62b487c49237246c6a087ff1ae9246e3fc87f11a7d00f642e896301ba43d401e4919957a1fe45584915957a1fd455c491391fe1ffc601491199b620046864831922220c46a049118ff21fd469e48a991521fc43fa8d70921f2b6c3fc8aea921b2c843f88b1e90eb1b9c48646e58dca21d2486c2fb01e23da22d8c5b10ff21ffc64048ff979a1fc45e748f798fe200462a48f5979e200460048f384ae4c4a478c6e71ed123be60187f517fd23b655687f11555188e31187fb0fea372a475cbe50fea2f8246ecd590fea355246ccb9f098e2ab245dc225087e35d245bcf250e8622b628a855f0e0d078621f80bf03c122ae1f386a70fa210fc05f885110ae2ccc2ab888521b50d1e1f492e3044a054c056834720520a8a454cd730ff635d244acc010ff6300a414c1bd10524c8233fc1bd26420f9441445cf8a2a047c457867f0b9d224e20887d3237122062af887490ff4874888924490f72cdc2af43a3817a2da2094c3f10e9608a4779812907460efc30248758d161c22153c2a7155a02fc575443187f610c2301c2eb0c0521ce0e090e88a0f1f5c283427f9de609fa23cc02b08f1140e3be850284fb1ef413e42cf81fe0b3a14dc5ef0535090e1f282428ea71d043a984ca8ec7100c2038afc83b30fdc0ec87e48c4f1d8c72641a18f060682265c55f0995015e49e80570c4d21c66cd886f8fe23672422c845179d219e1838f648eab0fdc3aa87e2909f148c03f484b87ee07643f1447387ca06f41838472908b) (ReplayFast.packedGroup 6 0x179410288cb0bbe23ac1cc87f505aa25945a143998bca2d1c3ab8d58848b082401583a1040a49cc12283478bca225445487570a950c3e18787fb0fe23a8a187cea50fea3a82185c4950a1617c409f84610582053210dc1e1010a086a12dc42d0129086e10d820906150246048825a86170c2c63185df07b10c2e01583a1040a091659b8245127a142c22b86e3003a3dfc22984610582135210dc39924e6150a0f0c17703c2036410d83470616080c18783f70e963bcc3f1869f075e1fe46b443af82f21fe45fb430b8616078410d83470ff23a221a3c5f905730e943a588cb1e2239142bc8e308437078410d88010ff23aba10dc95b03c317dc0f085df0f45078618581770bee0d1c15c815d075e18443fc88f503c2086c23c41e187b60fdc20785e5080220c412c82e5087e0784428869f0a2a21743aa87e303de1d0c06e84ca857317dc08b82b90c210ebe0ae83af0406100641884c7112d0ebe1018478868f02141a388010ff231fa1a3c08518a21fd462a430f8ffe164a185c5331011091e6b9857b1ac100be051802e82ef05dc123830b1aee0c3c6be856d1af644446c187f11b090c3e1238177061635dc6c287f11b0644446bd857908ae35e2185c1770999091e0bb86cf1b0105de2da83a5010a0c2c1f5817704123bcc1fa82fd0caa00ac23c8205077e0f041ff92b105620ebc95087f1186236345d4881503060d1a0bbc1770fb610043c78059861e091c02c440182ee10043f88d1c880305dc3f88177091208243ed8afd0f22216c4a285790eda4b94200871f098236b2200c3e90b724b9434885190e3e1d3c39f87df0d3e1002244c20505231fc45d4427181ba247a0bbc3eb0daa1bf46da817704e20c3c3a8848925020ac422b800307923a5c14846fd8a6a15e495084570ed91b8e28583a5127a21ec96046d58f2a1d2c88885df25ca1b5449885731b411b562b685791b45103657d911115e50c2e18587ff10dd0c2e20688cb061510362da830b074a1d2c788840d1b2615e46c7451f8a3e2bb2185c30b1b3516d631188cb0b6a36cc2b685791b76115c6d245b58af61fd46db45958b6a16546cc45b590021fd46ce43af8b7616d45d1430d861621c20b9cef3061902160fc8173075e02140fd8d768d9f1fd46c2408583f6367436780850fe23bcc6cd40858d9e0e946ce8aed010a3644688881103ea2e843f8843f1b36215c3a582291196232434f8d931e2205846c7408583f61b540428d9c8dab14cc3cb46cf9b3a1fd46cc4085810a1fc46cd417383f205cc36783af005607ec4038dd70c4e0b44369c56d1ba91b3e0b983af0d9e07ec58046cf82e60ebc0fa81fb1a3e2eac173838d0d3e189c4038fdb1baa1b3c2b68dd68d9f15e422b8dd08d3702ec05c8d208c4f377c3fa8dda8a6332ec3f88cb889eb1464298417383f20ebc0b981fb112e17dc27a802b0c223e5456044f58d3617dc308883107ee3afc46582e7071a057434f84f90fc648cc3aa92650e86157c06e91f70a221a520b9c1fb075e05cc66d41d38cea1e4a0b9c3af0d361f4c20881731de620220b9c3a5037a05cc56d84f107ca0964299874b119608a45928f11164e1a7c05f8b2309ea10e425a88c5119a155c44481d282e705cc06c8627119608a434f856d0c2a34da313ceef123609641d680b905ce215c442827b04420c3c2b6862682e70e940b48197127a177c2308eef12362cdc04a8259075a02e4173855f10ae0e34442869f04f6229c11083c102c605cc2a7469b83f61a6a352c56d0aea2faa34dc69b03ea211234dc3a503ea2a7447f874b010a232c1148f1117862f147798bc124aa2f445c780d7171a10e405e90c10dfa433a337c56d0ae638ba31fc6a707191856173838c8b2b1fe46e445078dc61254283855f058211247bb458d8aea15ec5f343af83f20eba296c7f9100237f21d7c3af0897108c3fc8910875f0ebc93d84791de60b443fc856d1be10ebe1d7844b0a3f1fe457e444b875e49ec22584d78ff22c42225c1f5231a108c04282290d3e1fe44878179168d0ebe93d83af089613363fc8d8488971d2c1d28f11119610363fc8da90af236da1d7d27b075e1fe465d43af874a07d43a587f911960ebc5f78f110af22f621d7c2290d3e232c3fc874b074a0ba41c68d611e2215e46a6438d84b2090a1b2cc031aea0eb45b2430b8ff21ffc6e543058efa3f1a158c3a50ea2122496f87c90f9e0c44344879281d317ac3e9840f04b20f7c21f885110ba251c2ab8f9712c60c14185830902f60dfc3b287ed0daa1b4c15880e885bf1364929864b0e0508ce119903f0e050a26180828884ef0f8c3e8893b04ed0b2e1cf81b8851703741d7428999aa061e041927c82df38cc73987f31ce105960b287e911010596234847508ee421a0a2c64b05be1b3a078c16f06f5032633780948107020c36180c9041233540a28cec819303242eb828a8107020c1fb8ebf0a59031e07881868107323c26681650106022636085d70fc21cec96d86c70a3e3f7c928855f018e02243804083841237640418de482cb07e42668165002a1d947ed869f25b6135c34283b9076a203c10e8203041245841448c4f1c7a393c70483070596365c17d91a1071a1b4476942cb860e104c3e983df04b2224c206836510be0ac443c42898412020c62e8e85059638620b2c1f9099a0824684852d0bae)) (q (ReplayFast.packedGroup 6 0x2d348f08b1c81d3022420a839b09620bf407484d516a11e4e1f8809b0ba63f8c3c9479781122bf43fa8af88f27022420784990ea61f4c3fa8ae7163a09641ef85ce8ea72d8c0408b208933022420a839b096203a41718b47155a126457540e9837e02243fa8b43130a2aa40748ae68e67022495786a50bee048493986c104da228c48c8fdb0e8e1cec17984d10d6215b47d280d910a221740f780dd0abe32ba358c08925b113460448b270ff22d4224ac08916421fe4589414d8ba20e9c24a850b082a0fd4316814d09a202b47bf92a7089213ec428885d03da05ec28b855f0e0219ac01092908c5b1ac41b98f0d0c591a9604487a6857f09cc073840f057d19568f484fa8bf3096441445cf837e1a92295c56d25a2131c5ca421f8e66087c5cb452387c2051c14683399f4a353a17fc3ed05fa40da15cc30708160ce20f9c089125107161eb81f2822f32ec3fa8cb6818f2e2c3fa8b86818732a43fa8ca4818334bc3f88d308113082429585f70112184406087f910023abc06180c10ff2022429588011d5e17dc308815d040630040e2811703f2174c63f80ef080a20c421f885110ba031c0f741c58bca173a08bc0c110021fe4044852b1d5e3a8c2bc84571ced030604485f70c2214ac4ad80c10187175c3ea8fdf092a118c06140c18a5602244ad80c108ae15fc8f240c18a5602244ad85f70c22397c10181f918a203042e980ef2412214442e8963018f037429485d30a2a115c3a9892f0fc10306044852b022e256a044c089038a03043fc852b1a050306044852b01820bfc15c821d0bbe375406385791ba10ae615c8dd6818302240e280c088a734dc2bc8d32818f0bec29186910f89030604482ff040614ac72a8875178e203c20d81f9073e39146268413018205ec06342ff8a5617e404481c590ea0f3c19d819d0f061a4414284528113022417f8808811302243fc852b029632ec04487f9195202243fc8c9501121fe43c9846b0406202410e8ccb1716071467d408990120bfc40480890f26202410e852b02961e5c6ea85790ca91e5e64c8c87199e1e4c23588090406087435b8cbd04b2336c6688b7d0fa611ca3c9c52b0f261fe468147938a56334a3becfa509f6356c05f8e7a838b0e1c0e28fa48eeb0edc936477198821fd461e4767982a1fd460c475b8fa2438a295c2090a55169e5ba87f116e5167e5c487f11715154e5df87f1177914ae2a9844b0eb620242e98fdb0e921aec00a86af0b3e3c4433a852b0129167e3ad88090ba64b6c7ed87490d761a1400a83bb0d5e24bc2cf85a70b451d6e2a987598ff21d5e2b68cfa8eab15cc2b68e688aa7154c3a8ccdb0fea335a2a9c8090e9a174c2ac8749101e00543a88f110cea1e4c295c52b0366154a3a8c55925891d3e72687f51c911d362b68cd0838b480c0e242538fa6094a3a1c73f1cc2366c4498e0c8e7f1f443f88d9d2372383a398c7f718f91ade35b8d9d0812383a2e7c1f918fd0bfe17f85ce8a0f142c283431f8ba20c7a162c41b058913d693b8770850f1af427a400380060a1a179c40505e51cb61f88f3080b3156402c42db8bca0b6a2a2c1771afd052e18c814a872b013424091f90a8a01bc1ca8651220a1142392c3fb206508661e0821886470b941914445888a3ca427d8153015a1c9441a864b0acd1c9641a8f510a561d6a099c133001d04ee12c813a8183179406046fd81ba1b448a340e181c2039439840278366009a371c7d316611b5623083368d9f32bc06c42f38826103c6ce418f8a160bca075c18f01d51a961838775102905660ac88c28cab374422b8dd6818f145c063463fa1520cac86a45b5a4d220b22b3cdcd2485126e294849b106d125e2e881c30be6065c95987990fb2125c2b3459395d613e46ac458d9a8a02122bdc2a7168d152e6c591111b0d14ce5de9111176d13562b88b62899b0f3434e42299dee083a094c2290e961f3c37d8128851b0a3454b41d98bb64b8435781d8899735842b68d68898334dc2b68d3889130e8479844539e0a4b3a200c6a50b1a2fca065c78301950e8e1d18b6d18390fde67d857b1a190f662b6857519ed0e4640a8c0c871b252459e436f926e2c921adc7f515a90d1e5ba8abd2642309a16ac767199509163ac87ff0ff239e210dc9130ff223fa0f0cc470fe231120a5c1e1043601640f08177010a052c102820924e6232c03292b1048a2b5c42f920305aa0eb46ad8d690af21fd46a38d650e964b9216acb97098e2f72122cc1f16de0dbc63a838d0fea1a7c1148c708437082423c414b841202d202cc1e1043608240428177048a00ac16a8205068e01640a5835b15d21fc4575435b8056179456b885f24060d6c3f88d5f0af2115c6a5435b854e22ec46c414b848a0b54015834709420e8402c80d7081e17940df8259098e23b405f843f07ca214442e81ed02f6052c48683d90fa6155c1a8c35106b60e4485c43d996a2115c2bc8b3a85ab00ac12288cb0bbe0b543fa8c910bbe131c1d7c45716690b560158247098e1d32122c209048a0b542a1820500b20ebc3f88c6b08ae15e462c43af96ea320455e8c2705ce18fa16ac8cb0bbe0b543fa8c690af2115c62b42d58bbe232c63f857b18d90916104802a8437086c2f281e102ee0214104802b048a0b54102921d07321fc45a28be315ae4be4302439987322f9216ac2090056) (q (ReplayFast.packedGroup 6 0x7d462840c383ea23da060c5f5031e03ea05bc01f004220c405b80b904b20b9c1ef85bb2642215c442827b0442214442e8273119220f4121869f037a0224060815d01ae13e432a811901ba01f406187d30fea1fe48208c512042382a061c5bb0bee184447b90210186053472f8e29080603520a6c8011c1e19dc3a740c38bea1f542e992330fc20ed41dc83bb25e64a140c681a500b610dc2598b7e818302dc0de883104b20f7c2fb8611011203043e987f50ff241046288e0b031e4082060c5f70c223afc1dd85d704da02240c780fb0bea23da05bc8450ff223d2052c44b0ea1009e17e82ff07821c92010c0a5004e44440108c9f0af215b464d84571941029601080c280530b9c12c80b9217e3c1c18e4021804e0fc4010801f063200a417e809b068a1c941e0842f011211e401583a703f6029405b843b080102de428885d04e63192052c56d1cfe1fd47414029840a0084014887f003e07ec05280b707462d9c27d8851180a0f840de82591832302c3e99040816f029401480272222008400f808904e6217c90180c1087602da060c0c1098e2dda060c1bf07322e4c4498bb8816f0eb419c40a58052009c0fd80212222007c23580a5181e15b460840a590fe029496884f90a56087a052c27310be480c291877c80530814010801f03f61d9c139802910be0b9c90180c70876322a014c029018d02865cd87f5173d00a6139885f240602242dd80d109f60e643fa85b4804f204c0fd8021003e081440b827310be480c01387f1171210ec678402784e6217c901921d0b3e1c5c6794021840a07ec0139273003e022401080b508f200a440580a10bca02943f884131a360eb4428885d128e3e5c4b1817b01ba32bc22b85f10da21db43f685790eca4acc3c740a58bca11ac68e8d8d075a102c428885d03da07bc0bd80dd08ae17c4657876d0dbe15e43c78629256500a6235801f0052169c2a981bf081e09cc183885f014a1fc44498b9c814b300c3ad8b9e805311ac00f81bd0b760f8401480a50fa61fc405b885110ba09cc0f08179184902de9908fa51abd02961f085bb037a02dc428885d04e6309c0f08c8104b2029205bd3211f4a3582014c3e10b7611ac00f80290fa61fc420880b703c2309418385f8816f14a42e885bb003e0224139885f24063ca40a991ef0aa21cf42af830a80530f842dd81bd08d602240148c27068e0784640825910a202963e89040805317441f085bb003e0224139885f240624ec27d8f2906ca02b40a991ef0e3e07ca010d27300520084050c291174d00869398029014200842b6878e8143009c93984b90ae61db2010c5bb24e600a440585e1004e0e9c00f808900421fc42098d1b075a214442e8815029a362a010c0891a3a0eb4428885d102a15cc6c6876d0c5a0082014c02724e6007c01480a10b4e2a5c42f8573014a12e45eb87f117b1029649d81bf24e602943f88b9d17ae0b9c15f8893027a1a4428c86d10aa60dcc38040a598062e7c5f78bd90b7e0b9c15f86910a321992050d273243602942ac80b70fe24a641468a970142357a05bc0b7051a15b463640b78ada3582014d2730b3e009c939801f0b7600a4052c3ed05fa0bfc25c86c507820a8c05684fb10a2217413985730f8d00a61f09273003e022401487d30fe2104405b8c25152e21944a780a501823be42e7876f01d30ad415c40a5a4e6029461240b7851a185434f80210ae63162014c3e10b7606f4939801f011200a46138d75152e103c42f8861240624ec44e84fb1e5202b405b80af01d234c40c1815503e7163c3ef40e9984e02962dd80270bc202240a64029851a185434f80210ae6316a013d273003e2254311802703f6150a013c5bb011209cc42f920326423e94454830f08f216ec18c827310be480c22285730051007e00f81f5004e1a9400f81fb075e02242fb88a30d6206f41f080a509a23e9442880e90fa615b406c847908d6243c24a817984b24102074c6a5003e009c0fd86b1075e02242fb88a3168e2cc43b180e901b211e4235890f248e035424a40e9871a029635883e1037a02242fb88a305a23f6c407890f0d3e125412c80a50fa61fe4820885106dd02965a381791661009e35280890bee04849398ebf0d8209b40bf86b111460ebc1ea8fdb0e3e243c268856d04b20364013846b0929009e7d28851037a0b243719040803f1a943ea8319011217dc39980e9114607cc0e0833726360ff49708eeb0c42185c30f868909a211cc210856d01b21c14013801f014a0c5a239c39f081b0fbc3e641f381d207ca1d7c0890a3d0e362b684d081d3081435280e9222202241c68ab50af20ebc559438d81d2022435287db071a10342bc8aef075f15b422b8064871b022439980e90d4a444421187db081e0ebc032847908d611cc1c68aa30af2115c54f438d8fa6103c0df83e1071a3e942bc88510932410412c845715b9126622b8b14871b2c5c5708867071911ce04480d70f2a2d1c5568b51100a2bac2bd8b210af2254c12c8b3b120a11cc34886871e2d0ebe35280e9011244442b68acc81d3081404486a50e661e5c26a80e900ca0ebc0448aa10d4a1ccc3cb84d501d211e403281bf07e2174c97f869f09321d4c3e987f515522c742da8ae707c213ec12c903a8ea7115c3cf40e9840a03a226ac089122903a61f880890f2603a43a987f51552) (ReplayFast.packedGroup 6 0x35629686268143349c3fc8d1e80cb009c4044059804e02242fb84f11146016446584d10bbe053202cc027002a022426b8b00807f02244298027807e01941d08129004e019400a8059010a1d9a032c065007e07ec0138015222230dc2b68c390af2115c61a4065804e00540fd8770804f00fc01383a1025200fc01388cb00b20f640a54027807e0284013820500ca005401f83f101421cdc0bb9273190a09cc42f9203098e0eb45d640a1802a045a032c03f002a022458887f5161a009c1028015007e0fc40448b110fea2c3439b817715b209641d384130fa649cc58281bf1536035c1f280bf087e214442e85571f2e0284032846b06a22bfa050c089002a00fc58887f5161a44442b68b0680b30fac244403f81420fac00a83a11e62016401f82b1029615b409840a1802a14c204bc5051031007e8f18d34802b007c05080970112005498d80d10daa03643ac8cd10af23332068c459066d00560688089002a025c2fb80e10ff21d5c06a40e1802a022404b80e10e9a0362070c0890f6103563d580d881a3022400a801f0142025c2fb80c79fb61d2434283b9041e08b475d877281870e7c1f787788143029404bc015003e025c1f88737040a031c05080c3002a007c1f88737012e49cc06388dd05f20b3c373872d03f60e6c0de83e10876214440f885d01a234b46118d73060e102c3e989630766037412b914681a31f543fa85750afe091c6b48d4d0ba62ce40d440c781860054373801f040a0fc439681fb07361cdc17c83df018e0dac3b383ad10a2217406887d30fea104c4b18cc701ba0c1c8a382571051034693183f70a2206a2061c089002a007c1f8873715a202241ad401f901200fc00a841701121cdc1d383b7003e02d410886e721ea0a4a015c6e701ba451a014c0ad0c1100062e882d30dce3b9c28587090d3e1af400085ad0db10086373860c803f005417c803f0dce15cc78d871a802b0224010801508f2007c2ca830d05a200a43fc856d1b6d00a62b68d92803f022400a8479003e00a43fc80c30d8603bc0bf92e10b66174c5c582e90ada3a0c27c843b01760344901865518da22d406e80b720423872014c089002a11e401580210186047c36180ef0ba62b04457873b0ada15cc717855f0d2216ba00ac029002a1fe465440b7870e071200ac02100520c3405b8089002a4c6c19b8d930af2363c22e814c802b007c010802904ea2e8418680b7011203846c880d509f216ec99088571192214442e80b90fb602247ed85d30d0a0874407854b002a1a7c35d86af0776036425b8815092230a42fa85a281c30084014830d016e022496d80d59b2615b42bc80d908ae363a014c0b70052008406a891b2636007c07087f907ae07d461387b7070a1c1426540e18042035448d8029016e4c6c19b8d37098215e422e8d3281ab096400f82e7005202dc06a87f90186048422f92e1066e1d1c34f86af0d1203840fa83372636318c63680bd1f36221c458816108b2316a070c3df098e1edc1c384731c35035600f8029016e008406a931b02424b8419b86af0d1203840fa8c4b0af2116462440e188be1d1c0df8273098e217c721889308e6380a06ac0290042007c06a87f101c2390426380fa81c300a401080e101f707d42d840e18052176406a84110fa6096400f82e707be02dc0108089037e09cc07382bf10be218c36888830e862234285839f057a08ec7bd869f06e60a044bc8381015a0ed48a640d5803e00a40e4802101aa390c263921e81ab00847308029039202dc90f85b904b2007c1738021011206fc1798273057e217c368873f04ee11ac34f80d90ae61644122402980521fe405b8021003e022406a891b171e038469a8abf0b76178c27c843b10a2251c05d83e1037a10443e980d10caa306c06e90211a52410415b87ed1df21d9406c801508ae114a070c02100521fe406a8b8f123602dc00f80890d821f9c13692db077634dc7d2885110ba09cc0608c1a81ab00a420887f90fe21f4c05b8021003e0224173825901aa086c0708bc309f216dc05e80fb178a15e45e0856d02ab115c06c414d8ada036207dc3df1fb6203c299869f0915038601080d5043600a43fc80890d821f9c13683bb01c203045b540e18112214a06ac259003e0b9c1ef802908221fe43e980b7004202242fb85bb264202e430a882910a2215c34f8217060e0c2442e888b107a2214139827b044603544048fdb041e03ec7018e0509f215e432a80e1023103ee20e839f032a0396145902081ab008404480c30fce09b41dd8c0d0183175c0604029803e008427a8089018600a46a08b9f07ae100c2dd80d51ab2164c21d80bb01a219549018c2701ba22d42139021070e34c206ac0211a8202dc044826d25b61c7c6b082c90ada34c423580d880532e2c04480d501ae030c3ed801f004213d405b87950b764c8430a92030d3e22d47ed80e508060bb41c283030051039605c825907be16ec9908857110a09ec111883d1c86201472684f912aa195408c882b01ca15e404340d5803e02dc01084f501860354136873b0d8e4b6c04480fb031e157c7b940fb98da15b40c7855f0d9d0356136873b1d7e0ee436392db0d8209cc15f885f0da2480c35a83ad012a2fbc34485790e0214645ec40c38042202205bc0210b2a008441885f70c22007c05b812102ba131c06187f50ff2))))) (q (q (q (ReplayFast.packedGroup 6 0x54041445d802a182a22cc0152341114e00a9160889700548734445802a21aa21fc015117110de00a85368867005458d4421802a2bda20fc0151a31103e00a8c2c880300546e143fd802a13fa1fcc0151d190fde00a8bfa87d7005459543e5802a3a2a1f1c01516810f7600a880287b300542c043d3802a160a1ddc0150b0d0ebe00a8588875b00546c443a3802a38621d0c0151c210e6600a8e08871b00547114389802a389a1c3c01516950dce00a8e7c86d700546334365802a391a1adc0151b610d4600a8e9a868f005474e4345802a3a7a19cc0151c9d0cbe00a8eaa864300546214317802a30ea187c015189d0c3600a8c768617005472c4309802a38f217ac0151c650bce00a8e5685df005469142ed802a3792172c01516150b4e00a8dd885a300546fa42cf802a37da162c0151bf10afe00a8ae4857b00546b642b9802a308215bc0151aa50ad600a8d3a856300546ae42ab802a35aa152c01519690a8e00a8ca2853b00546474297802a2e62149c01517910a4600a8bfc851b00545ea428b802a2f7a141c015175d0a0600a8aa684ff005467a427b802a2e1213bc01519d909d600a8b5c84e700546d54261802a2e92125c0151b2d091e00a8dc0848b005463d4243802a3a3a120c0151d6d08b600a8eb4845700546e24229802a35ba111c0151cdd087e3ae81508237028c08d900884371f5c3ec8094843347747614217842e2ddc05e8b80842f02e405d8c8a80b30fbc02c41f3876a4a0a0f1c42b0dad076600a8eb717fa389c6fc83cb1d3d075e00a8eb51c4e0e246fc40e98ede103c2e780e90d7d061e0bb80150416061a0eac25912bd070630f839f08e61e0412686670589068600a80830c2106460c882070f45053600a814c8337005449c4171802a05c43f9896a8323036c23686d502d905be0b78c370e4e30fa0b7c729108505b6103818c82970054485412fa0f6469c08790be81f70424886407180e2005412540e1802a304a067c015047a3352062c01519c502a63bb810b0226418a038c01516562b941728af680070814001406580ca33e43948cb280cb1c9c3958cb8804f00546828d090ed23312001c0db08da03ec1fc81c10296000c013858b05ee140409781db0ac5009e001825d040e036c23680fb07f2118c03282f700e202a40d28191018a009c307829d03c61a7c2cb85b3002a088417b825d0dce11841d591a111fa0efc38e871f019e00546838cb507620f7419040cf802a376472c8e0907c60c1c19040a981b611b4231813702d901c61fc839f033a075420d82610a2e10ca032c0db08da118c00185db02d9000e0a581f501f60fe406d846d038200748ca80650f0610842c58003033601c491e82a50a81000e00a80db08da03ec0328783040e052c11581c107f207d48ca84210342468434680cf0b161c6400e80e108ae113c03580030372075c054856309c64c547f840a9802a05ba001c68d0f7e4094001865680cb052c0fa919501b611b407d83f90382193c23180a900ca06740d681a50842078c2cd83d30e2a1f22032c5f107f2070409b856b03c616a4297846b00c9052e103814b0f4505c600a8e24818f005459580c716b9053663c8c7a829707d406d846d01f6176c350822b0cda052c0a6846302db090427e816c829b176c336822b07f210842f88461065e15aa0a5c39f067601ec33c84fd03aa0864979816c829320bc04a40fb840e03ea08bc58518f903ee775861081c3115c0b840db840a01ce00a80e1040e01cc00a80db040e052a06dc0db01c2081c0a440db81c2036c10387db0299036e00a80db01c2081c07d814881b70054070820702420c6406d811681c3081c07041a983521fbc3fb8cd88353343c3fe8cda81c300540ec8b0b01c206a46e782051bb237e43f98df71dd607d46918c3b234222cc17741a9802a06a41028fa081c300540ec8df501c2005414141d9840a07643ed87a283df1f6c30841d983b2078600a8d0683b3005404481d903ea304c00a8cc5002a468417a41d9831a06a622f92e1066e1d1c357868908e5063e00a8e5a831b02240bfc1770fee05e600a8d0482ef005466a4161802a2d7a0aec7f30ffa37f20a6cef70291052e0638b2a8293005430941318242228a094c0150555048600a8072822f232c5a540fb852e005430e40e1840a376206dc0db002a01cc2b88b5a81b700542b88df481ab1fcc3fe8ea2810f119c04340d1802a031e3f98b5e814b005466240a1802a1cd2044c0151a11021600a8ace80cb05249554059832a43ea01fcc831561009e1fc80c52415005604480590ff2019400a803f0e960e9478880270bbe0364465875480b300fc03280150e96232c0138089074a177c788866f01b100fe01380a4802b00fc0fa805901f61fe400a802701aa019401f808504fe028420f80890bee03840688deb09f2180c06e80db01b215b40638df081f7005401f808500ca009c06a808903ea17dc6a180c70da60362068c0150b1a00fe01f8027002a31043fc8c32807f079401380890bee0194068822900ca0344465803f03b203ec3fc88011d4615e422c8e7681f7019401f80d111960764013874f0af211648f240d180ca009c00a80d5007e4c6c07d87f91be215e40688de281f7019401f8015004e035498d8dd50af203446e840a1804e005405040e1804e00545d587f91769) (ReplayFast.packedGroup 6 0xa940bc808901d20bfc00c8739016a0f0c1e280b104ed000e0b880ff0242000c13d401987da0bf4258802703f607241048085000204840c3801905a20c5c39b82ff02ce15120c3c1c903f60fb417e84b104120004042802706a20dac39b82ff06b6059e1e081670cd100661f682fd0962009c1f481fb1f4a03540ad872f10a2215434f885d113200641d387371e5e08841998307064222441d640199f4a214442e838d061a0c1c448909b0032091a0b3c3ed05fa12c401381fb0d3e1b140b38171841202120b3c12102ce03541b5873906e5059e18b873905d905863e68fc3104502de04280270fb6048414881fb031e05c40ec8343045202dc11c822a816f0a44042818f068608a417480b7116a480c112879d02c105763ca8001004e1f6c0fd8610800300040408290800300040408244800300041c480818fde009a000c44b08a61e540428121004e1f6c3f783230c22075c04083070e520cbc0ae81530e5219dc1a283e90fa202143ca81210002015412180bb1d8622ac599885110aa08a434f904111320fb417e8257030d015629485bd02ce37ba000c529045604c43738001010a090c05d8b330d3e1a9c11480550975061e14f822125dd05761f0833082770e9459b40d59f4a48442df40c787720edc20b85eb082621744a381ed12c605ec06e837f1dfe451a05ec0bd018e117406a872f02da2ffc7d2885110ba04ec6e388911d7104ee2898fa510a221743738eb912c6037414d40d5817a1b2c06a8ea0818f37ec05e815d0d9502f6106845c814308ac3f7824680bb186c29786930326017204dc19d0f0a0c54959821e804f07840c380ff0142048401383fb0d86000c05e82fd01364b9c39283c1085e1c7c1c2827b054a0ec484d827e817b061c07f81e1014204840138003022e02f417180c704ba1c9208bc11705a60f6c141411787ae0f8414940bd830e0784050812101fe009c0018459054a029413b827b02ee07140a34027822e0484152829d076209dc1ef80bd0502081401381fb0e5a0224070813b0545009e13d83f1014a0ec41528385074e05e40fd835f01c209fc0a3840b0ba6214497f87e510ba226c04480270d761d041b0889112c6157c11d8f750545045e09082e3054a0a741d880a504ee0f7c05e82810262096420483f503924b8408b869f037e094c04443f5853a096413b83df014a07ec13d840901c23d840a34275840a0642050c1e1030e03fc9398191030e0784050927315bd028693980ff0242064413a80a104da1c7c13d82a504fe0b2405240a1a4e6048422c80ff25b601c41d480a10f1a03340a591ab1a8a0c0a13ad27302ed02fe07f80be830f0fac0c3827487d7020c042414b829605da05fc1cf017e0ada094c12905a50b660de83d701720b621f1c7ef04510e1e038820e868f0644107406580ca0d1c685437797fe1cac5f643758b9a020a1a3c7db00ca33dc3978cb686730b3c191c2c50fde0b42145c07101b10a0607f819104d605dc13d82eb06ee101c044426b84d6048407f81911a2a1162135c4a104d603fc090819101ae02f4222830305463c1c14082d308060a2a140c1770546096422280bd094209ac07f80d706063c1c201828085170a9412c81770503257c13d40bf85160f8c05f8280851702f405c828a819f09ac067857a861f198c70943099c821fbc721401f839e007c05c8bc285cb1fcc55642bf8fe62f62130c5c913950906120824b0822063a120c407080608aa10ec6890d1a086a0e7c0bb017a05ba0cdc2e70539065e3e987d1048106362a282611f4a0d6a038c1fd00e104ae09585c106e501c60fd8071031905861488ebd048504ae1ed8ebd039e0bb40ad8372818f111404240c1819a030204bd00906e901c66a1846b03fa031c09081f5061e065c23081f91a8607ec2f981c30256087424b92b30ef6141404b83ab0c4a01c42aa85b307ee05840cd82b482c3048499088572406221445a816104960c24253830a82c310fc0b884268257350c0fe81fb018e07e40908459064503461b283450fe60d1a063c0c71a8611aa063c1fd03f207ec1f58433018e0e1c10e80d0818f350c0fc81fd03ea0a040de842102c207ec1f580c70bbe0b944ae82c902560afa063c1fd03f207ec06340d181a209d2187c30f032e07f42f992b3074a0e7c1c281f91a8607ec191c1f5010a05dc052827b054a09fc2228fa5038b48140e2430f9a860e941cf81fb03fa07d41c28177054609ec1d88089037a0c8c14e84310f450b563f981d8823f1b0c457811f0e760eac2af896685971dac16a4297a37a471425590cc847f083c04185dc83ef47fc3c541b5853a324c642926b192105be0b78b9d06820a5a0b7c16f171e1fcc5cf416f841a0a5a098c2f90545045e13d81f701c103de3dd83ae81e705bc08b40cf854e02e45f2407387ea203c185818f01d60fac275833900e60a4c1f485c7019e04c420e819512ee4084079854f01ee05d4165844500fa011c0da80bb047e0c22098c29307d20c3c4b1885f2406051c112879d0611033e06e9021061e039c125825d08360bdc5fc4015819e04c400a40cf87d6048406744798c8e1934385445f8b161a642a6443789de1c22188c311074a2e421fbc3f705261fcc14841878412061a065c0cb08d50d2e3dd8436847b09e41a54015802a08f21d8c01507610a2600a82888107)) (q (ReplayFast.packedGroup 6 0x9d20f7c1ef0ebd0c5e2868084862b13848b943018a4200ea17ec30105fa0c3e106808485fb0834098c1fb05fa0a7418780e10262039c10283151f1209ea18ac85d12c60222187c27724e6078213bc1fb040a09dc17e820d026209ec14e80e1011217147ac932084ef083413b42ff8f9e1f34064870885f70dac17d820d18950bee17d8c6b004a0bfc63442fb8fb60bec63642ff8fee31b217dc7f318d50be61f483e702dd0bd62f7808481931c4406442ed85d632448ea82cd9a1a1fcc68542c1848a474a0adc15b04ce0b4215fc4670d010a9e23383fc853f119c1ec429388ce0eea148c46724fd0a3623384408507119c21e427f88ce43aa13ac467075d09ce23386868117119c045403d88e200f2135c46f007909a627b803c84cf15f401e426588ee00f212ec5770079096e2b7803c84b311ec01e420188ea00f20e0c6170381030610080c0819f0a9c06740298cbe00a20fbd0b703ed03de23d80f684a7019c187419181fe0642128d2bd0d6d080e1018274849f49ac0f7424d849a1fdc3fe8e94849b3a4c3f98e90830f45040c390a8848b11a401e423b88c61ba413380fc81f71dec34c40a981521ddc07d907a8377042c82e412f825e06ec8294237a0da044482741db83b6035a111c2af20ae088c07f803d06c642140b28075040e01642be853d0a7616d48369093034a1ef407440cf819e3562111c0ff04ea02fa110d06b20da042c82d421f992a1fdc648421b99160bac667421999a22df40ad8cac84030804041416582ca123c01e41f3895a344a0f7c0830161006600c840083b31b9c1e841d78d7a0b0410d910a838b07145b28b610fee2cba0e2c1c516c61fcc59641c58fde1ff459841bb82260434865416183de009a062c297219212a486540b182420212050c439007b03140588e390162031417a82d7018a02c417a803d03fa312201ec0c5007a09a405880c506820bd201ec0c5016200f471880a1004a38da050c0a10162031419e82f48143071405080b1018a0bd40eb8b230b32172c2fd8e2d0e723b0c6c7885110ba258c06e86e70c0d00f606280b103ae2c8c01e885f1122258c6c780dd0162031433e82f4807b03140588e2f03b200f40e280a103ae2c8c2e082f524064c846998161038a02c406292030f120fcc1cb81d716460bd4050926b1c6e3c54112815303764a7c12786c50a3a4b0a0ecc5270bd61dbc40a818310c2206c2b041d781624c2a062c20d0189071610280b1040e0bd2058cce901621fcc67340b1804a1fdc05841738f5a1ed43d091de82cf1f2438987cc82c302c43fb826923aa34ca058c161016238d20b0c20d0445047e2cb92ec81d317b422340c380ea0aca03bc15b0d360b32012c7db004a0d040134059839e2f6c05c8d4e804b009435786bb08e601642e680250df21a2417092ed0a05016602c839d004a1aec35783ef1f76449a02cc0590106064202cc083041e009436180830d820e7c35786bb083a065402c851705c209341818160804b0e7c0748077004a22bc0e280ef0b3220bc04a8689081901de08f80e905f6020c1ba8525245a48cc38087c303ad00960e2811f01d2009493986c71d7e0edc1da83b9085a030c04a402580ee00940b3874707de05cc1ce87cc82e74b840b992330b9a00940e281670e8e025407480770e02047c0ec8303049a138c28441d9812a030c20e820e82e700940e281670e8e025408f83b7076a0fc4061c0c30605059e03b839f0f9d009607481670b321a74132811f06063f6c30c81d9089a03a40b385990d3a09941e083c725c2173404280bf0b66187c03b870109e6035c08f82e302e604c41ce81fb043207cc01281a504a20dea10cc2a504f6056c32a80e706d507ce85590a708de03120ecc0e900ee16ba0b3c0e90d0648ca03bc1c5023e4b84074868d0dfe1a2404a80770606059c1e685cd0d3a16842fe40778d1a1a240e28095023e03a497f92e705f210a41ce85990f7a01dc1e3869c838b1cec28185970fc1059e181841b04ca1a742cc87e124661f0c3de83b706fe0654107411fa5c203a48938703023e059c0e2808302c10716344868d01d209b475f873b0772096a0b3c0e90a261c1a0b0c0d7010a052c05f839f217e0a74135827681d31f6c0b083410106009c0b386910d121bb437a83371fb6449c074811f038903a60b387db0682009c1368ebf0f8603a40ebc7bd076e0ed403b41c5810a052c14c80d7017e430486190c5095209da0b3c7db0682009c1cf87cf126a059a0c3c4af095a44fa0b0c1610e76059e3a3855e82c31bbc97087db25ce48b4041802709ca408410740e98e8e18e2058c22308460d0413440a1851a02841a08bd681430a3415f820d178100f601e8e01041a0e8201ece17007a0d041d0403d8fe63852014d2a3242d00663ca80a080070fc4258400182e2081407f80b101d2048400183ed05fa12c401381fb000200a41d3873705fe08ac20783bf078200640b08505007a3cbc0f98051046d00f607f87db0d8a162c1398219016900a6090800307da0bf4258802703f60c341688247045a00f4428843b044a00a41f240e987da0bf425881fb075a1cdc000838c8163000c07f83ed05fa12c401381fb000202c4190838d0712224439c82ff10be0e8c90186c5044a02b40f940b181fe07ec1f682fd09620004013800307d204843ed87d101c2) (q (ReplayFast.packedGroup 6 0x1e406d82e3000605e404381e081d70f8c15e40db81ee042407f80b100f2000417183a7004a081408e86ab01b60edc1ea83b9054607040cc827b024a0bbc11480c710a2051c1128fa5056e02b4158862d01d60c142b3831f089212f40f1412585c61e4404480c710a1047607b82a3004e01e410283a702120004087c737077209ec14e85c708961f4407f80b105c602e43c883b10112480c33f810f04de1d947db8b32821f17ac4a5885f0fda1bf44b141098066038207ec891045103de03c8001033503b6179857106c9036e15e82e708021cb40f0408b82f2021e3f7808880f7036c236406580ca01ec0438cd10e56335a043d1d505d6087a03dccad05d64754642407981fe00cc1a3406381fe01860c8820e80bf17bc492917c807333441748c9e806707f40fd80330889006600c8246806707f401940358596331c3b78d0c806707ec11c814a805300a4132824520f900a683f803d2359005e01b811f0bda04948ff4005827241d40028795002e096401e916f263a45aa00bc017027241d40309149066604e483a806322c619e40309149000a1e543d987a922ea0b0c8bb4017800a0cb4014916f000a03f43ca813920ea11fc8b58039002e021c8ba88270c8a453c14f853504fa07bc180834c805f17241a6932906020cfc26c4029800a19ec8c24005827241d4002916f04b2017c8a4806100f204e483a803522d200148b7825900be45240198039216645ac23e802f01ee14d443691710c5e00a40939162805f096447381ec800b00d48b4813920ea017c8a48061000a45dc8c4835901160a4c23f848311be23a48b5800f23ea0b1c4158039261e13b40c4817d22c644b40a0810f021201ec85990f7009e00ba045c13920ea017c8a4800522ee00d48b4835904ca00f4007916b0a92138c85990f70202022c1c080a50a4a2b12045c5491e0a116c95984c50532077418b400580be4524002813920ea01840454005827241d4132803d001e45ac379854909c64c748b990b321ee24cc019809d020200148b18821057603b2045c47f22d600e4190808722ea209c8a78330806b04e483a803504b200f48b7916b0c8e1f0402f9149231245dc09c9075006a09648b7803d22d619ac132800f0de64c7437c929722e645c48ba80250cc21a5c31b87dd0e1e1fac54886dc806b017c8a481b3225a050c09c9075006a0184045847f090645ac00783210a7a45d413a811d0f86238447188e9094212a4255926712a620ac8b890b325a6057c0be8319039203fc06b86ed16661b0c8b982df02d60f72045c13920ea06cc896803500be4524030916f00f3021c94e81ec80bf04e483a808b22d600f402f8827229e053c13a405f827241d4045916b007a01e402f916f0906003c09a90b30c7603fc08490f703e213bc117923d22e644b4154853d04ea238446f922f124e1bdc30085ff0db504d601e84ab021e18ec41288d1054d022e02f916f027241d42698f8d0c8e022c132800f06ce138c03c90b321ee137c27091130ab2159409a80050532209c29a914f07a5022e02f847f22dd017e045805f1211022e09c907504e6096202fc8d50396017c250813920ea096423e808a8397017c250813920ea09648b5825d007218cc870921904fd017e09c867b039645ac0b2825d21c2242494e813920ea095402f84e321ed097633d813902ca196c18a41ed921209ca0e5c13920ea09640e58651035a45a4139813920ea096423e800f120e24248a7929d01ee18ec29a810f08aa014c85941cb827241d412c867b02f63e2c7c791750c6206b40e5916321ea0de40ce819522ee1f2c60a865d0e1e05e46778cff13ba17a44ea82070ab634344818b8708261c842e281ed092644020e5c13920ea096432f832f13a904e602484810271053e29e8322827345ac024848722de06c40db912d069645a208ec275244a0a0a07ec79501f9012608e800f0a26047400784e100de072c23284e3195e134c7c6814f22de02cc8b5811d001e072c26e806f08ca04e404291670df2011c0249171054242cc89684af017e14f44398372829f01bc0e584650be2156408e800f09c245cc269826b22d6053c1ca917122ea1ebc28581a70a6a0f4c91c84e883970474007866b0cea19e48b7917722c609ac0d587a522d645240a791710c5e00a40db9168823b134c7c68245040245ac059916e81fb03f48c2408b8116003a07ec25d090e03f48bb91890f520ccc8a440fd84ba03f483a847f22d6156408e833681fb45bc3d291770522461407e91490aba45bc83a8259052a082c10681b901b62b4466b815303fa2e1c1ed8c15080a072c287800e8397043c084891d03950a5683a80fd22de452412c834106da0a548b14341998e060c0fe8c14852b0d3c94a91f521bd0a468c2817881fb45bc2ac80fd0cea0a440bc40fd85e219d42ac916f052206ac83a850f02ca003c103807904162104568810f021242cc87b800703e213bc8f6925b014603f426781e885231ebc3dd9175052a45a208ec03d090600f400785590682128425590b3069a45d426188bd11a20a44084811d21ed0d0601e800f0072022c46788d3245e453c261828322ea15c4198433788fe45ac896853d069a45d426188bf229e1eb413a4333835a45a2198c2930ab20d32197c909253a136c191c1a5225907be38881ef24690c8629d84c3244a) (ReplayFast.packedGroup 6 0x8a4213831b0bf100e60498038812f04c4001409381fe07ec00ac0b1010a064413d8015004e025c049836507320c1c22c8fae812f027c0134093802a009c3ed80b1010a064416a4015868e025c00a80ed051500561a380b1010a01e40c881170126025c0948015048209ec21388b524063af4095818d1f4a0b6406880cd0561027e16287f305a5025e01287a2812725dc1a3408787321fcc1c44081a37600f4841407780ee473a022c045088501de01e909280cf1cc4640406584160a2202ec41b08b64b548e3405986ee2eca02bc29703e60312029c05700a61e0c0ce813680af17242ea838680a705b4038823f0b9a01b2028c2690389013e17e8002807307e4042403592ca4c82019c0ff00020e9c05890bf03f608140128f0703c20384152829d04f6171c112808910a2104c42e831d1122258c12b802b054500be01285110d2200bc972813d0e12151c14380c8805f144434883a725ca1c2c2a382ff0a0a0512010c54d029100262f6885d0a72258a003c2e3000e002403c801709de0f42004c009002e115c3c64007801201e400b80ff0a1e001c0db84570a1e0b8c4788abf00a21e32004c079002e0084004850f007100260048079002e143c0108207006603fc17181ab035a115c06c802f006a014c07b805680130084019801701fe013c22b8008809f005c03c8521004200e60d58006804301e407f801708ae036428782e300721b9c01088f107a2013c01a848700a7416484a810d21ad00e603c85ef002e0dc428780ff05c62afc01c8571013e0f4402884ef036e001a027c0f700ba01e400b850f01fe115c06c8207023647b4029804f09ce00d4032811323a2457c02c914480cb41cc837908d00b314f402c405d80f217bc00b80ff040e00cc171818503b23cfa02cc033002e03fc66182fb0306055202bd02d0046028c04b84570345014634883d11e221f342ce85470191010e23081d6805f00941e886911e221b9435486e1125a24d424f85a522a9001e171800700f2005c02e802f11e2027a017c00700f2005c02e82e300a2042c03287b901520ea418c81b3044206b402b803321ea11fc02c9085042a0ab40338077107e499c91b853d00864b248fa88e1117e0a7c14680df0bfe09243b5863d181e4254017909280ef001c03c801700ba0b8c02881ad03660ea402b88490441019608582e3055e014432990f500b2197c47d91f5120209cc15f87bb0f5e18d4054909311ca003a02ec2e30f2a1a4435482e30216194c157805102ca43d442c805904e643fc47d400780f20194028906905c60174054906704021eec157800705da335a032c2e300ba02a400b8691084a1ee466b405d80ba01e400b86910d160ea414d86ed00ca1b84425806d83520b3466b406581fe2afc04f91d50351017617182af00f2005c0d98165000e0ea4384870b023e11e443681e70e8a256202cd05f021641e202bc1bb20e1014603c82e311e201f404082e3055e041c08980db000e041c02840078d22001c0b2847912a208c2028c113013e1eb43d09123224a19d47f5401780a2020403c80ff05c6021c00b805704d217bc037867321da19ac246923b0436207415083ab0d66017202bc087002e01b40db80a700a201e41038057036206ac346821d0d121e54171809301fe19cc05990ed0bda00b4074800f01f61ef41d58217217a432c85890d505ba18fc44f4057802e06dc04380a700a201e4040820701fe0b8c98e806f21da19ac981923b0d260b5c3228643103a3b6c099806502de43548a1807700b1005e04380a700a201e417180c7002e015c98e866b05ae1a4c91d881d0445015e086803d263a433a00bc051014e0b8c03c8087018e0abc049821d00ae043401e8017219d015e02880a705c60abc277808700a2029c04082e300f21c1c34480c7055e081c03a85ed005a00dc111805708be06940d68237025e109410c40c785c60abc049811302223b041229055002f01d427780170e0d021e053805105c6021c21b82ae8187415c12c90d0810f029c02880ff00de026402680870186031c088911d04d6447a061c2e3086d021e0858103010d029e289807880a301e428980a701fe01e4103803301ee3cfc17180d723da014c02880d302ca230406186e703d1030e03c80ff0066029c040820701ee17bc06980d71e7e47b4029804f05c6059446085fd0b9a16cc08f920701ba02b434f86430dda485406183bf07fe19ac2a68693127a162c22f815102f61c7c07e8b7d1666336207ec0fd10be07ac5b38c0b182e303c1e58c0881fb480c463925f17022e0c13480a1096903de264807881a7011c5e940a781fe45b403c8081040e00cc07b810b020e03fc17185131dbe3b8426480a7210a23c455780e705ae00e40508c9c814f008c02990b701a6017c053826081ef01e407b81130a26036e01e8259223a036c88f40f780f2144c83382450402419483480db80a60b5c92440c7a13a09ac8504087a19e09ac8684081841a01e603c820501fe0204043815d02f1021e04381090102009c03c8001074e043a043c0790002066c151408181020b9c08482e300f2081400182a304f607843c88851010e0222040c2e300f200cc10280030102054c00082b902de0af478a885110ba03f420f8229010f0e6c17180c70fde1aac0bc408181b6021c0bc8081011103ae07582aa810f)))) (q (q (ReplayFast.packedGroup 6 0x12c3e780b7000200ec0d5807901f645540b181690c961c7c019808500c6026c33a845f03b616cc37882e30072017434f8203003e01940e78053107220ec9018335180600245b9406597c6318474a86050012214200fc2f90fbe250441e805300ca2ccc06787f3003d01965e187f317c9014e03e81cf0232045413480dd0d92023a025c079004e01540d5809b010a004c37d81b1016e000401d804300720174031869f040603141a480530096019405e8de71bf63e7c5d84065a38601946f4845704d101963fe806480a700ec02e8063038a00ec02a81b1004e004c02180b7000206ac04d80c5069201e404286fb0072018c22b8053017a1cac8e1872904d23a02013c055036202dc0d5804300ba018c10180bf090e000c01340659ba61b2c7cf8baa80972c3458787fd1601009e01d8001013609f402584870d3e0d2401380070165009e1a481390182461c0138064818332e465d87f3195902fe02180c1017d0316325923481831f3c32580a2800314a400040bf80760174036405380a60804160405580aa02de22b803700f202148ff40b395322b4c56180d515990156021805d00c6059437d80b300aa1a440148007010210945634081810209141329080816702cc0b286fb00ba115c0018007005102d63ae86cb002902ce01d805d00c60712021c457036e02cc01b8165018201e48ff9271097e010a059c1ad0c861f0404d40598fee01647158ea50cee37fa058d11f04b2419a000d2070001017e02f80008013002400040ab846a0002016c02d000102a61c78000814b047c000403b8076000204fc2610001026e0748000812f19640004093a45a0002048c3710001023616b8000806f00dc000408b89ce0002044c33d0001021e1598000810b061400040838992000203fc1dd000101e62f6800080ef17bc00040738b920002031c20b000101761068000807307f400040358a260002019c5fd000100be2e68000805708c40004005a47600060008004804f09148d24001800205c200cd0fd0036235a002c00107d61e8a000c03903f6009c00080050032018c0f040278002022a002c1c9012500060008055000900060028071007204c407080330002105c37386ad07721cda000c0270406001403880e1011217ac13d85c700020a7401a82a2800b00e40fd802501fe02d401580050da2038405286bf0111001603980390262000409082330e0e1a7c0158027004a03fc05a8039000204840988079040a001413d82f901c202942e3844b05b6060c40a92e310be480c49d87910fbe0cac177402b807200040908131005e1aac1db839d00ba1aac1db839d082a02ac015407380660382015d19f05e20df200cc0270fb61f4401c8001024204c407f827b08a6057417c85c7061a0b44155822d071a112c99085eb060e214440f80350766217400c82570056258a031c09700710006000803880c3144403f403980c2018c01c816080c305dc07f807303ca0182039c07700e6009c01280ff0fe6053404381f5016d01de03980270242027a039c03900c501968d383272369015622b800280933d0c11240038006144c0244053a3b209ac8e7404f849a0c2471f40498006012410684c90be2014c2fe40498416000a00ac0c500ed000e0ce8015036e000c024804f011a01540d8812d0246067c048826325e60f040784055809e17c41898091093a4b3c05580728093082420a8003002a06dc2f8819d016201242758783042204dc14283c902cd012600a81b1010a01e403280b1040a09ec00181b700921d7422e91a92272056c3dc83508093000c03280b10be2026c00a81b1010a01e41028001036e015419c80d7017e42fc85283250652012482190c680cb019417e804f80e20d1a001c0710106021403082fd01060214038800300c100562f8819d002a13ac1cf83cf0f0603ec2308137050a1dd42b587c9015216ac0658712802b01c400a839b040606841074015802a3ecc3c3819d08c617c403881b902ea071c24d80c7093a071c10181b9010a083c17e8079082a0004258919f07720ef428d924101ae00a427192f2802b01c40ce80150372080c13d80c9010a02cc10780b105fa013c03c800108ba12c40ef80eb0172431a064c083018f082430840158736068400a40bd8dd602f407940c584ca091484540c18182405412c8ede818309941008ee28167021400a81310162000c3ae40a985c248ca053c0a7061e2c943fb8b46814f2d0c05380251689029e5a3830f0fe62c92050cacb01422b32051c54705fd00ce28980330127080c13d40338a2a144c28580a30126029c3ed87d1010a00040908079037e13cc0e483e9017e035c351822500660374073885106720064373914704ae02a4225815d0aae0c1c1c640a9a28e0ee425840a7804e000c0f040938a26024a051c50b0a2a144c04282770127079428a834680e70cec308403983f601cc0bf80730c22024c01c81f5010a174c077822903860a0412180c104d9024e0ff81a100e707ec049803903f201cc012927c812700e40fc80b10f3601ec08b827b010a01e41cf8025032e25dc12080a3017e024c16782bd061610040ea83f8814725dc01c81f9073e070c2fa850b0a0e18b47bd4093848201e40ca841d0b8e0894428888b01261fcc12582b501ca17e2049c225240622d442b88850b8e0904162818f0456) (q (ReplayFast.packedGroup 6 0x80c5c4400d8072002c0128c168017002c00a800300ba004c0068018801f000c02e80ab001e366a00cc01300060174055808b0ae2392a00bc00300ba02ac730400d8fde15c40458e4c8017005401c805d002600241018c511cbe2f2c209800d1cba0fa42e380170f223b0c0e88d3d1c7e02b4005401780ba00e462880130012214442e8a97106600446cc4015800602ac00a87f70599005600980170032372400a8405003e214442e80111065007e75c8003002600241018c010a2219241128791015202b43668d728033000c00980090406005c75c8c01002a17a4288841915ae35cc42f92030c92089405486c50d1d005e3fe8d0e802b00e400f40138002017403180d88013018c006800915a5004606e800f8dce021a004c05501060174598800300ba0bd4000807b153a029c00685110bce003c3488039012200cc5588b270826149c004839f1e221f3438f87650022252c42f862b04e2258a008c3e9037a170c00840098a4e2ac420985e707d206f42e18009007e4b8c42f853f0023480c49d828f03a212943ef400f8fde2cb2006c0ab000700d400140098012060c00c400996262c7c3f98b20800700040048003036e00341c187cc801b000c0008672800701740018001001a018c06c8075011a021c37a82af04b62b32006c00102ca020c04480730ce1002e362807e8013017403b809700d9000e000806300f6020c031802308ca43f430b929302ca046c023805e800301e4042820308ae0004007844d06d20a64004800d00061dfc0b94009801e000422b836923fe024c0068063001216d40fb82fd00d9002622b8001001a0da48ff8093216e0a640d38063006a017400b80c2800300d4004800102c9002622b8063006a00ec004820300e2003c006805d00261d740018001001602d400a80bd0fba0162007c035006d00360128063001a0c3c0328ac6801b000422b802d006a0024005805d011a080c01280030022059438088f906d2203485b844f09de15a43e78031074a00341348b811962333c6608ceb079633c2006c00f0186084c11380b102020274434906d001a41c2008c08908ae000c02e8007006a11840008599005a0024038808d00f2080c031868d053200a400886f50ef603ec49e808709fa06b40d287c90e3e0084251903f05ee0072010c03501020374003802900c6008409f8007005e00f41348485004e003c1928b78807b2e046588cc1059233aa017cccf0432009e1348186804303e417b80d700b5007e03387f30ffa31fa00dc21713e900665588abb0fe62af2008c6f500220084181400b806a002c00c82452121006601e800a802f0144027400b8106009c005902b200e191c2d6400b806a006c00582652399002e00d80270016005c00c809f0532007a00cc019003f09948eb40178b32005a00dc0270016422484b8ee90c8e020c226845100e6006c87e8079003e272a013c259040200d4848401f89ba00ca00bc0770065004604a842b099900166658045197900060008063009a01bc95a4001835606dc0d8806300de115c00190ed013243d4018804700220004864913b22b245e48c88143042601a4002801722320274386887704a646fc270800900ae007c8dd401780c601bc22b8099008e004400081b70356456400190f52322156401c81b12276005c1ae91c1000a3fa47f3805d09de158c271802f0012015c11d804f086a064a00bc06921da45e4109814300de026402390c900620d4c423884d0e1a21f404e911900d613bc1548017237d0006008806300de115c04c80470062000c87a90ed036206ac10180390ab2010c0009165229642d410a806902860d540c48847109a1c3443e809d21f201ac27782a922fe005e33182488003018c02e8039040606c40d5800108ae000c87690f500de02640238011008600c40db8325002e47f40138267170e32dc5688cc702ae0d240b1804106aa0d5c857915d017202ec33a871119221ae467740418426454485d8181015e02e439188690081005e00090f500de0264023804300f203ec192806f0132011c876807d0096005c6598acd19a2093c024401780de0264018804b0f2a0c94109807d00a62b1c10c8c0d16fa0e4c00b824f02ae22844528cd924c2038c491804080a701bc04c90ed004a014c032cad300ab1fcc56a4053804a011c03e8049802e01243f98cb902c6014a024cb8b1a1e0214679826901760122029c79521ea1fcc5c4805306aa0d6485d9197017602e433a8cf10d7206d2029d0af01760214678404b864a32ac65e8ccb049e01163f98cc8808744a489890a706aa2dec56280bb000a3302013ccd119860e2c67b40118022115c122806300de0264023800321ea43b40d880010356080c00280350012003c013912b2266061c1aa8cc0804f091429e8325004e42f411e919a804f02846758cc3170602ec1aa90b08023115c122806300de0264023800321ea43b40d88001035606dc1018005006a002400791932196015c89e915b238a084c3208069014e14f413c8bdb008a00440578158803f041405340138cd61a4c001877f002606b404d40139db6069404d400980860174031869f040601e401d80550356009c37d8033010a026c2d986750096117c3e7871f00122b4c17c87df1286004c40f8b3306de1fcc067401385ca2a72004c0550362009c00980430df6) (ReplayFast.packedGroup 3 0x24b489b808f002a192c50a80610dce13bc171830304be02b4007892b002e1fcc65480e71831005e60680e71931005600580030a221a443e68675126a00ac009800901fe0174051855f07561a5407a83028023002c1d2839f00060094000876103a606ba007cb8b0fe62df2006c00b004a080c5c48083002600240058025001a02ec678400d8106000c0058691004a004c004805d002a004472085c5001a217c901843b028e073419a8ddd07aa054c09d83a506221f3433a83aa801b00340098009152e005c4b180dd001d004600a8083001a002c01280130012101467888ef10a2217454b88330022329a00ac00b004a))) (q (ReplayFast.packedGroup 2 0x23401280390026002407f8f1b0e021a543269223003a004417b89568003002c0018083001a1a4402e80130012080c07f85111e221f3449a871f0cea0004328855f07561c0434f801b1666003a000c00300161444348848f035606c403e87cd0cea3c440158599001a029401c805d0026002410180ff0002) (q (ReplayFast.packedGroup 1 0xe141cf83a500061b9c1288007001e0fa40028ec31e2a062c675400590a2480c42e88b5000a109c1c840038006002c3488511000206dc0b280830056) (ReplayFast.packedGroup 0 0x2e80130012080c01c800b004a003404680830002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36558 : (runProg 6 (evenMask 217) (s36558,get4 s36558 0) p36558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h44 h64 h76 h80 h84 h99 h103 h108 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s36558 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3283 64),Z6546,(R u1 Z3 1)⟩,⟨(R u80 Z812 80),Z4358,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1554 29),(R Z5191 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),Z5653,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3527,Z6829,(R (R Z162 u12 12) u20 20)⟩,⟨Z1119,Z4702,Z1119,Z1119⟩,⟨(R u99 Z1848 99),(R Z5312 u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R Z2651 u20 20) u56 56),Z5800,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z354,Z3793,Z7097,Z354⟩,⟨(R u120 Z1247 120),Z4827,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5406 u20 20) u84 84),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R (R u120 Z2887 120) u128 128),Z6050,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z529,Z4030,Z7540,Z529⟩,⟨Z1410,(R (R Z5079 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5518,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3034,Z6272,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3351,Z6618,(R u65 Z22 65)⟩,⟨Z883,(R Z4418 u127 127),Z883,Z883⟩,⟨(R Z1604 u127 127),Z5217,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2512 113),(R Z5697 u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3582,Z6895,(R u1 Z207 1)⟩,⟨Z1144,Z4759,Z1144,Z1144⟩,⟨Z1924,(R (R Z5334 u20 20) u84 84),Z1924,Z1924⟩,⟨Z2742,Z5850,Z2742,Z2742⟩⟩,⟨⟨Z383,Z3825,Z7148,Z383⟩,⟨Z1316,(R Z4848 u127 127),Z1316,Z1316⟩,⟨(R u120 Z2073 120),Z5434,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2949,Z6088,Z2949,Z2949⟩⟩,⟨⟨Z557,Z4146,Z7610,Z557⟩,⟨(R u76 Z1451 76),Z5104,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2319 109),Z5544,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6386,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3413,Z6682,(R u1 Z43 1)⟩,⟨(R Z957 u20 20),Z4518,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1736,(R Z5246 u127 127),Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z5723,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z270,Z3639,Z6972,Z270⟩,⟨Z1172,(R (R Z4785 u20 20) u84 84),Z1172,Z1172⟩,⟨Z1957,(R (R Z5354 u20 20) u84 84),Z1957,Z1957⟩,⟨(R u120 Z2774 120),Z5956,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z406,Z3877,Z7267,Z406⟩,⟨Z1353,Z4871,Z1353,Z1353⟩,⟨Z2156,(R Z5463 u127 127),Z2156,Z2156⟩,⟨Z2978,Z6148,Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4243,Z7695,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),Z5138,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),Z5578,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3087,Z6440,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3463,Z6736,(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),Z4579,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5283,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u49 Z2586 49),(R Z5752 u127 127),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z303,Z3726,Z7045,Z303⟩,⟨Z1200,Z4806,Z1200,Z1200⟩,⟨(R u103 (R u99 Z2009 99) 103),(R (R Z5376 u20 20) u84 84),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u120 Z2817 120),Z6000,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z3986 u20 20) u84 84),Z7390,(R Z482 u12 12)⟩,⟨Z1382,Z4901,Z1382,Z1382⟩,⟨(R Z2215 u35 35),(R Z5493 u127 127),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2997,Z6210,Z2997,Z2997⟩⟩,⟨⟨Z715,(R (R Z4303 u20 20) u84 84),Z7844,Z715⟩,⟨(R u29 Z1506 29),Z5162,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),Z5614,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3205 u128 128),Z6484,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3318,Z6554,(R u1 Z7 1)⟩,⟨(R u80 (R u76 Z820 76) 80),(R Z4366 u127 127),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1564 29),(R (R Z5195 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2495 49),Z5658,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3534,Z6843,(R (R Z166 u12 12) u20 20)⟩,⟨Z1124,Z4722,Z1124,Z1124⟩,⟨Z1856,(R (R Z5317 u20 20) u84 84),Z1856,Z1856⟩,⟨(R u120 Z2659 120),(R Z5806 u127 127),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z360,Z3799,Z7103,Z360⟩,⟨(R u29 Z1260 29),Z4832,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2058 103),(R (R (R Z5411 u20 20) u84 84) u127 127),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R u120 Z2891 120) u128 128),Z6056,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R Z536 u12 12),Z4039,Z7544,(R Z536 u12 12)⟩,⟨Z1417,(R (R Z5086 u20 20) u84 84),Z1417,Z1417⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5527,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R Z3046 u127 127),Z6350,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,Z6654,(R u65 Z28 65)⟩,⟨(R Z907 u20 20),Z4435,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u80 Z1640 80),Z5224,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2519 113),(R Z5706 u127 127),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3591,Z6909,(R u65 Z232 65)⟩,⟨Z1148,Z4765,Z1148,Z1148⟩,⟨Z1936,(R (R (R Z5339 u20 20) u84 84) u127 127),Z1936,Z1936⟩,⟨(R Z2755 u56 56),Z5855,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u80 Z387 80),Z3850,Z7178,(R u80 Z387 80)⟩,⟨Z1323,Z4853,Z1323,Z1323⟩,⟨(R u109 Z2110 109),Z5443,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2959,Z6102,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z594 76),Z4167,Z7640,(R u76 Z594 76)⟩,⟨(R Z1461 u84 84),(R Z5114 u127 127),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2323 109),(R Z5550 u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u44 Z3062 44),Z6408,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3425,Z6696,(R u65 Z63 65)⟩,⟨Z962,Z4531,Z962,Z962⟩,⟨Z1755,Z5258,Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z5735,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z289,Z3675,Z6982,Z289⟩,⟨Z1180,(R (R Z4789 u20 20) u84 84),Z1180,Z1180⟩,⟨Z1966,(R (R Z5361 u20 20) u84 84),Z1966,Z1966⟩,⟨Z2778,Z5964,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z440 65),Z3881,Z7308,(R u65 Z440 65)⟩,⟨Z1357,Z4883,Z1357,Z1357⟩,⟨Z2179,Z5468,Z2179,Z2179⟩,⟨Z2984,Z6156,Z2984,Z2984⟩⟩,⟨⟨Z671,(R (R Z4254 u20 20) u84 84),Z7725,Z671⟩,⟨(R u93 Z1494 93),Z5143,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),(R Z5585 u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6452,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3488,Z6742,(R u1 Z102 1)⟩,⟨Z1091,Z4603,Z1091,Z1091⟩,⟨(R u44 Z1829 44),Z5295,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2603 113),(R Z5773 u127 127),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z314,Z3732,Z7057,Z314⟩,⟨Z1209,Z4811,Z1209,Z1209⟩,⟨(R u103 (R u99 Z2016 99) 103),(R (R (R Z5381 u20 20) u84 84) u127 127),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u103 Z2829 103),Z6012,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z488 76),Z3994,Z7501,(R u76 Z488 76)⟩,⟨Z1391,Z5058,Z1391,Z1391⟩,⟨(R u99 Z2235 99),(R Z5498 u127 127),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3006,Z6218,Z3006,Z3006⟩⟩,⟨⟨Z742,Z4314,Z742,Z742⟩,⟨(R u29 Z1510 29),Z5173,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2395 45),Z5623,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3209,Z6496,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3324,Z6562,(R u1 Z11 1)⟩,⟨Z830,Z4378,Z830,Z830⟩,⟨(R u29 Z1568 29),(R (R Z5202 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2501 49),Z5667,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3545,Z6858,(R u76 Z178 76)⟩,⟨Z1134,(R Z4729 u127 127),Z1134,Z1134⟩,⟨Z1871,(R (R Z5324 u20 20) u84 84),Z1871,Z1871⟩,⟨(R u120 Z2671 120),Z5814,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z369,Z3813,Z7112,Z369⟩,⟨(R u93 Z1287 93),(R Z4837 u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 (R u103 Z2062 103) 120),Z5420,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u113 Z2921 113),Z6070,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4047 u127 127),Z7578,(R u76 Z542 76)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5092,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u45 Z2310 45),Z5533,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3050 u127 127),Z6356,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3382,Z6664,Z35⟩,⟨(R Z930 u84 84),Z4462,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5234 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),Z5711,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z255,Z3613,Z6924,Z255⟩,⟨Z1158,Z4773,Z1158,Z1158⟩,⟨Z1945,(R (R Z5343 u20 20) u84 84),Z1945,Z1945⟩,⟨(R u120 Z2763 120),(R Z5862 u127 127),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z392,Z3855,Z7217,Z392⟩,⟨Z1330,(R Z4858 u127 127),Z1330,Z1330⟩,⟨(R u109 Z2122 109),(R Z5453 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2967,Z6118,Z2967,Z2967⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4187 u127 127),Z7662,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1477 29),Z5124,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),Z5567,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3067,Z6420,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3451,Z6719,(R u65 Z67 65)⟩,⟨(R Z985 u84 84),Z4546,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1761 u97 97),Z5265,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2556 113),Z5740,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z294,Z3691,Z7010,Z294⟩,⟨Z1186,(R (R Z4796 u20 20) u84 84),Z1186,Z1186⟩,⟨Z1971,(R (R Z5366 u20 20) u84 84),Z1971,Z1971⟩,⟨Z2787,Z5980,Z2787,Z2787⟩⟩,⟨⟨Z455,Z3886,Z7322,Z455⟩,⟨Z1363,(R Z4888 u127 127),Z1363,Z1363⟩,⟨(R Z2184 u108 108),Z5475,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2988,Z6182,Z2988,Z2988⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4266 u20 20) u84 84),Z7746,(R Z695 u16 16)⟩,⟨(R u93 Z1498 93),Z5148,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),Z5598,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6464,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,Z6771,(R u65 Z125 65)⟩,⟨Z1101,Z4651,Z1101,Z1101⟩,⟨(R u44 Z1833 44),Z5300,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z5781,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3739,Z7064,(R u103 Z336 103)⟩,⟨(R (R Z1226 u20 20) u56 56),Z4817,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u103 Z2027 103),(R (R Z5388 u20 20) u84 84),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 Z2870 120),Z6020,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u76 Z498 76),Z4006,Z7507,(R u76 Z498 76)⟩,⟨Z1400,Z5068,Z1400,Z1400⟩,⟨(R u44 Z2245 44),Z5506,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3020,Z6226,Z3020,Z3020⟩⟩,⟨⟨(R u80 Z755 80),Z4327,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1530 93),Z5178,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5637 u127 127),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u64 Z3267 64),Z6512,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3328,Z6610,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4403,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),(R (R (R Z5207 u20 20) u84 84) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),Z5675,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3566,Z6876,(R Z190 u84 84)⟩,⟨Z1139,(R (R Z4752 u20 20) u84 84),Z1139,Z1139⟩,⟨(R u109 Z1906 109),(R (R Z5329 u20 20) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),(R Z5842 u127 127),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3820,Z7118,(R Z379 u16 16)⟩,⟨Z1307,Z4843,Z1307,Z1307⟩,⟨(R u120 Z2068 120),Z5426,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u113 Z2934 113),Z6080,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z546 76),Z4134,Z7606,(R u76 Z546 76)⟩,⟨Z1443,Z5097,Z1443,Z1443⟩,⟨(R u109 Z2315 109),Z5539,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3054,Z6370,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3392,Z6676,(R u1 Z39 1)⟩,⟨Z934,Z4502,Z934,Z934⟩,⟨Z1723,Z5241,Z1723,Z1723⟩,⟨(R u49 Z2528 49),(R Z5716 u127 127),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z261,Z3632,Z6960,Z261⟩,⟨Z1165,Z4781,Z1165,Z1165⟩,⟨Z1949,(R (R Z5350 u20 20) u84 84),Z1949,Z1949⟩,⟨Z2770,(R Z5872 u127 127),Z2770,Z2770⟩⟩,⟨⟨(R u80 Z397 80),Z3868,Z7235,(R u80 Z397 80)⟩,⟨Z1344,Z4865,Z1344,Z1344⟩,⟨Z2145,Z5458,Z2145,Z2145⟩,⟨Z2972,Z6132,Z2972,Z2972⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4211,Z7680,(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1486 93),Z5129,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z5572,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6432,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3456,Z6729,(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),Z4555,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5275,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2575,Z5745,Z2575,Z2575⟩⟩,⟨⟨Z298,Z3707,Z7029,Z298⟩,⟨Z1196,Z4800,Z1196,Z1196⟩,⟨Z1975,(R (R Z5371 u20 20) u84 84),Z1975,Z1975⟩,⟨(R Z2809 u56 56),Z5988,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z476,Z3978,Z7343,Z476⟩,⟨Z1370,(R Z4893 u127 127),Z1370,Z1370⟩,⟨Z2189,(R Z5480 u127 127),Z2189,Z2189⟩,⟨Z2993,Z6194,Z2993,Z2993⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4278 u20 20) u84 84),Z7805,(R u80 Z711 80)⟩,⟨(R u29 Z1502 29),(R Z5156 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),Z5603,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6476,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3501,Z6810,(R u99 (R u65 Z129 65) 99)⟩,⟨Z1114,Z4675,Z1114,Z1114⟩,⟨Z1837,Z5305,Z1837,Z1837⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z5788 u127 127),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3765,Z7085,(R u103 Z345 103)⟩,⟨(R u120 Z1236 120),Z4823,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2045,(R (R Z5401 u20 20) u84 84),Z2045,Z2045⟩,⟨(R u120 Z2878 120),Z6034,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z510,Z4011,Z7512,Z510⟩,⟨Z1406,(R (R Z5075 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u44 Z2253 44),Z5511,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3024,Z6256,Z3024,Z3024⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4342,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1534 93),Z5184,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),(R Z5646 u127 127),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨(R u64 Z3274 64),Z6524,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 (R Z3285 u56 56) 64),Z6548,(R u1 Z4 1)⟩,⟨(R u80 (R u76 Z814 76) 80),Z4359,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u29 Z1555 29),(R Z5192 u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),Z5654,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3528,Z6831,(R Z163 u12 12)⟩,⟨Z1120,Z4703,Z1120,Z1120⟩,⟨(R u99 Z1850 99),(R (R Z5313 u20 20) u84 84),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R Z2652 u20 20),(R Z5801 u127 127),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z356,Z3794,Z7099,Z356⟩,⟨(R Z1248 u84 84),Z4828,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R (R Z2054 u39 39) u56 56),(R (R (R Z5407 u20 20) u84 84) u127 127),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R (R u120 Z2888 120) u128 128),Z6052,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z531,Z4031,Z7541,Z531⟩,⟨Z1411,(R (R Z5081 u20 20) u84 84),Z1411,Z1411⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5519,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3035,Z6274,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3352,Z6620,(R u65 Z24 65)⟩,⟨Z900,(R Z4419 u127 127),Z900,Z900⟩,⟨Z1606,Z5219,Z1606,Z1606⟩,⟨(R u113 Z2514 113),Z5699,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3585,Z6903,(R u65 Z221 65)⟩,⟨Z1145,Z4761,Z1145,Z1145⟩,⟨Z1931,(R (R Z5335 u20 20) u84 84),Z1931,Z1931⟩,⟨Z2743,(R Z5851 u127 127),Z2743,Z2743⟩⟩,⟨⟨(R u80 Z384 80),Z3830,Z7149,(R u80 Z384 80)⟩,⟨Z1319,Z4849,Z1319,Z1319⟩,⟨(R u120 Z2075 120),Z5438,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2952,Z6092,Z2952,Z2952⟩⟩,⟨⟨Z564,Z4147,Z7625,Z564⟩,⟨Z1452,Z5108,Z1452,Z1452⟩,⟨(R u109 Z2320 109),Z5545,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3059 64),Z6390,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,Z6683,(R u1 Z44 1)⟩,⟨(R Z958 u20 20),Z4519,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1737,Z5253,Z1737,Z1737⟩,⟨(R u113 Z2549 113),(R Z5724 u127 127),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z277,Z3641,Z6974,Z277⟩,⟨Z1175,(R (R Z4786 u20 20) u84 84),Z1175,Z1175⟩,⟨Z1961,(R (R Z5356 u20 20) u84 84),Z1961,Z1961⟩,⟨(R u120 Z2775 120),Z5958,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3878,Z7269,(R u1 Z408 1)⟩,⟨Z1354,Z4873,Z1354,Z1354⟩,⟨Z2161,Z5464,Z2161,Z2161⟩,⟨Z2979,Z6150,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4247,Z7706,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),Z5139,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),Z5579,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3093,Z6442,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3464,Z6737,(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),(R Z4587 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z5284 u127 127),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u49 Z2588 49),Z5754,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z305,Z3727,Z7054,Z305⟩,⟨Z1201,Z4807,Z1201,Z1201⟩,⟨(R u103 (R u99 Z2010 99) 103),(R (R Z5377 u20 20) u84 84),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6006,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z3987 u20 20) u84 84),Z7489,(R Z483 u12 12)⟩,⟨Z1383,(R Z4902 u127 127),Z1383,Z1383⟩,⟨(R u99 Z2229 99),Z5494,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2998,Z6212,Z2998,Z2998⟩⟩,⟨⟨Z722,(R (R Z4306 u20 20) u84 84),Z7846,Z722⟩,⟨(R u29 Z1507 29),Z5163,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),(R Z5616 u127 127),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3206 u128 128),Z6486,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3319,Z6556,(R u1 Z8 1)⟩,⟨(R u80 (R u76 Z821 76) 80),(R Z4367 u127 127),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1565 29),(R (R Z5196 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2496 49),Z5660,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3536,Z6845,(R (R Z167 u12 12) u20 20)⟩,⟨Z1131,Z4723,Z1131,Z1131⟩,⟨Z1857,(R (R Z5318 u20 20) u84 84),Z1857,Z1857⟩,⟨(R u120 Z2660 120),Z5808,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z363,Z3800,Z7105,Z363⟩,⟨(R u29 Z1261 29),Z4833,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u120 (R u103 Z2059 103) 120),(R (R Z5415 u20 20) u84 84),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R (R u120 Z2892 120) u128 128),Z6060,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R Z537 u12 12),Z4042,Z7559,(R Z537 u12 12)⟩,⟨Z1420,(R (R (R Z5087 u20 20) u84 84) u127 127),Z1420,Z1420⟩,⟨(R u45 Z2299 45),Z5530,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3047 u127 127),Z6353,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,Z6656,(R u65 Z29 65)⟩,⟨Z908,Z4443,Z908,Z908⟩,⟨(R u80 Z1646 80),Z5229,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z5707 u127 127),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z244,Z3594,Z6911,Z244⟩,⟨Z1151,Z4766,Z1151,Z1151⟩,⟨Z1937,(R (R Z5340 u20 20) u84 84),Z1937,Z1937⟩,⟨(R Z2756 u56 56),(R Z5856 u127 127),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u80 Z388 80),Z3852,Z7180,(R u80 Z388 80)⟩,⟨Z1327,Z4854,Z1327,Z1327⟩,⟨(R u109 Z2115 109),Z5449,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2962,Z6106,Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4171,Z7641,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1469 29),Z5116,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),Z5554,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3063 64),Z6410,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3427,Z6704,(R u65 Z64 65)⟩,⟨Z979,Z4534,Z979,Z979⟩,⟨Z1756,Z5261,Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z5736,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z290,Z3677,Z6984,Z290⟩,⟨Z1181,(R (R Z4790 u20 20) u84 84),Z1181,Z1181⟩,⟨Z1967,(R (R (R Z5362 u20 20) u84 84) u127 127),Z1967,Z1967⟩,⟨Z2779,Z5966,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z441 65),Z3882,Z7310,(R u65 Z441 65)⟩,⟨Z1358,Z4884,Z1358,Z1358⟩,⟨Z2180,Z5471,Z2180,Z2180⟩,⟨Z2985,Z6160,Z2985,Z2985⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4255 u20 20) u84 84),Z7742,(R Z692 u16 16)⟩,⟨(R u93 Z1495 93),Z5145,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),(R Z5586 u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3102 u108 108),Z6454,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,Z6752,(R u65 Z115 65)⟩,⟨Z1095,Z4611,Z1095,Z1095⟩,⟨Z1830,Z5296,Z1830,Z1830⟩,⟨(R u113 (R u99 Z2604 99) 113),Z5777,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z317,Z3733,Z7058,Z317⟩,⟨Z1215,(R Z4812 u127 127),Z1215,Z1215⟩,⟨(R u103 (R u99 Z2020 99) 103),(R (R Z5383 u20 20) u84 84),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u103 Z2832 103),Z6014,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u76 Z489 76),Z3998,Z7502,(R u76 Z489 76)⟩,⟨Z1394,Z5062,Z1394,Z1394⟩,⟨(R Z2238 u108 108),Z5500,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3009,Z6220,Z3009,Z3009⟩⟩,⟨⟨(R Z745 u16 16),Z4318,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1527 93),Z5175,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),(R Z5624 u127 127),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3216 64),Z6502,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3325,Z6564,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4394,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),(R (R Z5203 u20 20) u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2502 49),Z5669,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z180,Z3546,Z6860,Z180⟩,⟨Z1135,(R Z4730 u127 127),Z1135,Z1135⟩,⟨(R u45 Z1879 45),(R (R Z5325 u20 20) u84 84),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2678 u84 84),(R Z5815 u127 127),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z372,Z3814,Z7113,Z372⟩,⟨(R u93 Z1292 93),Z4838,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5421,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u113 Z2927 113),Z6072,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z543 76),Z4123,Z7580,(R u76 Z543 76)⟩,⟨(R (R Z1439 u12 12) u20 20),Z5093,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u45 Z2312 45),Z5535,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3051 u127 127),Z6358,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,Z6666,(R u1 Z36 1)⟩,⟨(R Z931 u84 84),(R Z4466 u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5236,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z5712,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z256,Z3614,Z6947,Z256⟩,⟨Z1160,Z4774,Z1160,Z1160⟩,⟨Z1946,(R (R Z5345 u20 20) u84 84),Z1946,Z1946⟩,⟨(R u120 Z2764 120),Z5866,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u80 Z393 80),Z3857,Z7219,(R u80 Z393 80)⟩,⟨Z1332,Z4859,Z1332,Z1332⟩,⟨(R Z2133 u97 97),Z5454,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2968,Z6120,Z2968,Z2968⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4190 u20 20) u84 84),Z7663,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1483 29),Z5125,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,Z5569,Z2329,Z2329⟩,⟨(R u44 Z3068 44),Z6426,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,Z6720,(R u65 Z68 65)⟩,⟨(R Z986 u84 84),Z4547,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1762 u97 97),Z5266,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2557 113),Z5741,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z295,Z3692,Z7011,Z295⟩,⟨Z1191,(R (R Z4797 u20 20) u84 84),Z1191,Z1191⟩,⟨Z1972,(R (R Z5367 u20 20) u84 84),Z1972,Z1972⟩,⟨Z2802,Z5982,Z2802,Z2802⟩⟩,⟨⟨Z459,Z3889,Z7324,Z459⟩,⟨Z1367,Z4889,Z1367,Z1367⟩,⟨(R Z2185 u108 108),Z5476,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2989,Z6184,Z2989,Z2989⟩⟩,⟨⟨Z696,(R (R Z4270 u20 20) u84 84),Z7756,Z696⟩,⟨(R u93 Z1499 93),Z5150,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),Z5599,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6470,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,Z6777,(R u65 Z126 65)⟩,⟨Z1107,Z4655,Z1107,Z1107⟩,⟨Z1834,Z5301,Z1834,Z1834⟩,⟨(R u113 Z2614 113),(R Z5782 u127 127),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3741,Z7066,(R u103 Z341 103)⟩,⟨(R (R Z1227 u20 20) u56 56),Z4819,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2030,(R (R (R Z5389 u20 20) u84 84) u127 127),Z2030,Z2030⟩,⟨(R u120 Z2872 120),Z6022,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u76 Z499 76),Z4007,Z7508,(R u76 Z499 76)⟩,⟨Z1401,Z5071,Z1401,Z1401⟩,⟨(R u44 Z2247 44),(R Z5507 u127 127),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3021,Z6242,Z3021,Z3021⟩⟩,⟨⟨Z776,Z4330,Z776,Z776⟩,⟨(R u93 Z1531 93),Z5180,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),(R Z5642 u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3268 64),Z6514,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3333,Z6612,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4410,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z5211,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),(R Z5679 u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3572,Z6889,Z194⟩,⟨Z1140,Z4755,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5330 u20 20) u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2714 113),Z5844,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z380,Z3821,Z7120,Z380⟩,⟨Z1309,Z4844,Z1309,Z1309⟩,⟨Z2069,Z5429,Z2069,Z2069⟩,⟨(R u113 Z2939 113),Z6082,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z547 76),Z4135,Z7607,(R u76 Z547 76)⟩,⟨(R u76 Z1445 76),Z5099,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2316 109),Z5540,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u44 Z3055 44),Z6372,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3393,Z6678,(R u1 Z40 1)⟩,⟨Z936,Z4503,Z936,Z936⟩,⟨Z1733,Z5242,Z1733,Z1733⟩,⟨(R u49 Z2529 49),Z5719,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z262,Z3633,Z6961,Z262⟩,⟨Z1167,Z4782,Z1167,Z1167⟩,⟨Z1950,(R (R (R Z5351 u20 20) u84 84) u127 127),Z1950,Z1950⟩,⟨(R u120 Z2771 120),Z5915,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z398,Z3874,Z7238,Z398⟩,⟨Z1347,(R Z4867 u127 127),Z1347,Z1347⟩,⟨(R u44 Z2150 44),Z5459,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2973,Z6138,Z2973,Z2973⟩⟩,⟨⟨Z618,Z4215,Z7689,Z618⟩,⟨(R u93 Z1487 93),Z5133,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),Z5574,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u44 Z3072 44),Z6434,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨Z87,Z3458,Z6731,Z87⟩,⟨(R u29 Z1057 29),Z4563,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z5276 u127 127),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u49 Z2576 49),(R Z5746 u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z299,Z3710,Z7037,Z299⟩,⟨Z1197,Z4802,Z1197,Z1197⟩,⟨Z1976,(R (R (R Z5372 u20 20) u84 84) u127 127),Z1976,Z1976⟩,⟨(R (R Z2810 u39 39) u56 56),Z5990,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z478,Z3979,Z7345,Z478⟩,⟨Z1374,Z4895,Z1374,Z1374⟩,⟨(R u44 Z2192 44),Z5488,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z2994,Z6196,Z2994,Z2994⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4294 u20 20) u84 84),Z7810,(R u80 Z712 80)⟩,⟨(R u29 Z1503 29),Z5158,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2365 109),Z5605,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3158,Z6478,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3503,Z6818,(R u99 (R u65 Z130 65) 99)⟩,⟨Z1116,(R Z4691 u127 127),Z1116,Z1116⟩,⟨(R u44 Z1838 44),(R Z5306 u127 127),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2628,Z5796,Z2628,Z2628⟩⟩,⟨⟨(R u103 Z346 103),Z3767,Z7087,(R u103 Z346 103)⟩,⟨(R u120 Z1237 120),Z4824,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2048,(R (R (R Z5402 u20 20) u84 84) u127 127),Z2048,Z2048⟩,⟨(R u120 Z2879 120),Z6036,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z512,Z4022,Z7514,Z512⟩,⟨Z1407,(R (R Z5076 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u44 Z2254 44),Z5514,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3028,Z6262,Z3028,Z3028⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4343,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1535 93),Z5185,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2476 80),Z5650,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 Z3276 64),Z6528,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 (R Z3286 u56 56) 64),Z6550,(R u1 Z5 1)⟩,⟨(R u80 (R u76 Z815 76) 80),Z4362,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1556 29),(R (R Z5193 u20 20) u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2493 49),Z5656,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3531,Z6840,(R Z164 u20 20)⟩,⟨Z1121,(R Z4706 u127 127),Z1121,Z1121⟩,⟨(R u99 Z1851 99),(R (R Z5314 u20 20) u84 84),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R Z2653 u20 20) u56 56),Z5802,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z357,Z3795,Z7101,Z357⟩,⟨Z1254,Z4829,Z1254,Z1254⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z5409 u20 20) u84 84),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u120 Z2889 120),Z6054,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z533 u12 12),Z4037,Z7542,(R Z533 u12 12)⟩,⟨Z1413,(R (R Z5083 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z5520 u127 127),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3041,Z6280,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3353,Z6622,(R u65 Z25 65)⟩,⟨(R Z904 u20 20),Z4426,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u64 Z1624 64),Z5220,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2515 113),Z5700,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3586,Z6905,(R u65 Z226 65)⟩,⟨Z1146,Z4762,Z1146,Z1146⟩,⟨Z1934,(R (R Z5337 u20 20) u84 84),Z1934,Z1934⟩,⟨Z2753,(R Z5852 u127 127),Z2753,Z2753⟩⟩,⟨⟨Z385,Z3843,Z7150,Z385⟩,⟨Z1321,Z4850,Z1321,Z1321⟩,⟨(R u120 Z2076 120),Z5441,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2953,Z6094,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4151,Z7633,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u76 Z1455 76),Z5110,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2321 109),Z5548,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u44 Z3060 44),Z6402,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3422,Z6684,(R u1 Z45 1)⟩,⟨(R Z959 u20 20),Z4526,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1749,Z5256,Z1749,Z1749⟩,⟨(R u113 Z2550 113),Z5732,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z281,Z3671,Z6977,Z281⟩,⟨Z1177,(R (R Z4787 u20 20) u84 84),Z1177,Z1177⟩,⟨Z1962,(R (R Z5358 u20 20) u84 84),Z1962,Z1962⟩,⟨(R u120 Z2776 120),Z5960,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u1 Z420 1),Z3879,Z7270,(R u1 Z420 1)⟩,⟨Z1355,Z4874,Z1355,Z1355⟩,⟨Z2170,Z5466,Z2170,Z2170⟩,⟨Z2982,Z6152,Z2982,Z2982⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4251 u127 127),Z7707,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),Z5141,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),(R Z5580 u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6444,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3465,Z6738,(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),Z4595,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5292,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u49 Z2590 49),Z5756,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z306,Z3729,Z7055,Z306⟩,⟨Z1203,Z4808,Z1203,Z1203⟩,⟨(R u103 Z2013 103),(R (R Z5379 u20 20) u84 84),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2820 120),Z6008,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z485 u12 12),Z3990,Z7491,(R Z485 u12 12)⟩,⟨Z1386,(R Z4903 u127 127),Z1386,Z1386⟩,⟨(R u99 Z2230 99),Z5496,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2999,Z6214,Z2999,Z2999⟩⟩,⟨⟨Z724,(R (R (R Z4310 u20 20) u84 84) u127 127),Z724,Z724⟩,⟨(R u29 Z1508 29),(R Z5164 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),Z5620,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3207 u128 128),Z6488,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3320,Z6558,(R u1 Z9 1)⟩,⟨(R u80 (R u76 Z822 76) 80),Z4370,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1566 29),(R (R Z5197 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2497 49),Z5661,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3540,Z6846,(R u76 Z172 76)⟩,⟨Z1132,(R Z4726 u127 127),Z1132,Z1132⟩,⟨Z1860,(R (R Z5320 u20 20) u84 84),Z1860,Z1860⟩,⟨(R u120 Z2665 120),Z5809,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z365,Z3810,Z7107,Z365⟩,⟨(R u93 Z1281 93),Z4835,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2060 103),(R (R (R Z5416 u20 20) u84 84) u127 127),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2893,Z6062,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z539 76),Z4043,Z7570,(R u76 Z539 76)⟩,⟨Z1426,Z5088,Z1426,Z1426⟩,⟨(R u45 Z2300 45),(R Z5531 u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3048 u127 127),Z6354,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,Z6658,(R u65 Z31 65)⟩,⟨Z926,Z4447,Z926,Z926⟩,⟨(R u80 Z1649 80),Z5230,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2522,Z5708,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3595,Z6914,Z247⟩,⟨Z1154,(R Z4767 u127 127),Z1154,Z1154⟩,⟨Z1940,(R (R Z5341 u20 20) u84 84),Z1940,Z1940⟩,⟨(R Z2757 u56 56),Z5860,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u80 Z390 80),Z3853,Z7203,(R u80 Z390 80)⟩,⟨Z1328,Z4856,Z1328,Z1328⟩,⟨(R u109 Z2116 109),Z5451,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2964,Z6108,Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4179,Z7644,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1470 29),Z5118,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),(R Z5558 u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6412,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3428,Z6713,(R u65 Z65 65)⟩,⟨Z980,Z4535,Z980,Z980⟩,⟨(R Z1759 u97 97),Z5262,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2554 113),(R Z5737 u127 127),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z292,Z3679,Z6987,Z292⟩,⟨Z1182,(R (R Z4792 u20 20) u84 84),Z1182,Z1182⟩,⟨Z1968,(R (R Z5363 u20 20) u84 84),Z1968,Z1968⟩,⟨Z2780,Z5974,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z446 65),Z3883,Z7312,(R u65 Z446 65)⟩,⟨Z1359,Z4886,Z1359,Z1359⟩,⟨Z2182,(R Z5472 u127 127),Z2182,Z2182⟩,⟨Z2986,Z6164,Z2986,Z2986⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4258 u20 20) u84 84),Z7743,(R Z693 u16 16)⟩,⟨(R u93 Z1496 93),Z5146,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),Z5591,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6456,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,Z6756,(R u65 Z117 65)⟩,⟨Z1096,Z4615,Z1096,Z1096⟩,⟨Z1831,(R Z5297 u127 127),Z1831,Z1831⟩,⟨(R u113 Z2605 113),(R Z5778 u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z321,Z3735,Z7060,Z321⟩,⟨(R (R Z1223 u20 20) u56 56),Z4815,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u103 (R u99 Z2021 99) 103),(R (R Z5385 u20 20) u84 84),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u120 Z2867 120),Z6016,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u76 Z496 76),Z3999,Z7504,(R u76 Z496 76)⟩,⟨Z1395,Z5064,Z1395,Z1395⟩,⟨(R u44 Z2243 44),Z5501,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3012,Z6222,Z3012,Z3012⟩⟩,⟨⟨(R Z747 u16 16),Z4322,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1528 93),Z5176,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z5633,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3237,Z6504,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3326,Z6606,(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4395,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),(R (R Z5205 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),Z5670,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3547,Z6861,(R u76 Z182 76)⟩,⟨Z1137,(R Z4731 u127 127),Z1137,Z1137⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z5326 u20 20) u84 84) u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2681,(R Z5816 u127 127),Z2681,Z2681⟩⟩,⟨⟨(R Z374 u16 16),Z3816,Z7114,(R Z374 u16 16)⟩,⟨(R u93 Z1293 93),Z4839,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u120 (R u103 Z2066 103) 120),Z5424,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u113 Z2928 113),Z6078,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4126 u20 20) u84 84),Z7589,(R u76 Z544 76)⟩,⟨Z1440,Z5095,Z1440,Z1440⟩,⟨(R u109 Z2313 109),Z5536,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3052,Z6362,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3388,Z6668,(R u1 Z37 1)⟩,⟨(R Z932 u84 84),(R Z4467 u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5237,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),Z5714,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z257,Z3615,Z6949,Z257⟩,⟨Z1161,Z4777,Z1161,Z1161⟩,⟨Z1947,(R (R Z5347 u20 20) u84 84),Z1947,Z1947⟩,⟨Z2768,(R Z5867 u127 127),Z2768,Z2768⟩⟩,⟨⟨(R u80 Z394 80),Z3861,Z7227,(R u80 Z394 80)⟩,⟨Z1335,Z4861,Z1335,Z1335⟩,⟨Z2136,Z5455,Z2136,Z2136⟩,⟨Z2969,Z6122,Z2969,Z2969⟩⟩,⟨⟨(R u76 Z605 76),Z4194,Z7664,(R u76 Z605 76)⟩,⟨(R u93 Z1484 93),(R Z5126 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z5570,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6428,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3454,Z6721,(R u65 Z69 65)⟩,⟨Z988,(R Z4550 u127 127),Z988,Z988⟩,⟨(R Z1763 u97 97),(R Z5267 u127 127),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2558 113),(R Z5742 u127 127),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z296,Z3694,Z7013,Z296⟩,⟨Z1193,(R (R (R Z4798 u20 20) u84 84) u127 127),Z1193,Z1193⟩,⟨Z1973,(R (R Z5368 u20 20) u84 84),Z1973,Z1973⟩,⟨Z2805,Z5984,Z2805,Z2805⟩⟩,⟨⟨Z465,Z3892,Z7335,Z465⟩,⟨Z1368,Z4891,Z1368,Z1368⟩,⟨(R Z2186 u108 108),Z5478,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2990,Z6186,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4274 u20 20) u84 84),Z7761,(R u80 Z708 80)⟩,⟨Z1500,Z5152,Z1500,Z1500⟩,⟨(R u109 Z2362 109),Z5601,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6472,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3498,Z6794,(R u99 (R u65 Z127 65) 99)⟩,⟨Z1108,Z4667,Z1108,Z1108⟩,⟨(R u44 Z1835 44),(R Z5302 u127 127),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z5786,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3756,Z7082,(R u103 Z342 103)⟩,⟨Z1229,Z4820,Z1229,Z1229⟩,⟨Z2041,(R (R Z5398 u20 20) u84 84),Z2041,Z2041⟩,⟨(R u120 Z2873 120),Z6024,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u76 Z500 76),Z4009,Z7509,(R u76 Z500 76)⟩,⟨Z1403,(R Z5072 u127 127),Z1403,Z1403⟩,⟨(R u44 Z2248 44),(R Z5508 u127 127),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3022,Z6246,Z3022,Z3022⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4331,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1532 93),Z5181,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5644,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u64 Z3270 64),Z6516,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3335,Z6614,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4414,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),Z5213,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),(R Z5692 u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3575,Z6891,(R u1 Z195 1)⟩,⟨Z1142,Z4757,Z1142,Z1142⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5331 u20 20) u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2731,Z5845,Z2731,Z2731⟩⟩,⟨⟨(R u80 Z381 80),Z3822,Z7129,(R u80 Z381 80)⟩,⟨Z1310,Z4846,Z1310,Z1310⟩,⟨(R u120 Z2070 120),(R Z5430 u127 127),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2942,Z6084,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z548 76),Z4138,Z7608,(R u76 Z548 76)⟩,⟨Z1446,Z5100,Z1446,Z1446⟩,⟨(R u109 Z2317 109),(R Z5541 u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3056,Z6378,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3395,Z6680,(R u1 Z41 1)⟩,⟨Z953,Z4506,Z953,Z953⟩,⟨Z1734,Z5244,Z1734,Z1734⟩,⟨(R u49 Z2530 49),Z5720,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z263,Z3635,Z6963,Z263⟩,⟨Z1169,(R Z4783 u127 127),Z1169,Z1169⟩,⟨Z1951,(R (R Z5352 u20 20) u84 84),Z1951,Z1951⟩,⟨(R u120 Z2772 120),Z5935,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u80 Z399 80),Z3875,Z7240,(R u80 Z399 80)⟩,⟨Z1348,Z4869,Z1348,Z1348⟩,⟨(R u44 Z2151 44),Z5461,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2975,Z6140,Z2975,Z2975⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4227,Z7692,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),Z5136,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),Z5575,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3080,Z6436,Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z88,Z3460,Z6732,Z88⟩,⟨(R u93 Z1070 93),Z4567,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u99 Z1799 99),Z5280,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 Z2577 49),Z5750,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z300,Z3719,Z7040,Z300⟩,⟨Z1198,Z4803,Z1198,Z1198⟩,⟨(R u103 (R u99 Z2004 99) 103),(R (R Z5373 u20 20) u84 84),(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R (R Z2812 u39 39) u56 56),Z5992,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R Z480 u12 12),Z3983,Z7360,(R Z480 u12 12)⟩,⟨Z1380,Z4896,Z1380,Z1380⟩,⟨(R u44 Z2196 44),Z5489,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z2995,Z6202,Z2995,Z2995⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4301 u20 20) u84 84),Z7835,(R u80 Z713 80)⟩,⟨(R u29 Z1504 29),Z5159,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2381,Z5606,Z2381,Z2381⟩,⟨(R u64 Z3169 64),Z6480,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨Z141,Z3505,Z6819,Z141⟩,⟨Z1117,Z4698,Z1117,Z1117⟩,⟨(R u99 Z1845 99),Z5310,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2649 u56 56),Z5797,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z347,Z3769,Z7095,Z347⟩,⟨(R u120 Z1242 120),(R Z4825 u127 127),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R Z5403 u20 20) u84 84),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u120 Z2882 120),Z6038,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z524,Z4023,Z7523,Z524⟩,⟨Z1408,(R (R Z5077 u20 20) u84 84),Z1408,Z1408⟩,⟨(R u44 Z2256 44),Z5515,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3029,Z6264,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4350,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1536 93),(R Z5186 u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z5651 u127 127),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u64 Z3277 64),Z6538,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,Z6552,(R u1 Z6 1)⟩,⟨(R u80 (R u76 Z816 76) 80),Z4363,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1557 29),(R (R Z5194 u20 20) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2494 49),Z5657,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3533,Z6842,(R (R Z165 u12 12) u20 20)⟩,⟨Z1122,(R Z4707 u127 127),Z1122,Z1122⟩,⟨(R u99 Z1854 99),(R (R Z5316 u20 20) u84 84),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R Z2654 u20 20) u56 56),Z5805,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z359,Z3797,Z7102,Z359⟩,⟨(R u29 Z1255 29),Z4831,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2057 103),(R (R Z5410 u20 20) u84 84),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R u120 Z2890 120) u128 128),Z6055,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R Z534 u12 12),Z4038,Z7543,(R Z534 u12 12)⟩,⟨Z1414,(R (R Z5085 u20 20) u84 84),Z1414,Z1414⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5521,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3045,Z6286,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3355,Z6624,(R u65 Z26 65)⟩,⟨(R Z906 u20 20),Z4427,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1627 u16 16),(R Z5221 u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2517 113),(R Z5701 u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3589,Z6907,(R u65 Z227 65)⟩,⟨Z1147,Z4763,Z1147,Z1147⟩,⟨Z1935,(R (R Z5338 u20 20) u84 84),Z1935,Z1935⟩,⟨Z2754,Z5854,Z2754,Z2754⟩⟩,⟨⟨Z386,Z3848,Z7165,Z386⟩,⟨Z1322,Z4852,Z1322,Z1322⟩,⟨(R u45 Z2084 45),(R Z5442 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2958,Z6096,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z593 76),Z4163,Z7635,(R u76 Z593 76)⟩,⟨(R u76 Z1458 76),Z5113,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2322 109),Z5549,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3061,Z6404,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3424,Z6692,(R u65 Z62 65)⟩,⟨(R Z960 u20 20),Z4527,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1750,(R Z5257 u127 127),Z1750,Z1750⟩,⟨(R u113 Z2551 113),Z5733,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z286,Z3672,Z6979,Z286⟩,⟨Z1179,(R (R Z4788 u20 20) u84 84),Z1179,Z1179⟩,⟨Z1963,(R (R Z5360 u20 20) u84 84),Z1963,Z1963⟩,⟨Z2777,Z5962,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z434 65),Z3880,Z7285,(R u65 Z434 65)⟩,⟨Z1356,(R Z4875 u127 127),Z1356,Z1356⟩,⟨Z2171,Z5467,Z2171,Z2171⟩,⟨Z2983,Z6154,Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4253 u20 20) u84 84),Z7709,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),Z5142,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),Z5584,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3100 u128 128),Z6450,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3467,Z6740,(R u1 Z100 1)⟩,⟨(R u93 Z1088 93),Z4599,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1818,Z5293,Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z5771,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z308,Z3730,Z7056,Z308⟩,⟨Z1204,Z4810,Z1204,Z1204⟩,⟨(R u103 (R u99 Z2015 99) 103),(R (R Z5380 u20 20) u84 84),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6010,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u76 Z486 76),Z3991,Z7493,(R u76 Z486 76)⟩,⟨Z1388,(R (R Z5057 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u99 Z2232 99),Z5497,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3005,Z6216,Z3005,Z3005⟩⟩,⟨⟨Z741,(R (R (R Z4311 u20 20) u84 84) u127 127),Z741,Z741⟩,⟨(R u29 Z1509 29),Z5172,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),Z5622,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3208 u128 128),Z6494,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3323,Z6560,(R u1 Z10 1)⟩,⟨(R u80 Z827 80),Z4374,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u29 Z1567 29),(R (R Z5201 u20 20) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2499 49),(R Z5662 u127 127),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3542,Z6857,(R u76 Z176 76)⟩,⟨Z1133,(R Z4727 u127 127),Z1133,Z1133⟩,⟨(R Z1870 u108 108),(R (R Z5322 u20 20) u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2666 120),(R Z5810 u127 127),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z366,Z3811,Z7110,Z366⟩,⟨(R u93 Z1286 93),Z4836,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2061 103),(R (R (R Z5417 u20 20) u84 84) u127 127),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u49 Z2895 49),Z6064,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4046 u127 127),Z7576,(R u76 Z541 76)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5091,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2304 45),Z5532,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3049,Z6355,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3375,Z6660,(R (R u65 Z34 65) u97 97)⟩,⟨Z927,Z4451,Z927,Z927⟩,⟨(R Z1654 u128 128),Z5233,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2523 49),Z5710,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z249,Z3596,Z6922,Z249⟩,⟨Z1155,(R (R Z4768 u20 20) u84 84),Z1155,Z1155⟩,⟨Z1943,(R (R Z5342 u20 20) u84 84),Z1943,Z1943⟩,⟨(R u120 Z2762 120),(R Z5861 u127 127),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z391,Z3854,Z7207,Z391⟩,⟨Z1329,Z4857,Z1329,Z1329⟩,⟨(R u109 Z2121 109),Z5452,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2965,Z6114,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z599 76),Z4183,Z7661,(R u76 Z599 76)⟩,⟨(R u29 Z1473 29),Z5122,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),Z5566,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u44 Z3066 44),Z6418,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3430,Z6714,(R u65 Z66 65)⟩,⟨(R Z984 u84 84),Z4543,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1760 u97 97),Z5263,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2555 113),Z5738,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z293,Z3690,Z6993,Z293⟩,⟨Z1184,(R (R Z4794 u20 20) u84 84),Z1184,Z1184⟩,⟨Z1969,(R (R Z5364 u20 20) u84 84),Z1969,Z1969⟩,⟨Z2785,Z5978,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z447 65),Z3885,Z7320,(R u65 Z447 65)⟩,⟨Z1360,Z4887,Z1360,Z1360⟩,⟨(R Z2183 u108 108),Z5474,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2987,Z6178,Z2987,Z2987⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4262 u20 20) u84 84),Z7745,(R Z694 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5147 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),Z5593,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6462,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3493,Z6762,(R u99 (R u65 Z118 65) 99)⟩,⟨Z1099,(R Z4619 u127 127),Z1099,Z1099⟩,⟨(R u44 Z1832 44),Z5298,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2612 113),Z5780,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3738,Z7062,(R Z323 u39 39)⟩,⟨(R (R Z1224 u20 20) u56 56),Z4816,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u103 (R u99 Z2022 99) 103),(R (R Z5387 u20 20) u84 84),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u120 Z2869 120),Z6018,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u76 Z497 76),Z4002,Z7506,(R u76 Z497 76)⟩,⟨Z1396,Z5067,Z1396,Z1396⟩,⟨(R u44 Z2244 44),(R Z5502 u127 127),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3018,Z6224,Z3018,Z3018⟩⟩,⟨⟨(R Z748 u16 16),Z4326,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5177 u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5635,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u64 Z3265 64),Z6510,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3327,Z6608,(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4402,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z5206 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),(R Z5671 u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3550,Z6869,(R u76 Z185 76)⟩,⟨Z1138,Z4751,Z1138,Z1138⟩,⟨(R u109 Z1905 109),(R (R Z5328 u20 20) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),Z5838,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3818,Z7116,(R Z377 u16 16)⟩,⟨Z1304,Z4842,Z1304,Z1304⟩,⟨Z2067,Z5425,Z2067,Z2067⟩,⟨(R u113 Z2933 113),Z6079,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z545 76),Z4130,Z7595,(R u76 Z545 76)⟩,⟨(R u76 Z1442 76),Z5096,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2314 109),Z5537,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3053 64),Z6369,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3390,Z6674,(R u1 Z38 1)⟩,⟨(R Z933 u84 84),Z4494,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1712,Z5240,Z1712,Z1712⟩,⟨(R u49 Z2527 49),Z5715,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z258,Z3620,Z6951,Z258⟩,⟨Z1164,Z4778,Z1164,Z1164⟩,⟨Z1948,(R (R Z5349 u20 20) u84 84),Z1948,Z1948⟩,⟨Z2769,(R Z5868 u127 127),Z2769,Z2769⟩⟩,⟨⟨(R u80 Z396 80),Z3866,Z7230,(R u80 Z396 80)⟩,⟨Z1342,Z4862,Z1342,Z1342⟩,⟨(R u44 Z2138 44),Z5457,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2970,Z6130,Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4210,Z7665,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1485 93),Z5127,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),(R Z5571 u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3070 64),Z6430,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3455,Z6723,(R u65 Z70 65)⟩,⟨Z1042,(R Z4551 u127 127),Z1042,Z1042⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5274,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2574,Z5744,Z2574,Z2574⟩⟩,⟨⟨Z297,Z3696,Z7014,Z297⟩,⟨Z1195,Z4799,Z1195,Z1195⟩,⟨Z1974,(R (R Z5370 u20 20) u84 84),Z1974,Z1974⟩,⟨(R (R Z2808 u39 39) u56 56),Z5986,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z466,(R (R Z3911 u20 20) u84 84),Z7341,Z466⟩,⟨Z1369,Z4892,Z1369,Z1369⟩,⟨(R Z2188 u108 108),Z5479,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2991,Z6192,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4277 u20 20) u84 84),Z7803,(R u80 Z710 80)⟩,⟨(R u29 Z1501 29),Z5155,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),Z5602,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6474,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3500,Z6798,(R u65 Z128 65)⟩,⟨Z1111,(R Z4671 u127 127),Z1111,Z1111⟩,⟨(R u44 Z1836 44),Z5304,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2616 113),(R Z5787 u127 127),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3763,Z7083,(R u103 Z344 103)⟩,⟨(R u120 Z1231 120),Z4821,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2043,(R (R Z5400 u20 20) u84 84),Z2043,Z2043⟩,⟨(R u120 Z2876 120),Z6030,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u76 Z501 76),Z4010,Z7510,(R u76 Z501 76)⟩,⟨Z1404,(R (R Z5073 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u44 Z2250 44),Z5510,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3023,Z6254,Z3023,Z3023⟩⟩,⟨⟨(R u80 Z806 80),Z4334,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1533 93),(R Z5182 u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,Z5645,Z2435,Z2435⟩,⟨(R u64 Z3271 64),Z6520,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,Z6616,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4415,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),Z5216,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),Z5693,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3581,Z6893,(R u1 Z206 1)⟩,⟨Z1143,Z4758,Z1143,Z1143⟩,⟨(R u109 Z1917 109),(R (R Z5333 u20 20) u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2734,(R Z5846 u127 127),Z2734,Z2734⟩⟩,⟨⟨Z382,Z3823,Z7146,Z382⟩,⟨Z1315,Z4847,Z1315,Z1315⟩,⟨(R u120 Z2072 120),Z5432,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2946,Z6086,Z2946,Z2946⟩⟩,⟨⟨Z554,Z4142,Z7609,Z554⟩,⟨(R u76 Z1449 76),(R Z5101 u127 127),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2318 109),Z5542,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3057 64),Z6382,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3412,Z6681,(R u1 Z42 1)⟩,⟨Z954,Z4515,Z954,Z954⟩,⟨Z1735,Z5245,Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z5722,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z267,Z3637,Z6971,Z267⟩,⟨Z1170,(R (R Z4784 u20 20) u84 84),Z1170,Z1170⟩,⟨Z1956,(R (R Z5353 u20 20) u84 84),Z1956,Z1956⟩,⟨(R u120 Z2773 120),Z5954,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z402,Z3876,Z7249,Z402⟩,⟨Z1349,Z4870,Z1349,Z1349⟩,⟨(R u44 Z2152 44),Z5462,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2976,Z6146,Z2976,Z2976⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4235,Z7693,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),(R Z5137 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),(R Z5576 u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3082,Z6438,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3462,Z6735,(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),Z4571,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u99 Z1800 99),Z5282,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u49 Z2579 49),(R Z5751 u127 127),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z302,Z3725,Z7041,Z302⟩,⟨Z1199,Z4804,Z1199,Z1199⟩,⟨(R u103 (R u99 Z2008 99) 103),(R (R Z5375 u20 20) u84 84),(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z5998,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z3985 u20 20) u84 84),Z7375,(R Z481 u12 12)⟩,⟨Z1381,(R Z4897 u127 127),Z1381,Z1381⟩,⟨(R u44 Z2199 44),Z5492,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2996,Z6204,Z2996,Z2996⟩⟩,⟨⟨Z714,(R (R Z4302 u20 20) u84 84),Z7840,Z714⟩,⟨(R u29 Z1505 29),Z5160,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,(R Z5607 u127 127),Z2382,Z2382⟩,⟨Z3183,Z6482,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z148,Z3506,Z6821,Z148⟩,⟨Z1118,Z4699,Z1118,Z1118⟩,⟨(R u99 Z1847 99),(R Z5311 u127 127),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R Z2650 u20 20) u56 56),Z5799,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨Z353,Z3773,Z7096,Z353⟩,⟨(R u120 Z1243 120),Z4826,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R Z2052 u39 39),(R (R Z5405 u20 20) u84 84),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u120 Z2885 120),Z6046,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z525,Z4025,Z7527,Z525⟩,⟨Z1409,(R (R Z5078 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u44 Z2259 44),Z5516,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3033,Z6270,Z3033,Z3033⟩⟩,⟨⟨(R u80 Z811 80),Z4351,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1553,Z5190,Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R Z5652 u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3280 64),Z6540,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36558 ok36558)
