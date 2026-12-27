import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s37366 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204310388959) (lf 1130537662861443182) (lf 57349)) (node (lf 11745468587) (lf 138549404860456) (lf 13288276038) (lf 11745468587)) (node (lf 57729259987013) (lf 136355548954736) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 954873077803106376) (lf 15906709733) (lf 15906709733))) (node (node (lf 1122313) (lf 3375425) (lf 8707908112678497615880) (lf 1122313)) (node (lf 16308953267) (lf 1135012667535679552) (lf 16308953267) (lf 16308953267)) (node (lf 61028197523471) (lf 1116979577060179998) (lf 61028197523471) (lf 61028197523471)) (node (lf 1941613) (lf 1130533257969762312) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645083369476) (lf 3285391) (lf 107761669537806) (lf 10182981059645083369476)) (node (lf 66524816023607) (lf 10469310492) (lf 66524816023607) (lf 66524816023607)) (node (lf 118211661586583) (lf 1117009263874179112) (lf 118211661586583) (lf 118211661586583)) (node (lf 132506990739664) (lf 1130533258775068692) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 15033680028) (lf 14362632278) (lf 1062939679261392932) (lf 15033680028)) (node (lf 4362592303) (lf 123156980039726) (lf 4362592303) (lf 4362592303)) (node (lf 16980353181) (lf 9298113871936450363438) (lf 16980353181) (lf 16980353181)) (node (lf 136905775440055) (lf 1130534360702631992) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 1597579) (lf 3514795) (lf 6051171642093026263048) (lf 1597579)) (node (lf 130303739076749) (lf 1116987276527599660) (lf 134154378182736) (lf 130303739076749)) (node (lf 57729796874249) (lf 8264952078723155656732) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986864231) (lf 1080981565829988430) (lf 7986864231) (lf 7986864231))) (node (node (lf 1946263563) (lf 3359055) (lf 7674521151578461880332) (lf 1946263563)) (node (lf 134702322573461) (lf 117658683621454) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396716473473078771784) (lf 963864884028997672) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104396091565) (lf 85221547114508) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832447049751) (lf 3391869) (lf 135249460641806) (lf 47832447049751)) (node (lf 136352328261812) (lf 94568603549726) (lf 136352328261812) (lf 136352328261812)) (node (lf 53332287332425) (lf 9371729710346070769708) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329300533) (lf 1071941933532561430) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 88255274414891845003001860) (lf 16912449603) (lf 11140792358) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 109963377180726) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 9298059832039456702516) (lf 14967038111) (lf 14967038111)) (node (lf 66528440393833) (lf 1130534361507938372) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 90169080578056) (lf 10000343173)) (node (lf 131403384971407) (lf 1135002771931029550) (lf 135255768875116) (lf 131403384971407)) (node (lf 1044949476249731208) (lf 9372026939125384740892) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9076870068535266164902) (lf 8855446079352376918102) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911371) (lf 3277145) (lf 891789697939456012) (lf 96217938911371)) (node (lf 31339772698647) (lf 1080980471888609364) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 954862082686615592) (lf 1744981) (lf 1744981)) (node (lf 110620845065368920025317422) (lf 1130494775464869902) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 963870386419851398) (lf 13087506460) (lf 91269531746326) (lf 963870386419851398)) (node (lf 1564843) (lf 12080021544) (lf 1564843) (lf 1564843)) (node (lf 104576584825608356753915930) (lf 1008900880974069804) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641205941) (lf 1107975678689460260) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88859811120685952352403462) (lf 774708756708950046) (lf 8781587028970692018232) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 138551351017536) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 9371810780636921724982) (lf 942183) (lf 942183)) (node (lf 136905775456441) (lf 13288824902) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 7674728314962298044424) (lf 2617368583)) (node (lf 925743) (lf 954863182198366262) (lf 925743) (lf 925743)) (node (lf 15906611397) (lf 8264925058224903012382) (lf 15906611397) (lf 15906611397)) (node (lf 136905372803301) (lf 1130485978969063432) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 663565) (lf 3195235) (lf 9076473702282449567758) (lf 663565)) (node (lf 135802102669463) (lf 1135030259721961539) (lf 135802102669463) (lf 135802102669463)) (node (lf 990909030104334484) (lf 1116998268757737512) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7584211053) (lf 10403037198) (lf 7584211053) (lf 7584211053))) (node (node (lf 10551816850382935736334) (lf 12215148598) (lf 130851950936086) (lf 10551816850382935736334)) (node (lf 8389107765) (lf 109962706092076) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 864786791201767470) (lf 1810525) (lf 1810525)) (node (lf 69826975260759) (lf 1071947981182058534) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7046766631) (lf 1134993975838007326) (lf 108864805060676) (lf 7046766631)) (node (lf 56630687948871) (lf 17046683726) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925283) (lf 9298059838636526469184) (lf 1925283) (lf 1925283)) (node (lf 14020088513050675347548) (lf 138005084799064) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1148555359906676926) (lf 1130538762775740532) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 878297596391964716) (lf 134153707094086) (lf 15772016811)) (node (lf 44535120453641) (lf 139654620758136) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 1144024264971239496) (lf 16443613413) (lf 16443613413))) (node (node (lf 109960357789828) (lf 3547567) (lf 129751499767816) (lf 109960357789828)) (node (lf 31339638464533) (lf 109956397858883) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929432590) (lf 9150548917749667250206) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930605) (lf 1130538755527983112) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339626117) (lf 3277173) (lf 9076689875064563744782) (lf 99516339626117)) (node (lf 66524279119913) (lf 100066027552796) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108007568553951430) (lf 1117010363385823272) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662547) (lf 16845537300) (lf 16443662547) (lf 16443662547))) (node (node (lf 1335331) (lf 15033720928) (lf 129753378816036) (lf 1335331)) (node (lf 4228309023) (lf 139649654702126) (lf 4228309023) (lf 4228309023)) (node (lf 8523620447) (lf 9372026949020989390894) (lf 8523620447) (lf 8523620447)) (node (lf 135805995245751) (lf 16845832248) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1089541) (lf 3211529) (lf 639585919782993928) (lf 1089541)) (node (lf 1062952877763674252) (lf 1144008871808360492) (lf 15838576728) (lf 1062952877763674252)) (node (lf 128107132035271) (lf 8264961085922410414108) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 1135039055815114830) (lf 7986798631) (lf 7986798631))) (node (node (lf 10537246859) (lf 3293523) (lf 738667310608580620) (lf 10537246859)) (node (lf 101716973625493) (lf 131954482479182) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353737) (lf 1135001672419213352) (lf 132506252353737) (lf 132506252353737)) (node (lf 15906676909) (lf 1130533258238197772) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777044238822162438) (lf 3506557) (lf 7674674278363839266836) (lf 10256777044238822162438)) (node (lf 516147) (lf 105563719991326) (lf 516147) (lf 516147)) (node (lf 103972048137830297584173128) (lf 7896026213243641315372) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 112434528969722038816768052) (lf 10403102742) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 125905692565637) (lf 17047249022) (lf 130853024677926) (lf 125905692565637)) (node (lf 1581121) (lf 123157516910646) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 8265096207105371308084) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440295481) (lf 16845930564) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 11074117765) (lf 3440927) (lf 8560036922513145774088) (lf 11074117765)) (node (lf 1071961176664260774) (lf 900818892459933748) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1663115) (lf 819741997224230942) (lf 1663115) (lf 1663115)) (node (lf 66528037642313) (lf 9298276023513268551766) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95667109314694) (lf 3473755) (lf 114358605185036) (lf 95667109314694)) (node (lf 65424633159703) (lf 1135023665269669972) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610133) (lf 100060793061416) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192058031) (lf 1130512367651176462) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302683) (lf 1335336) (lf 101165136543766) (lf 1302683)) (node (lf 1466523) (lf 639016) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 9298113870836938735660) (lf 2056413) (lf 2056413)) (node (lf 139104664330421) (lf 1130504672680280102) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 127005875298439) (lf 878297595452440606) (lf 1044936275599753272) (lf 127005875298439)) (node (lf 11953868501719538221060) (lf 117661166649416) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 106994141370981130044981282) (lf 954863182198456374) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905708437688) (lf 138002668650576) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 107761266884616) (lf 4765048839)) (node (lf 532525) (lf 1135007169977540662) (lf 532525) (lf 532525)) (node (lf 1062970472298791108) (lf 7896017198347805163550) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 9150666052579048063176) (lf 1130494775062216712) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5570224147) (lf 3178857) (lf 90169483231246) (lf 5570224147)) (node (lf 135801968320663) (lf 1117024662070427760) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 954873077803057192) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7584194665) (lf 738675560972320788) (lf 7584194665) (lf 7584194665))) (node (node (lf 86441664369572064459407374) (lf 12886237248) (lf 747687704002871332) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 123156845821996) (lf 12953559221) (lf 12953559221)) (node (lf 8389369941) (lf 9150449847353957941294) (lf 8389369941) (lf 8389369941)) (node (lf 69826975031351) (lf 1130538757541249062) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3825541157) (lf 107213926793256) (lf 1062957271447437380) (lf 3825541157)) (node (lf 127008023060679) (lf 136353669906516) (lf 127008023060679) (lf 127008023060679)) (node (lf 8929278100447367282850) (lf 1116998268757852224) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 114852565098911132447113276) (lf 1007704) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 5239505895649074839560) (lf 1335429)) (node (lf 7315234853) (lf 900827139401121836) (lf 1098992666073038928) (lf 7315234853)) (node (lf 48933703852101) (lf 864776894657396764) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547813) (lf 8855401035659521736776) (lf 16443547813) (lf 16443547813))) (node (node (lf 13422895236) (lf 3260741) (lf 5534662810227242549260) (lf 13422895236)) (node (lf 93089501971846011145191444) (lf 1080973869248479299) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436465225) (lf 9372062969021915398174) (lf 5436465225) (lf 5436465225)) (node (lf 132507057873069) (lf 698139315498287116) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 810733704834072708) (lf 3309943) (lf 1044913185855569934) (lf 810733704834072708)) (node (lf 106115288719541) (lf 116558702215196) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553853078) (lf 1117024657037197352) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16309182643) (lf 1130504671606538262) (lf 16309182643) (lf 16309182643))) (node (node (lf 417827) (lf 16107462768) (lf 8560118003799113007142) (lf 417827)) (node (lf 8523341855) (lf 12080234548) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 8264961099116549947444) (lf 6376054815) (lf 6376054815)) (node (lf 135805189939383) (lf 107758045659163) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 6789077433839769534472) (lf 4630585349)) (node (lf 3154468903) (lf 864786790463569966) (lf 16509747288) (lf 3154468903)) (node (lf 114912455598217) (lf 1080949679992717340) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 9150548947436481200212) (lf 15638257863) (lf 15638257863))) (node (node (lf 11610988677) (lf 3539285) (lf 7674674273965792755724) (lf 11610988677)) (node (lf 134702322458773) (lf 138546787237955) (lf 134702322458773) (lf 134702322458773)) (node (lf 102158438002440724053245970) (lf 900815587817930792) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69826572574823) (lf 1130538755796418572) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 118209782145171) (lf 3408255) (lf 1098959680724205588) (lf 118209782145171)) (node (lf 417835) (lf 117658348077086) (lf 417835) (lf 417835)) (node (lf 12691900407449987498056) (lf 864785691690139692) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905641320629) (lf 828752501791981604) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1026919682161262724) (lf 107212853329948) (lf 9002893914660080746552) (lf 1026919682161262724)) (node (lf 106115624304824) (lf 139650191573046) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585320401323098192) (lf 9150548929844295155764) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 66528305946681) (lf 1044943975603830854) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 7305739390291907379208) (lf 13221798021)) (node (lf 8781505959233624260750) (lf 963869287243235380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906463941) (lf 1134993975837786142) (lf 15906463941) (lf 15906463941)) (node (lf 108807751488355205487820840) (lf 138004682096667) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1006739465) (lf 3375457) (lf 9395961868) (lf 1006739465)) (node (lf 93696104703966975552176150) (lf 1080981565829988419) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632852) (lf 1116992771199516712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788374758) (lf 137998239465486) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10478020865789331144716) (lf 11543273516) (lf 936831191771381782) (lf 10478020865789331144716)) (node (lf 2056347) (lf 16107044904) (lf 2056347) (lf 2056347)) (node (lf 2056415) (lf 9371909854331165917228) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618382004) (lf 1130512369261789222) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1035927981061849222) (lf 900827138461597726) (lf 129754720993336) (lf 1035927981061849222)) (node (lf 14295834821) (lf 138551887888456) (lf 14295834821) (lf 14295834821)) (node (lf 1876163) (lf 9150548930943806783542) (lf 1876163) (lf 1876163)) (node (lf 2056315) (lf 1130534362313244752) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355786375) (lf 3178809) (lf 108860778528776) (lf 13355786375)) (node (lf 7583834153) (lf 105558351306816) (lf 7583834153) (lf 7583834153)) (node (lf 1062970471896088716) (lf 8855301933377975222302) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1117024664621465800) (lf 891797947497889800) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 12013723795) (lf 3309929) (lf 7231952417295469838350) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1144046255204073539) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426915254295) (lf 1135017065582231592) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107217) (lf 1130504671472320532) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12819095695) (lf 13422362691) (lf 7231952429390097743908) (lf 12819095695)) (node (lf 12685058221) (lf 139649520484396) (lf 12685058221) (lf 12685058221)) (node (lf 1843421) (lf 9371846805035894243374) (lf 1843421) (lf 1843421)) (node (lf 113039213249465437307715638) (lf 891813891691561016) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 57728185999397) (lf 107215269134376) (lf 129755526299716) (lf 57728185999397)) (node (lf 1035945575462789314) (lf 131955757547606) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258181) (lf 9298113881832055013440) (lf 7047258181) (lf 7047258181)) (node (lf 1139548160517701820) (lf 1099005862830047336) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 7674476113383164837896) (lf 1335431)) (node (lf 95119232770189) (lf 954857684640227372) (lf 9003056057440805912656) (lf 95119232770189)) (node (lf 48933166948361) (lf 1008892084880736284) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449944167) (lf 1080980466318344270) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 3211591) (lf 639588118806249484) (lf 11476787339)) (node (lf 101716973740181) (lf 1144024269602144328) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192777) (lf 864785690750451752) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091621) (lf 828747552983023628) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 954862087519248516) (lf 3506553) (lf 9530179598) (lf 954862087519248516)) (node (lf 105565532897460) (lf 136349911810076) (lf 105565532897460) (lf 105565532897460)) (node (lf 66526426882133) (lf 1144050653250650152) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727329415221) (lf 1130512368188047382) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1466531) (lf 16644333688) (lf 8560226090190170095654) (lf 1466531)) (node (lf 17114341567) (lf 136351522422836) (lf 17114341567) (lf 17114341567)) (node (lf 15101321431) (lf 9150449850652492824628) (lf 15101321431) (lf 15101321431)) (node (lf 9150697582724241866934) (lf 1130531062973005892) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 2483200005) (lf 3293463) (lf 6125057697579801018376) (lf 2483200005)) (node (lf 61026049810471) (lf 963865983540813870) (lf 134155988795496) (lf 61026049810471)) (node (lf 936859236700815496) (lf 9371900838335818137628) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911015) (lf 9298167936022699835476) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154370575) (lf 3490135) (lf 7305793435686459179020) (lf 3154370575)) (node (lf 9002839869819446395028) (lf 963886874261880899) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 1116988373152940072) (lf 16309215443) (lf 16309215443)) (node (lf 69826438324303) (lf 675618017685717006) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 819742003734659206) (lf 3539327) (lf 130851816718356) (lf 819742003734659206)) (node (lf 1548459) (lf 138549069316126) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 900814488709169196) (lf 761931) (lf 761931)) (node (lf 139104933028069) (lf 90170356072484) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88858040197222780681601030) (lf 1135014318951071772) (lf 9076689898154307928120) (lf 88858040197222780681601030)) (node (lf 680003) (lf 117660629778496) (lf 680003) (lf 680003)) (node (lf 843877) (lf 7379562420672666271798) (lf 843877) (lf 843877)) (node (lf 13872496543862660726840) (lf 1071965573368102982) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1543577607) (lf 3326245) (lf 9002839845076273135624) (lf 1543577607)) (node (lf 7583686701) (lf 1144013272338382900) (lf 7583686701) (lf 7583686701)) (node (lf 14027366541) (lf 7084333437505344225310) (lf 14027366541) (lf 14027366541)) (node (lf 108807751488355205353373736) (lf 1130481580922486792) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5435940873) (lf 3490145) (lf 6789077437138304417806) (lf 5435940873)) (node (lf 105015777091751) (lf 1135024764781297750) (lf 105015777091751) (lf 105015777091751)) (node (lf 134705007206597) (lf 105558351282216) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144045712696983726) (lf 1071941932995690510) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 85837127663780156267462668) (lf 13087653934) (lf 10067050518) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 95669054717996) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 819750794927980590) (lf 1728667) (lf 1728667)) (node (lf 2023543) (lf 137999850078246) (lf 2023543) (lf 2023543))) (node (node (lf 22542605918217) (lf 963857187447791646) (lf 135252279214136) (lf 22542605918217)) (node (lf 14295801989) (lf 15033172046) (lf 14295801989) (lf 14295801989)) (node (lf 1892547) (lf 900825483825446976) (lf 1892547) (lf 1892547)) (node (lf 2089211) (lf 127553751547992) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 114358336749576) (lf 11208417415)) (node (lf 12282405043) (lf 1008911876090257472) (lf 12282405043) (lf 12282405043)) (node (lf 44535523106831) (lf 9371846796239801221150) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726059) (lf 85221278679048) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 3309933) (lf 8560117990604973473806) (lf 1220629)) (node (lf 35737953558581) (lf 1144052854756982908) (lf 35737953558581) (lf 35737953558581)) (node (lf 103366625961301253300994070) (lf 136347495546920) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507124990184) (lf 85222083985428) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 15100797085) (lf 1597518) (lf 107763145932836) (lf 15100797085)) (node (lf 16980091053) (lf 109962840309806) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 1080959575597367342) (lf 16980353237) (lf 16980353237)) (node (lf 140204444672231) (lf 101165472350264) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 7046766601) (lf 117660831105064) (lf 9076734941847163109446) (lf 7046766601)) (node (lf 1035945575395639430) (lf 131956428636256) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 9150666030031676768320) (lf 7315693605) (lf 7315693605)) (node (lf 14093884496544902529086) (lf 1130534364192292972) (lf 14093884496544902529086) (lf 14093884496544902529086)))))) (node (node (node (node (node (lf 155653) (lf 1148555360443678942) (lf 1130538762373087342) (lf 155653)) (node (lf 11611234443) (lf 138551552344104) (lf 127556637229126) (lf 11611234443)) (node (lf 40136939708425) (lf 138554572243056) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 1080973869248528456) (lf 16443580645) (lf 16443580645))) (node (node (lf 4899282953) (lf 3408193) (lf 9076842994153359736840) (lf 4899282953)) (node (lf 16308920467) (lf 1135014321366990912) (lf 16308920467) (lf 16308920467)) (node (lf 100949364644900102929465414) (lf 1144001175227056158) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930667) (lf 1130534357481406472) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 99516339626131) (lf 3309935) (lf 7674737325460087685134) (lf 99516339626131)) (node (lf 66524279136297) (lf 94568469331996) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804116164759) (lf 1135023662652096552) (lf 135804116164759) (lf 135804116164759)) (node (lf 1990771) (lf 1130534358286712852) (lf 1990771) (lf 1990771))) (node (node (lf 123158188507292) (lf 14362001475) (lf 11006574628) (lf 123158188507292)) (node (lf 4362592287) (lf 131953073193006) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 8265105211006091182126) (lf 1826911) (lf 1826911)) (node (lf 136905775308983) (lf 1130537659237564472) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1335443) (lf 3547567) (lf 6124958618387998687240) (lf 1335443)) (node (lf 846771849111306380) (lf 1135001675037114412) (lf 135253889826896) (lf 846771849111306380)) (node (lf 57730333745161) (lf 8855247889082935050268) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927751) (lf 1135024762163740750) (lf 7449927751) (lf 7449927751))) (node (node (lf 1946263557) (lf 3408207) (lf 675616915825278988) (lf 1946263557)) (node (lf 103916265447589) (lf 117653516173379) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206729) (lf 1008900880973791272) (lf 15101206729) (lf 15101206729)) (node (lf 16175177901) (lf 1044920335097200652) (lf 16175177901) (lf 16175177901))) (node (node (lf 47832446984199) (lf 3416479) (lf 6789077440436839301140) (lf 47832446984199)) (node (lf 516157) (lf 95668115193886) (lf 516157) (lf 516157)) (node (lf 66526963769429) (lf 7379508371979579588652) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727329169461) (lf 1098963531296833558) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88255274414894044026257412) (lf 16913031292) (lf 8707908129171172032550) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 12214452278) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 954862082686828596) (lf 17114587295) (lf 17114587295)) (node (lf 66528440393817) (lf 1130537660042870852) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 6789149491433807593480) (lf 11074084997)) (node (lf 131403384938639) (lf 1135014320159031342) (lf 134156391448686) (lf 131403384938639)) (node (lf 1663051) (lf 9298275991627431346204) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 9150593984532266614870) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 3359067) (lf 9076689873965052117004) (lf 96217938911367)) (node (lf 65424767508519) (lf 1117009266760155220) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133264076821) (lf 1116991671687872552) (lf 51133264076821) (lf 51133264076821)) (node (lf 140203907735787) (lf 828747553117241358) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 237595) (lf 10940039198) (lf 7305739397988488773654) (lf 237595)) (node (lf 1564827) (lf 12214255656) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 1080958476085739564) (lf 1827037) (lf 1827037)) (node (lf 136905641074869) (lf 11007123492) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 100617059360903) (lf 774706001822973982) (lf 9002947957855609290808) (lf 100617059360903)) (node (lf 1613893) (lf 139650862661696) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 7896107283534492270646) (lf 843843) (lf 843843)) (node (lf 136905641238713) (lf 13288562758) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4764852231) (lf 3326247) (lf 882780299661443080) (lf 4764852231)) (node (lf 4362444841) (lf 963870386754863158) (lf 4362444841) (lf 4362444841)) (node (lf 14832672909) (lf 8855220868584682405918) (lf 14832672909) (lf 14832672909)) (node (lf 132506789388489) (lf 738675560167014408) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 663561) (lf 3228003) (lf 82472901722126) (lf 663561)) (node (lf 135801968418983) (lf 1144037461594194016) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653364884) (lf 1135012667535654952) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856913489) (lf 16845488142) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10551960965571011592206) (lf 12214362166) (lf 134150485868566) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 11543363628) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 7822284274044454305838) (lf 6510321749) (lf 6510321749)) (node (lf 69826975260727) (lf 1130534359494672422) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 31338833174537) (lf 1135014319085289502) (lf 936856480538820676) (lf 31338833174537)) (node (lf 47834057990151) (lf 117661971955796) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990851) (lf 9371846814931498893376) (lf 1990851) (lf 1990851)) (node (lf 14020088513050675347516) (lf 138005219033176) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1106053) (lf 9408965512754617893054) (lf 16846323828) (lf 1106053)) (node (lf 8633859947400709554314) (lf 819749701120606252) (lf 135253218738246) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 139654889193596) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 7896161336625625464904) (lf 15906676933) (lf 15906676933))) (node (node (lf 109960357789828) (lf 3178821) (lf 130851011411976) (lf 109960357789828)) (node (lf 64325255864357) (lf 109964249645128) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644899552838074382) (lf 9298122870339612098590) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429734148749317144620) (lf 10402988040) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 117108525670533) (lf 3342709) (lf 108861181181966) (lf 117108525670533)) (node (lf 66524816023593) (lf 105563585773596) (lf 66524816023593) (lf 66524816023593)) (node (lf 999917328870719638) (lf 1080987063388209192) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443662515) (lf 738675561106538518) (lf 16443662515) (lf 16443662515))) (node (node (lf 303139) (lf 15033172035) (lf 130852890460196) (lf 303139)) (node (lf 8523341879) (lf 100067638165556) (lf 8523341879) (lf 8523341879)) (node (lf 6510338079) (lf 9372062977818008420398) (lf 6510338079) (lf 6510338079)) (node (lf 140204310323415) (lf 891820488761327684) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 872488965) (lf 3260681) (lf 8559928836122088685576) (lf 872488965)) (node (lf 8707709974640019669132) (lf 1144021519279570988) (lf 15972810840) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 9150404801462079504412) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 1144046255204073550) (lf 6912794663) (lf 6912794663))) (node (node (lf 11610988683) (lf 3375445) (lf 90169349013516) (lf 11610988683)) (node (lf 134702591025317) (lf 136347495546947) (lf 134702591025317) (lf 134702591025317)) (node (lf 131956429430984) (lf 1144008871808172072) (lf 131956429430984) (lf 131956429430984)) (node (lf 16980484269) (lf 1071941932861472780) (lf 16980484269) (lf 16980484269))) (node (node (lf 84023517546408279781031942) (lf 3539325) (lf 9076626827968315326484) (lf 84023517546408279781031942)) (node (lf 516139) (lf 109961766567966) (lf 516139) (lf 516139)) (node (lf 12691792317210438565960) (lf 9297978762848117375020) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 112434676557187076642734132) (lf 16845553686) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 810742502000967812) (lf 107212853018652) (lf 134151559610406) (lf 810742502000967812)) (node (lf 1441187619047702584) (lf 131953610063926) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348696) (lf 8855392017465150701620) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528440164409) (lf 1130517868967493702) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 13221601413) (lf 3473695) (lf 8707610875103090622472) (lf 13221601413)) (node (lf 1071952929991475342) (lf 107214463942708) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027415749) (lf 864777994169024542) (lf 14027415749) (lf 14027415749)) (node (lf 66528037642281) (lf 9298276029010826690656) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 95668115988618) (lf 3490139) (lf 1044912086343942156) (lf 95668115988618)) (node (lf 93694038668630720082395158) (lf 1135023662652096579) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 963870381587218472) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735727) (lf 936833944174329870) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1269907) (lf 548904) (lf 107762206408726) (lf 1269907)) (node (lf 2056371) (lf 14227767336) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 9371900847131911159852) (lf 1810587) (lf 1810587)) (node (lf 134705544077493) (lf 882796796832153638) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 819750800901554310) (lf 819744752982736926) (lf 1098979471933505592) (lf 819750800901554310)) (node (lf 11953940559313576148996) (lf 123158724870216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892581) (lf 1008906378532208694) (lf 1892581) (lf 1892581)) (node (lf 1121531563521933496) (lf 1044949473161969744) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 7674737322161552801800) (lf 9597689991)) (node (lf 7583834157) (lf 1144014371850010678) (lf 7583834157) (lf 7583834157)) (node (lf 990906280788394124) (lf 7896026205547059920926) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1117024664621465828) (lf 1130504670667014152) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10134659219) (lf 3211625) (lf 6789149494732342476814) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1135039058432458864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 963880277192015912) (lf 1761367) (lf 1761367)) (node (lf 7584194641) (lf 747682760227078164) (lf 7584194641) (lf 7584194641))) (node (node (lf 10671546511) (lf 12885450816) (lf 8560036937906308562980) (lf 10671546511)) (node (lf 12953559213) (lf 131952938975276) (lf 12953559213) (lf 12953559213)) (node (lf 6241820701) (lf 9298023799943902789678) (lf 6241820701) (lf 6241820701)) (node (lf 65427854778423) (lf 16845684774) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 2751766537) (lf 95668450738216) (lf 13154058308) (lf 2751766537)) (node (lf 118210990497927) (lf 138552693194836) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876069) (lf 1135012667535769664) (lf 1876069) (lf 1876069)) (node (lf 1139548161054703836) (lf 2056280) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1597573) (lf 3260675) (lf 6051162634893771505672) (lf 1597573)) (node (lf 7315234829) (lf 94568939372588) (lf 1107999865461997648) (lf 7315234829)) (node (lf 57729796874309) (lf 900805692213231644) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 9150548940839411433544) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3293509) (lf 6789041407241773760524) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 1080973874818842696) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192783) (lf 783720896249823272) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484331) (lf 698140415009931276) (lf 16980484331) (lf 16980484331))) (node (node (lf 954848892909928580) (lf 3342711) (lf 1062927584633487374) (lf 954848892909928580)) (node (lf 136901614297269) (lf 117658213859356) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076798001593970114710) (lf 1135039055815114792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 882790749182656534) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1351843) (lf 16107044931) (lf 101166210285606) (lf 1351843)) (node (lf 12953575607) (lf 116560312827956) (lf 12953575607) (lf 12953575607)) (node (lf 8523604047) (lf 7379562419573154644020) (lf 8523604047) (lf 8523604047)) (node (lf 9372063017957968363734) (lf 107762542116932) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 1409392645) (lf 3162391) (lf 8559964864919107715080) (lf 1409392645)) (node (lf 3154436111) (lf 900827139535339566) (lf 9003074085033454960744) (lf 3154436111)) (node (lf 128106595131529) (lf 1116978477548552220) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 9298122900026426048596) (lf 15638257831) (lf 15638257831))) (node (node (lf 11611119757) (lf 3359063) (lf 828739303156154380) (lf 11611119757)) (node (lf 6936804533563976614036) (lf 138551552344142) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 95662746484776) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574799) (lf 10403020812) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 100615985488007) (lf 3441023) (lf 9932832788) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 123155906297886) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12691900407449987481672) (lf 7822284272944942678060) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 139104664576213) (lf 882795697320525860) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8412526040113556504708) (lf 954870333855924252) (lf 107764488110136) (lf 8412526040113556504708)) (node (lf 565315) (lf 109964048269376) (lf 565315) (lf 565315)) (node (lf 15101321425) (lf 9150593965840568942644) (lf 15101321425) (lf 15101321425)) (node (lf 66527500640313) (lf 1130531063107223622) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 7231862348606289805445) (lf 3195173) (lf 7674674271766769500168) (lf 7231862348606289805445)) (node (lf 3154485289) (lf 963869282075697204) (lf 3154485289) (lf 3154485289)) (node (lf 13624713357) (lf 1144001175226744862) (lf 13624713357) (lf 13624713357)) (node (lf 108807456308923179341512744) (lf 698134917183275016) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 122893) (lf 3408225) (lf 127552744914956) (lf 122893)) (node (lf 93696104730989123407757334) (lf 1080981571400237142) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726246480931749908) (lf 1135007169977434152) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1080995317913796782) (lf 1044920335231418382) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10478164980977407000588) (lf 13087637548) (lf 9076734915458884042774) (lf 10478164980977407000588)) (node (lf 9224227824150015983770) (lf 16643981352) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826971) (lf 9372026947921477763116) (lf 1826971) (lf 1826971)) (node (lf 9150688575524852891828) (lf 936839992360697894) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8486322024707295297670) (lf 86866653634590) (lf 130854232637496) (lf 8486322024707295297670)) (node (lf 15369576645) (lf 139651399532616) (lf 15369576645) (lf 15369576645)) (node (lf 1876131) (lf 9150593966940080570422) (lf 1876131) (lf 1876131)) (node (lf 1024123) (lf 1130537660848177232) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10134610055) (lf 3211577) (lf 936823495189987336) (lf 10134610055)) (node (lf 925737) (lf 107215269249088) (lf 925737) (lf 925737)) (node (lf 1062970472298741900) (lf 900806792127774750) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1117024664621449416) (lf 1130512367248523272) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 14161207443) (lf 3195245) (lf 7305739393590442262542) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1135043453861691459) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003799) (lf 1144024264971190312) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507192074449) (lf 882790749048438804) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14966579343) (lf 13423370312) (lf 828752497295687716) (lf 14966579343)) (node (lf 12685058205) (lf 98967723868206) (lf 12685058205) (lf 12685058205)) (node (lf 16980386013) (lf 954858784151945262) (lf 16980386013) (lf 16980386013)) (node (lf 140204444672243) (lf 1130512370469748792) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 57727112224777) (lf 109962102112296) (lf 134153572876356) (lf 57727112224777)) (node (lf 963880284776317062) (lf 136353804124246) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047258149) (lf 9150548936441364922432) (lf 7047258149) (lf 7047258149)) (node (lf 9335178535360133824700) (lf 1130537662458789992) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 630578720528236552) (lf 1597575)) (node (lf 130303739125925) (lf 963864889196724268) (lf 127557308317776) (lf 130303739125925)) (node (lf 57729259970569) (lf 1080949679992406044) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 1135023662652096590) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624270987) (lf 3260743) (lf 78074720927756) (lf 13624270987)) (node (lf 134702591025331) (lf 116559171977294) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510223433) (lf 900814488306286632) (lf 6510223433) (lf 6510223433)) (node (lf 16175177957) (lf 882790748511567884) (lf 16175177957) (lf 16175177957))) (node (node (lf 1237015) (lf 3187075) (lf 9003056021156922195982) (lf 1237015)) (node (lf 1116998273120780468) (lf 138548935098396) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332287348809) (lf 7084333445201925619756) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727597867093) (lf 137998776336406) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1351717) (lf 16643981379) (lf 114360350015526) (lf 1351717)) (node (lf 12819292335) (lf 138550545711156) (lf 12819292335) (lf 12819292335)) (node (lf 17114603743) (lf 9298023803242437673012) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957162926262) (lf 1062957274601717828) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 4630683653) (lf 3375389) (lf 6789140484234552836104) (lf 4630683653)) (node (lf 61026049777679) (lf 1008901980485607470) (lf 135255500439656) (lf 61026049777679)) (node (lf 8560226109437932765320) (lf 9150548916650155622428) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781959) (lf 9298239993616737894484) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301854223) (lf 3539287) (lf 882782498684698636) (lf 5301854223)) (node (lf 9002857884217955877012) (lf 1008922877850550356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 1135002771930857512) (lf 14430134419) (lf 14430134419)) (node (lf 69826438324271) (lf 1130485979371716622) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 963857191810515078) (lf 1335363) (lf 134150351650836) (lf 963857191810515078)) (node (lf 1548443) (lf 139648580960286) (lf 1548443) (lf 1548443)) (node (lf 761883) (lf 8855337969871575646252) (lf 761883) (lf 761883)) (node (lf 139104933028053) (lf 1044925283906158628) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88859811120685952419553314) (lf 1144000075715338268) (lf 108863999754296) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 123158187999296) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 7896071254737473241142) (lf 942181) (lf 942181)) (node (lf 13872496542763149099064) (lf 1130534361642156102) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 9076626821371245559816) (lf 2617319431)) (node (lf 385065) (lf 900819991971561526) (lf 385065) (lf 385065)) (node (lf 15906611409) (lf 7379481342685233922078) (lf 15906611409) (lf 15906611409)) (node (lf 136905372803303) (lf 698139315229851656) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 663567) (lf 3514795) (lf 7305586271203111387150) (lf 663567)) (node (lf 135802505339063) (lf 1135024762163740739) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510330671253) (lf 954868679756480552) (lf 121510330671253) (lf 121510330671253)) (node (lf 1974385) (lf 1130534357884059662) (lf 1974385) (lf 1974385))) (node (node (lf 10537312397) (lf 12080930868) (lf 8707908120375079010326) (lf 10537312397)) (node (lf 8389140541) (lf 98967589650476) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 7896026214343152943150) (lf 2056395) (lf 2056395)) (node (lf 69827109511255) (lf 1044926383417786406) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 57727112241189) (lf 963877533244899358) (lf 7674737355146901635140) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 16107044942) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 7822320312737077985344) (lf 1892515) (lf 1892515)) (node (lf 2056435) (lf 138004279394392) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 1044909887320686600) (lf 13355901063)) (node (lf 12148170899) (lf 1080969474624847936) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806735) (lf 963857187447881758) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 137997836812296) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190509587) (lf 3342701) (lf 9002839848374808018958) (lf 46731190509587)) (node (lf 31339772813353) (lf 1144052852273938499) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038939215151126) (lf 138546787237928) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367919587536) (lf 137998642118676) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15101075615) (lf 14228414548) (lf 108862657576996) (lf 15101075615)) (node (lf 16980091037) (lf 11677581358) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 1116988373153202222) (lf 14832803997) (lf 14832803997)) (node (lf 140204444672215) (lf 138001058037816) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 57728185999369) (lf 123158389325864) (lf 114362497499206) (lf 57728185999369)) (node (lf 1646665) (lf 136354475212896) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 9298239982621621616704) (lf 7852564549) (lf 7852564549)) (node (lf 14093884496544902398014) (lf 1130537662727225452) (lf 14093884496544902398014) (lf 14093884496544902398014)))))) (node (node (node (node (node (lf 548871) (lf 1148555360443678910) (lf 15973179502) (lf 548871)) (node (lf 15772000427) (lf 139651063988264) (lf 129755660517446) (lf 15772000427)) (node (lf 48933703852103) (lf 139654083887216) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241477) (lf 1117002666804363336) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740205152082650513412) (lf 3506497) (lf 127552476479496) (lf 9740205152082650513412)) (node (lf 8929043885775664726162) (lf 1144019866924638272) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100948774286038799349235726) (lf 8265105202209998159902) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792478765) (lf 1130537656016338952) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117108525670547) (lf 3482023) (lf 891790797451083790) (lf 117108525670547)) (node (lf 35737953542185) (lf 95667980976156) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804653068487) (lf 1144030862041055272) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913395) (lf 1130537656821645332) (lf 7986913395) (lf 7986913395))) (node (node (lf 15033958558) (lf 14362894422) (lf 8707908128071660404772) (lf 15033958558)) (node (lf 8523358271) (lf 136351119769646) (lf 8523358271) (lf 8523358271)) (node (lf 6510338135) (lf 9298122879135705120814) (lf 6510338135) (lf 6510338135)) (node (lf 140204310421719) (lf 1130538758749208632) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1597587) (lf 3383707) (lf 6789041405042750504968) (lf 1597587)) (node (lf 1062952877763674276) (lf 1135014320024813612) (lf 1062977062656868440) (lf 1062952877763674276)) (node (lf 128106595147973) (lf 9297969746852769595420) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 1144037459110920270) (lf 7449927719) (lf 7449927719))) (node (node (lf 3020136461) (lf 3457359) (lf 9076473701182937939980) (lf 3020136461)) (node (lf 103916265447573) (lf 117660831105102) (lf 103916265447573) (lf 103916265447573)) (node (lf 16174948553) (lf 1080958476085461032) (lf 16174948553) (lf 16174948553)) (node (lf 16980484325) (lf 1130531059214909452) (lf 16980484325) (lf 16980484325))) (node (node (lf 10256632915856606773254) (lf 3441021) (lf 6789140490831622602772) (lf 10256632915856606773254)) (node (lf 499739) (lf 98966650126366) (lf 499739) (lf 499739)) (node (lf 66526426865737) (lf 810742496161595436) (lf 66526426865737) (lf 66526426865737)) (node (lf 112434676557187077582389300) (lf 1130537656955863062) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 99517413499013) (lf 17046986878) (lf 127554489745446) (lf 99517413499013)) (node (lf 17114325151) (lf 116560447045686) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 1008905279020580916) (lf 1843297) (lf 1843297)) (node (lf 66528440393785) (lf 1130538759554515012) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 7674593206973476683784) (lf 13221568645)) (node (lf 131404458745999) (lf 819754092724666420) (lf 135256305746036) (lf 131404458745999)) (node (lf 7181295691) (lf 774706000279437342) (lf 7181295691) (lf 7181295691)) (node (lf 66527500738633) (lf 9371954913417183887446) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 783713206178758790) (lf 3391835) (lf 108861046964236) (lf 783713206178758790)) (node (lf 65424767508503) (lf 1117009263874179139) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610181) (lf 1135006070465789992) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192090799) (lf 882790748645785614) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 253979) (lf 10603749406) (lf 828744800714293270) (lf 253979)) (node (lf 2056383) (lf 12885426216) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 1116987273641574444) (lf 1810643) (lf 1810643)) (node (lf 139104664461525) (lf 16845668388) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 127005875364007) (lf 878296495940796446) (lf 9076734934150581715000) (lf 127005875364007)) (node (lf 46734143692805) (lf 13422411848) (lf 46734143692805) (lf 46734143692805)) (node (lf 942187) (lf 8855337975369133785142) (lf 942187) (lf 942187)) (node (lf 136905708437736) (lf 16845946950) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 2617434119) (lf 3457325) (lf 8560172030501967134728) (lf 2617434119)) (node (lf 368681) (lf 963870381587324982) (lf 368681) (lf 368681)) (node (lf 15906414733) (lf 9150368773764572102686) (lf 15906414733) (lf 15906414733)) (node (lf 136904835899593) (lf 1130493675550572552) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1225023080049508360) (lf 3309923) (lf 6125057700878335901710) (lf 1225023080049508360)) (node (lf 135801968418967) (lf 1144037459110920259) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098995421161226388) (lf 1144019866924613672) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7584211049) (lf 698140415546802196) (lf 7584211049) (lf 7584211049))) (node (node (lf 10551960982613777399830) (lf 13087719478) (lf 135249997512726) (lf 10551960982613777399830)) (node (lf 8389107757) (lf 116559775957036) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 8265006131814288850990) (lf 8389402717) (lf 8389402717)) (node (lf 69826975162455) (lf 1130537658029604902) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 57728185999399) (lf 1144001175226966046) (lf 114362363281476) (lf 57728185999399)) (node (lf 98531217785703672605851654) (lf 123159530176596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 954868679756595264) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675216444) (lf 720923) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 16510050422) (lf 1138821)) (node (lf 1417261) (lf 864785697394393132) (lf 1044949469739286608) (lf 1417261)) (node (lf 48933166964745) (lf 8264852999531353325596) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676901) (lf 8855392028460266979400) (lf 15906676901) (lf 15906676901))) (node (node (lf 109960357789828) (lf 3195205) (lf 134149546344456) (lf 109960357789828)) (node (lf 64325255864341) (lf 954873077803057219) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 9371909846634584522782) (lf 1712209) (lf 1712209)) (node (lf 139104396091627) (lf 16845438984) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117110136348821) (lf 3252619) (lf 936826793724870670) (lf 117110136348821)) (node (lf 11511308765289750364200) (lf 109961632350236) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1108007568553951382) (lf 1117015860944044072) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880275) (lf 747682760361295894) (lf 16577880275) (lf 16577880275))) (node (node (lf 319523) (lf 15033983072) (lf 134151425392676) (lf 319523)) (node (lf 4228243487) (lf 105565196386356) (lf 4228243487) (lf 4228243487)) (node (lf 6376054863) (lf 7084369478396991160372) (lf 6376054863) (lf 6376054863)) (node (lf 140204310323383) (lf 1130512371275055172) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1409359877) (lf 3293449) (lf 78074452492296) (lf 1409359877)) (node (lf 1062952877763625100) (lf 810743601377476654) (lf 1108019656671527000) (lf 1062952877763625100)) (node (lf 128106595147913) (lf 8265006121918684200988) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 1135043453861691470) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049477) (lf 3391829) (lf 8560036924712169029644) (lf 95118293049477)) (node (lf 134702591025301) (lf 136352529055822) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 819750793317302312) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167084) (lf 1130534357749841932) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 100615985488019) (lf 3359103) (lf 101165002326036) (lf 100615985488019)) (node (lf 516123) (lf 10603839518) (lf 516123) (lf 516123)) (node (lf 12691900407449987498068) (lf 9371765739143089799212) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 139104933028083) (lf 747687708499165220) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1026919682631049378) (lf 878297595318222876) (lf 7674728341350577111096) (lf 1026919682631049378)) (node (lf 12953575609) (lf 136351656640566) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348688) (lf 9150539922645040398388) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528306077785) (lf 108862053744710) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 11074183301) (lf 3490079) (lf 91268592222216) (lf 11074183301)) (node (lf 1071961176664260750) (lf 954862087988478004) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15906513099) (lf 86866653413406) (lf 15906513099) (lf 15906513099)) (node (lf 62129453998121) (lf 9372063005305799114848) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95668115988614) (lf 3539291) (lf 1062926485121859596) (lf 95668115988614)) (node (lf 93696104730989123407855654) (lf 1144030862041055299) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 1008906378532012072) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203773485231) (lf 1130517865209397262) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269899) (lf 1597480) (lf 7674737329858134196246) (lf 1269899)) (node (lf 1400987) (lf 14362001448) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 8855401020266358947884) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618513108) (lf 1130511269750145062) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1035927981531652258) (lf 864777994370547742) (lf 1107986671322464312) (lf 1035927981531652258)) (node (lf 97926681115941660810297348) (lf 131954818023496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 1080963973643878454) (lf 1925349) (lf 1925349)) (node (lf 136905708339384) (lf 1130531063778312272) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 891787498916200456) (lf 10134560903)) (node (lf 925741) (lf 900825483422728227) (lf 925741) (lf 925741)) (node (lf 1062963874826322060) (lf 9150404802561591132190) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1080992019110461640) (lf 882790748243132424) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013707411) (lf 3228009) (lf 8560036925811680657422) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 1135039055815114819) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254343) (lf 1080973869248479272) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584161873) (lf 1130494775867523092) (lf 7584161873) (lf 7584161873))) (node (node (lf 12819095703) (lf 13087801408) (lf 8707610890496253411364) (lf 12819095703)) (node (lf 12953559197) (lf 136350985551916) (lf 12953559197) (lf 12953559197)) (node (lf 8389369885) (lf 900815588220796974) (lf 8389369885) (lf 8389369885)) (node (lf 113039213253971786519593014) (lf 882806692436803640) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 7046766629) (lf 107214061027368) (lf 8707908145663846449220) (lf 7046766629)) (node (lf 127007083520135) (lf 139652204838996) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315726437) (lf 8855392024062220468288) (lf 7315726437) (lf 7315726437)) (node (lf 1139548161054703804) (lf 1130533264412213352) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 6124949611188743929864) (lf 1138823)) (node (lf 59926403915789) (lf 107213927071788) (lf 13959364688) (lf 59926403915789)) (node (lf 44535120437257) (lf 85767141785628) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 9298122893429356281928) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9597722763) (lf 3342661) (lf 7305550241306580729868) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 1135017065582231619) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223439) (lf 810742494416699432) (lf 6510223439) (lf 6510223439)) (node (lf 139104127639725) (lf 738675560435449868) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087519248530) (lf 3424633) (lf 1098956382189322254) (lf 954862087519248530)) (node (lf 136902151184567) (lf 123155772080156) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287348821) (lf 1144046255204073512) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007157) (lf 1130511268676403222) (lf 2007157) (lf 2007157))) (node (node (lf 1368227) (lf 16107724912) (lf 107763280150566) (lf 1368227)) (node (lf 12953575599) (lf 123157382692916) (lf 12953575599) (lf 12953575599)) (node (lf 6375989279) (lf 7822284277342989189172) (lf 6375989279) (lf 6375989279)) (node (lf 9372063017957968363702) (lf 138001863344196) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 2483134469) (lf 3211543) (lf 8707538817509052563464) (lf 2483134469)) (node (lf 7449468967) (lf 107214061289518) (lf 129757942218856) (lf 7449468967)) (node (lf 128107132035209) (lf 1134992876326469660) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 9371909876321398472788) (lf 16577847527) (lf 16577847527))) (node (node (lf 774704907278172292) (lf 3408215) (lf 9076626823570268815372) (lf 774704907278172292)) (node (lf 9002857885867424759972) (lf 139646433083459) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 1008901980485435432) (lf 16309199059) (lf 16309199059)) (node (lf 69826572574767) (lf 16845471756) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171532423) (lf 3473791) (lf 8707908119275567382548) (lf 118208171532423)) (node (lf 1564861) (lf 131951999451166) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 8265006130714777223212) (lf 778333) (lf 778333)) (node (lf 139104664576181) (lf 891802896575283236) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1368103) (lf 1080971123422527516) (lf 891813887195267128) (lf 1368103)) (node (lf 581699) (lf 12885540928) (lf 581699) (lf 581699)) (node (lf 15101305041) (lf 9298167918430513791028) (lf 15101305041) (lf 15101305041)) (node (lf 13872496543863466164280) (lf 1062958374113345606) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1105927) (lf 3260709) (lf 828737104132898824) (lf 1105927)) (node (lf 4362461229) (lf 1008913530995081268) (lf 4362461229) (lf 4362461229)) (node (lf 15906463885) (lf 7084324430306089467934) (lf 15906463885) (lf 15906463885)) (node (lf 108807751456828358694338600) (lf 1130480481410842632) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5435940877) (lf 3440993) (lf 135249326424076) (lf 5435940877)) (node (lf 101717107957927) (lf 1117010366271782998) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 1144014369366392872) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144046262788374702) (lf 1130531059349127182) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10478164998020038606868) (lf 11678277678) (lf 114359276273686) (lf 10478164998020038606868)) (node (lf 1548349) (lf 16912449576) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 9298276000423524368428) (lf 1728715) (lf 1728715)) (node (lf 9298262528114529304756) (lf 1130517866820010022) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 2751782949) (lf 107212987547678) (lf 9076897063737167347768) (lf 2751782949)) (node (lf 13490495621) (lf 14227767374) (lf 13490495621) (lf 13490495621)) (node (lf 1925351) (lf 9371954895824997842998) (lf 1925351) (lf 1925351)) (node (lf 1040507) (lf 13959913552) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208351879) (lf 3277113) (lf 8560226073697495678984) (lf 11208351879)) (node (lf 925761) (lf 954868679756505152) (lf 925761) (lf 925761)) (node (lf 44535523139655) (lf 8855337962174994251806) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449976939) (lf 936833943771676680) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161436819) (lf 3244397) (lf 7674674275065304383502) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 1135043458626453624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 123151745400872) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507057856721) (lf 1130511268542185492) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8191210140077751713934) (lf 639011) (lf 8560118002699601379364) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 100067235512366) (lf 16980091061) (lf 16980091061)) (node (lf 15101304989) (lf 963865983540903982) (lf 15101304989) (lf 15101304989)) (node (lf 136905775538391) (lf 936849887965347896) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3825541129) (lf 109964249595944) (lf 936857580050448454) (lf 3825541129)) (node (lf 1035937878814244998) (lf 138552827412566) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852630117) (lf 9371909865326282195008) (lf 7852630117) (lf 7852630117)) (node (lf 2089087) (lf 15570526312) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 8559919828922833928200) (lf 1204363)) (node (lf 103915460010125) (lf 963864884029186092) (lf 129756331606096) (lf 103915460010125)) (node (lf 57730333810761) (lf 1116978477548240924) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274567) (lf 1144030862041055310) (lf 7047274567) (lf 7047274567))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 6789068428839538032652) (lf 7453250302387237781643)) (node (lf 99517816152213) (lf 116553870327875) (lf 99517816152213) (lf 99517816152213)) (node (lf 7583965257) (lf 94563234840616) (lf 7583965257) (lf 7583965257)) (node (lf 132507057823917) (lf 1130511268005314572) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47830836371475) (lf 3219847) (lf 127552879132686) (lf 47830836371475)) (node (lf 136351858475188) (lf 139648446742556) (lf 136351858475188) (lf 136351858475188)) (node (lf 66526963769431) (lf 783720898397323308) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727597867061) (lf 1044920335768289302) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29140078370853) (lf 16644595832) (lf 1044926379995103270) (lf 29140078370853)) (node (lf 12819292319) (lf 139650057355316) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 7822320306140008218676) (lf 15101321375) (lf 15101321375)) (node (lf 9372058511608756486326) (lf 1130533261996294212) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630814725) (lf 3391773) (lf 8560027915313891016712) (lf 4630814725)) (node (lf 96218744414351) (lf 1080959579020197934) (lf 130857722298476) (lf 96218744414351)) (node (lf 1044945627757707400) (lf 9150593952646429409308) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577781927) (lf 9372026969911710318676) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301985295) (lf 3178841) (lf 8560172032700990390284) (lf 5301985295)) (node (lf 9002857885867424645268) (lf 1080980469741125716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309182611) (lf 1144009971319816232) (lf 16309182611) (lf 16309182611)) (node (lf 69826438291503) (lf 738675560569667598) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 963870386419851410) (lf 10940022812) (lf 90170020102166) (lf 963870386419851410)) (node (lf 2056381) (lf 11543085096) (lf 2056381) (lf 2056381)) (node (lf 778323) (lf 9371846803936382615596) (lf 778323) (lf 778323)) (node (lf 139104933028021) (lf 1062939682415673380) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88859811084653856798556166) (lf 1144021518205829148) (lf 936849883469054008) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 131954281152576) (lf 1630403) (lf 1630403)) (node (lf 827459) (lf 8265006136212335362102) (lf 827459) (lf 827459)) (node (lf 136905775554793) (lf 1130537660177088582) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 101164197019656) (lf 4764803079)) (node (lf 532527) (lf 100060793167926) (lf 532527) (lf 532527)) (node (lf 14832771213) (lf 783713201815928862) (lf 14832771213) (lf 14832771213)) (node (lf 132506789404873) (lf 1130484879457419272) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 106505) (lf 3539297) (lf 7674521152677973508110) (lf 106505)) (node (lf 101717107859607) (lf 1135024766928781398) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 1008911876090232872) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946281) (lf 1130537656418992142) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8117414155484147122316) (lf 12080144436) (lf 127553416003606) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 100067101294636) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 9371765740242601426990) (lf 1663131) (lf 1663131)) (node (lf 69827109511223) (lf 1062940781927301158) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3825541159) (lf 1080971123556745246) (lf 891820484265033796) (lf 3825541159)) (node (lf 1630279) (lf 16643981390) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 8855337980866691924032) (lf 1990891) (lf 1990891)) (node (lf 2056427) (lf 138004547862616) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13356032135) (lf 3522875) (lf 1062924286098604040) (lf 13356032135)) (node (lf 16308936883) (lf 1080969471201927232) (lf 16308936883) (lf 16308936883)) (node (lf 43435743043599) (lf 1008893184392675358) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943787) (lf 1044920334828765192) (lf 16040943787) (lf 16040943787))) (node (node (lf 29139004465157) (lf 3211631) (lf 9076626824669780443150) (lf 29139004465157)) (node (lf 66524279136309) (lf 1144052856904466556) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038389123694614) (lf 963886874261880872) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507124990160) (lf 1044920335634071572) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 15101075613) (lf 14227767363) (lf 114360215797796) (lf 15101075613)) (node (lf 1564735) (lf 116559910174766) (lf 1564735) (lf 1564735)) (node (lf 2072797) (lf 1144009971320078382) (lf 2072797) (lf 2072797)) (node (lf 140204444672183) (lf 1044936279022436408) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1400875) (lf 131954482479144) (lf 1044943972181147718) (lf 1400875)) (node (lf 44535120453701) (lf 138553498501216) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 9298276011418640646208) (lf 7852564517) (lf 7852564517)) (node (lf 14093884496544365527102) (lf 15838961772) (lf 14093884496544365527102) (lf 14093884496544365527102)))))) (node (node (node (node (node (lf 548883) (lf 1148555360443547838) (lf 16846274670) (lf 548883)) (node (lf 11745452171) (lf 783720904101576748) (lf 130855172161606) (lf 11745452171)) (node (lf 57729796874311) (lf 138555109113976) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 1135017065582280776) (lf 15638241445) (lf 15638241445))) (node (node (lf 9195012228) (lf 3522881) (lf 9003074032256896827400) (lf 9195012228)) (node (lf 1482805) (lf 1144021520621748288) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465358) (lf 8855401012569777553438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930661) (lf 1107970729612066824) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117110136283283) (lf 3195253) (lf 8560181040999756775438) (lf 117110136283283)) (node (lf 66524816023605) (lf 98966515908636) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116066455) (lf 1080981565829988392) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896691) (lf 1130538756333289492) (lf 16577896691) (lf 16577896691))) (node (node (lf 15033958556) (lf 15033172003) (lf 127554355527716) (lf 15033958556)) (node (lf 4228309039) (lf 138550143057966) (lf 4228309039) (lf 4228309039)) (node (lf 6510338127) (lf 9150666020136072118318) (lf 6510338127) (lf 6510338127)) (node (lf 140204310421687) (lf 12349300792) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 7158066364012550996100) (lf 3178761) (lf 7674485120582419595272) (lf 7158066364012550996100)) (node (lf 1062944631225090188) (lf 1144008874291871788) (lf 15570108504) (lf 1062944631225090188)) (node (lf 110514274869385) (lf 819740899323330588) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798663) (lf 1117024657037197390) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049483) (lf 3178833) (lf 82472767504396) (lf 95118293049483)) (node (lf 134702859493557) (lf 131948912164931) (lf 134702859493557) (lf 134702859493557)) (node (lf 16175079633) (lf 1116987273641295912) (lf 16175079633) (lf 16175079633)) (node (lf 139104127590573) (lf 1062934733606715404) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10256777031044682629126) (lf 3473789) (lf 6789149498030877360148) (lf 10256777031044682629126)) (node (lf 1007677) (lf 100066161770526) (lf 1007677) (lf 1007677)) (node (lf 66526963769417) (lf 7822230229749414133804) (lf 66526963769417) (lf 66526963769417)) (node (lf 112434676557187077582258228) (lf 1130538756467507222) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 125906229502117) (lf 17046683715) (lf 129753513033766) (lf 125906229502117)) (node (lf 9371810785588483047582) (lf 117659958689846) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12986944728738600517712) (lf 1080962874132250676) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440295513) (lf 13154607172) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 10000375941) (lf 3408159) (lf 747672310840082440) (lf 10000375941)) (node (lf 855780147877691534) (lf 864790088998453300) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1925323) (lf 783713199668396062) (lf 1925323) (lf 1925323)) (node (lf 57731139051561) (lf 9298239994716249522262) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 86871016292486) (lf 3440987) (lf 936825694213242892) (lf 86871016292486)) (node (lf 65424633258007) (lf 1117009268907638868) (lf 65424633258007) (lf 65424633258007)) (node (lf 48933972254741) (lf 900819985864507432) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735783) (lf 891797947900542990) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1286299) (lf 13087522846) (lf 9076626829067826954262) (lf 1286299)) (node (lf 1466539) (lf 13422362664) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 1135001672419491884) (lf 1810635) (lf 1810635)) (node (lf 139104664461493) (lf 828753601303609382) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 127005338427527) (lf 783713201077731358) (lf 114361557975096) (lf 127005338427527)) (node (lf 11953940565910847266882) (lf 116561655005256) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 942147) (lf 9150485880549023481910) (lf 942147) (lf 942147)) (node (lf 1121531563521933496) (lf 114359611883600) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4764917767) (lf 3391797) (lf 8707745983091911983112) (lf 4764917767)) (node (lf 7583670313) (lf 1116992774085738550) (lf 7583670313) (lf 7583670313)) (node (lf 15906611341) (lf 9371729702649489375262) (lf 15906611341) (lf 15906611341)) (node (lf 136905372803273) (lf 747682759421771784) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1543675923) (lf 3342691) (lf 8560027918612425900046) (lf 1543675923)) (node (lf 135802505322663) (lf 1144037463741677664) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 109956397858856) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695761) (lf 1130485979774369812) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10551960982613777399822) (lf 12885426211) (lf 6789149506826970382372) (lf 10551960982613777399822)) (node (lf 8389107741) (lf 117659287601196) (lf 8389107741) (lf 8389107741)) (node (lf 6510321693) (lf 8855301942174068244526) (lf 6510321693) (lf 6510321693)) (node (lf 69826975162423) (lf 1107976778201088038) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 57727112241161) (lf 94568939094056) (lf 1044942872669519940) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 131955623329876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1597603) (lf 1080969471202017344) (lf 1597603) (lf 1597603)) (node (lf 14020088513050138345532) (lf 1269848) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 16846340214) (lf 1204357)) (node (lf 3020201997) (lf 878307491996762156) (lf 1062963868517204048) (lf 3020201997)) (node (lf 57729259986953) (lf 810733698323644444) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 9298113886230101524552) (lf 16443547845) (lf 16443547845))) (node (node (lf 13422895238) (lf 3227973) (lf 135249057988616) (lf 13422895238)) (node (lf 64324987297813) (lf 963880282359513160) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412361) (lf 9372026940224896368670) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177963) (lf 698136016963354636) (lf 16175177963) (lf 16175177963))) (node (node (lf 117110136283269) (lf 3277175) (lf 114358739402766) (lf 117110136283269)) (node (lf 11511308769138242388008) (lf 10469621788) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1108003719927611542) (lf 1144037459110920232) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577880243) (lf 828747553654112278) (lf 16577880243) (lf 16577880243))) (node (node (lf 352291) (lf 16107044899) (lf 7674674288259443916838) (lf 352291)) (node (lf 8523341871) (lf 109963242962996) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 7379517383576880857140) (lf 8523604055) (lf 8523604055)) (node (lf 140204310192311) (lf 936856485035114564) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2483101701) (lf 3457297) (lf 8707529810309797806088) (lf 2483101701)) (node (lf 1433647) (lf 864786796906020910) (lf 16375513176) (lf 1433647)) (node (lf 128107132035269) (lf 8855337961075482624028) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 8855401042256591503444) (lf 16577798375) (lf 16577798375))) (node (node (lf 10537246853) (lf 3424597) (lf 7231952416195958210572) (lf 10537246853)) (node (lf 103915996881045) (lf 138549404860494) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 864786790262095912) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 1130537656284774412) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532435) (lf 3383707) (lf 1062930883168370708) (lf 118208171532435)) (node (lf 1007679) (lf 116558836432926) (lf 1007679) (lf 1007679)) (node (lf 12691900403601495457864) (lf 7379562415175108132908) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905641320661) (lf 1130494776941264932) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1026915284114751620) (lf 900827138327379996) (lf 882806687940509752) (lf 1026915284114751620)) (node (lf 12953559225) (lf 138550679928886) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457315920) (lf 9298113875234985246772) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 66528306077753) (lf 138001997561926) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221666949) (lf 3522847) (lf 7231952413996934955016) (lf 13221666949)) (node (lf 1071961176664227982) (lf 954862082686738484) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027415693) (lf 1080950779504033822) (lf 14027415693) (lf 14027415693)) (node (lf 108807751488355205487820872) (lf 9372081019704308629600) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 783713206178758790) (lf 3318163) (lf 1107962482066653196) (lf 783713206178758790)) (node (lf 93696104730989123407855638) (lf 1008923970718318659) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 1080963973643681832) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203773452463) (lf 85221681332238) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1286173) (lf 11544059948) (lf 108861718052886) (lf 1286173)) (node (lf 2056363) (lf 15033172008) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 9150548925446248644652) (lf 1827019) (lf 1827019)) (node (lf 9298276040563618513076) (lf 891803996086911014) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1035923583015338118) (lf 900806791725080606) (lf 12348751928) (lf 1035923583015338118)) (node (lf 11953940565910645915652) (lf 136352864600136) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990885) (lf 8265105215404137693238) (lf 1990885) (lf 1990885)) (node (lf 136905574121656) (lf 1071971070926241872) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 8560181037701221892104) (lf 11208302727)) (node (lf 532521) (lf 900825483422752832) (lf 532521) (lf 532521)) (node (lf 1062970472298791052) (lf 864777995108745246) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1117020816129425608) (lf 1130511267736879112) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14161191059) (lf 3260777) (lf 91268994875406) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1135039060579942512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 1117002666804314152) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107241) (lf 828747553519894548) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14966579351) (lf 13422362659) (lf 91270471270436) (lf 14966579351)) (node (lf 16980123837) (lf 138550008840236) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 8855337970971087274030) (lf 15101305045) (lf 15101305045)) (node (lf 113038991888536552793096246) (lf 1130511270958104632) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 31338833158153) (lf 100066497314856) (lf 127556503011396) (lf 31338833158153)) (node (lf 127008023044231) (lf 123159664394326) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852597349) (lf 9150539929242110165056) (lf 7852597349) (lf 7852597349)) (node (lf 1139548161054572732) (lf 1130534363923857512) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 6789032397843495747592) (lf 1204359)) (node (lf 90673421238057828838834188) (lf 954857689941966892) (lf 8707908152260916215888) (lf 90673421238057828838834188)) (node (lf 57730333745221) (lf 954848888546983964) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 9372026963314640552008) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3162439) (lf 7674485122781442850828) (lf 11476770955)) (node (lf 101716973740197) (lf 1135017070347386952) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965263) (lf 819749693805658152) (lf 7583965263) (lf 7583965263)) (node (lf 15906726061) (lf 747682759690207244) (lf 15906726061) (lf 15906726061))) (node (node (lf 954862087049461892) (lf 3449251) (lf 1107963581578280974) (lf 954862087049461892)) (node (lf 136902151184565) (lf 131951865233436) (lf 136902151184565) (lf 136902151184565)) (node (lf 48934106603593) (lf 1135043453861691432) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727329415253) (lf 891797948437413910) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1400995) (lf 16643981347) (lf 108862791794726) (lf 1400995)) (node (lf 12953575583) (lf 131953475846196) (lf 12953575583) (lf 12953575583)) (node (lf 8523603999) (lf 8265006135112823734324) (lf 8523603999) (lf 8523603999)) (node (lf 9372063017957968232630) (lf 1044942876092203076) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 4630618117) (lf 3277079) (lf 82472499068936) (lf 4630618117)) (node (lf 7449468943) (lf 954870335063883822) (lf 130857453863016) (lf 7449468943)) (node (lf 1044949476249747652) (lf 9298113862040845713436) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911047) (lf 9150593983432754987092) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3424599) (lf 101164465455116) (lf 1171471)) (node (lf 9002857885867424759956) (lf 139651063988302) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 1080959575597105192) (lf 14295916691) (lf 14295916691)) (node (lf 62129856700463) (lf 698140415144149006) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782210711) (lf 3506559) (lf 127553281785876) (lf 118209782210711)) (node (lf 1548467) (lf 136350046027806) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 8855301941074556616748) (lf 761939) (lf 761939)) (node (lf 134706483601589) (lf 1130512369127571492) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 30239724216359) (lf 1116999920441557020) (lf 9002902921859335503928) (lf 30239724216359)) (node (lf 614467) (lf 116561118134336) (lf 614467) (lf 614467)) (node (lf 123709958095056) (lf 9371954894725486215220) (lf 123709958095056) (lf 123709958095056)) (node (lf 13872496543863466033208) (lf 1130533262130511942) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 8560117987306438590472) (lf 1006706695)) (node (lf 385069) (lf 1116991674574110772) (lf 385069) (lf 385069)) (node (lf 15906513093) (lf 6715398556030482104350) (lf 15906513093) (lf 15906513093)) (node (lf 108807751488355205487591464) (lf 698136016694919176) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 122889) (lf 3473761) (lf 6789068429939049660430) (lf 122889)) (node (lf 135802102669491) (lf 1117010363385823299) (lf 135802102669491) (lf 135802102669491)) (node (lf 117112149942421) (lf 900825483422728232) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144046262788341934) (lf 1062934733740933134) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10478164998020038606860) (lf 11677491246) (lf 1062931982679998486) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 17046683688) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 9372080991117006307372) (lf 2056403) (lf 2056403)) (node (lf 9298276040562678857908) (lf 91269867700262) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 31338833174565) (lf 954849988058832926) (lf 134152767569976) (lf 31338833174565)) (node (lf 15369674949) (lf 14362001486) (lf 15369674949) (lf 15369674949)) (node (lf 1990887) (lf 9150666024534118629430) (lf 1990887) (lf 1990887)) (node (lf 2072827) (lf 16846028880) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 8707800026287440527368) (lf 13355835527)) (node (lf 3691421747) (lf 963875879145463872) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806791) (lf 9298059819944828796958) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040960235) (lf 1130517864806744072) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 3260781) (lf 828740402667782158) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1144050655733727352) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 131948912164904) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367919587536) (lf 1130512368053829652) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12953313437) (lf 639043) (lf 101166076067876) (lf 12953313437)) (node (lf 12684992669) (lf 105564793733166) (lf 12684992669) (lf 12684992669)) (node (lf 1810645) (lf 1008901980485697582) (lf 1810645) (lf 1810645)) (node (lf 136905775538359) (lf 1130517868027969592) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7046897705) (lf 116561319460904) (lf 8560226107782356140102) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 139652339056726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 9150593972437638709312) (lf 7315693637) (lf 7315693637)) (node (lf 14093884496544902529118) (lf 16846225512) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 76974940848136) (lf 1335435)) (node (lf 130304812884133) (lf 1080958479508570156) (lf 130855843250256) (lf 130304812884133)) (node (lf 48933703852041) (lf 8264925057125391384604) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274535) (lf 1008923970718318670) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3342663) (lf 7305586270103599759372) (lf 1155085)) (node (lf 134702322573477) (lf 116561319460942) (lf 134702322573477) (lf 134702322573477)) (node (lf 7584096337) (lf 954857684640038952) (lf 7584096337) (lf 7584096337)) (node (lf 16980517101) (lf 891797947766325260) (lf 16980517101) (lf 16980517101))) (node (node (lf 47830836371463) (lf 3375485) (lf 130851414065166) (lf 47830836371463)) (node (lf 136352328261814) (lf 10603528222) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882121) (lf 8855220876281263800364) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528305913909) (lf 1130531059885998102) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 88255274378863047984037892) (lf 16912769148) (lf 1062940778773020710) (lf 88255274378863047984037892)) (node (lf 17114325175) (lf 105565330604086) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 9150485879449511854132) (lf 17114587351) (lf 17114587351)) (node (lf 2039929) (lf 1071964473856475204) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9463472261) (lf 3440925) (lf 8707601867903835865096) (lf 9463472261)) (node (lf 131403384971431) (lf 1080971124630487086) (lf 134156257230956) (lf 131403384971431)) (node (lf 1044949476249747592) (lf 9371954881531346681884) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15503777959) (lf 9372081013107238862932) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863667727) (lf 3211609) (lf 7674737324360576057356) (lf 43433863667727)) (node (lf 1499191) (lf 1080980466318344259) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 900818886352863272) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826438094895) (lf 747682759824424974) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 963870385950048390) (lf 10469531676) (lf 6789149499130388987926) (lf 963870385950048390)) (node (lf 1564851) (lf 11677319208) (lf 1564851) (lf 1564851)) (node (lf 680011) (lf 954857684640317484) (lf 680011) (lf 680011)) (node (lf 136905641205973) (lf 1071946881670430756) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88859811120682653817520134) (lf 107212987236382) (lf 8560226100085774745656) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 136352327729216) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 9150449851752004452406) (lf 876647) (lf 876647)) (node (lf 136905775554745) (lf 1130538759688732742) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1543626759) (lf 3260711) (lf 7305793433487435923464) (lf 1543626759)) (node (lf 7583834159) (lf 107214598160438) (lf 7583834159) (lf 7583834159)) (node (lf 15906513037) (lf 7895990176750040891422) (lf 15906513037) (lf 15906513037)) (node (lf 136904835915977) (lf 698140414741495816) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5435924489) (lf 3162467) (lf 675618015336906766) (lf 5435924489)) (node (lf 135802102669479) (lf 1144031961552699459) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364932) (lf 1080969471201902632) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 62129856946257) (lf 1130538755930636302) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1302559) (lf 13087703092) (lf 129752439291926) (lf 1302559)) (node (lf 4094074909) (lf 105564659515436) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956932425629850) (lf 7379562416274619760686) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440148023) (lf 1130533259983028262) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 2751782921) (lf 1116979577060089886) (lf 8560181070686570725444) (lf 2751782921)) (node (lf 47834058006599) (lf 16912449614) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925315) (lf 9150485886046581620800) (lf 1925315) (lf 1925315)) (node (lf 2072701) (lf 138004682096728) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 9127526408) (lf 7305658333200028598407)) (node (lf 12282388627) (lf 1116998268757762112) (lf 12282388627) (lf 12282388627)) (node (lf 61028197556239) (lf 1080950779504345118) (lf 61028197556239) (lf 61028197556239)) (node (lf 9224444023324234301610) (lf 1130531058946473992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801187861) (lf 3244399) (lf 101164599672846) (lf 46732801187861)) (node (lf 35737953558569) (lf 86871887822876) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116164807) (lf 1080980466318344232) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507124957392) (lf 1130531059751780372) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12886196380) (lf 14228676692) (lf 1044925280483475492) (lf 12886196380)) (node (lf 4362592311) (lf 117659421818926) (lf 4362592311) (lf 4362592311)) (node (lf 1810589) (lf 8855392014166615818286) (lf 1810589) (lf 1810589)) (node (lf 136905775440087) (lf 1130533261190987832) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3154485291) (lf 136352529055784) (lf 1107994367903858758) (lf 3154485291)) (node (lf 48933166964805) (lf 139653010145376) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778560549) (lf 9372062987713613070400) (lf 6778560549) (lf 6778560549)) (node (lf 115457101795695841518534718) (lf 16846258284) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))))
set_option maxRecDepth 524288 in
private def p37366 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fec9288164a58701f4961442f885e181433441418a92150c1cf8806827b050400b813ca7831df426c53bf860a4ee29dec193009206aa9ddc2fb060a2e7a9dccb9906162e323abc0eb02211d463ab85cf0ea14ede251857108e521964828864a76b1c7438f8df0a433187432a51c38c2606ca26bc4d70abd446e04a80b485b71c1c3a742d785b60b5c1a950f987360baa3d8c7b121f144468e191112432483287cd0f721f21eb487d5111a38646fa3d8c7b10f661ebc88a47b1a2221ec488d52198f624862908c2a10221067e0c58035042a067a8e1d1c324221ebc8de51c38f661eb48e153b381d6045a3cdc10d056d1e5e3cb85d70f35074e31e81d2a7630e5496f53af8192080c04a822a90fb24e4199888910f94eb6499886d922e21b29d5c75f0eb62ec29d4c7950f260ba428553a7896a1c4a483c91d120d4e9604a80c6a7470a6408853a1832e080c013539f858606fa9cec22f0da54e6e00c85e8a73318ac1f2c3b507c947568ea922d8f5e1eb48e651d5a3aa1ecc9165397876a01a41f3539590aa24264808908a72709e41a953918f4a1e8c8e4538f832a18e42f4538d8676157a429c853123a20a29c5c653271306f49c3c6d711d14e169b988a6a707225c48d8826a653005c99453818402091a9bfc4cd124a22be48b88aea6fb01141ed537b8bd21f6c386855ea6f318b4335492183164ad40d1481b9242206c9bbc8d30b554dd649289158f6e207640e891487970ecc1e553739236225a9b8c2c3198d4dbe0c5819e8fc71f4c3f1536d80da02229b5c2470da54da63ed87090abd4d9e14485f3007206829b2c5f1082e19529b1c30d10b6246c43853618e921fba9afc5a3074a20229aec57707a211aa9adc7d90b3e1e3c4035359828a0e3405f8166a6af199c2528700a6ab0e643ec8773100d4d4e3a287330bd14d463ea875b0fed4d3e46c88db11091fc63ec83990b36201c31a836f0ae61fc433b8118a69b166c9a5c7d90732202227dc4fb26934af44245347828616ac2648154a68b15f43f853438d66487a08cc7d70fde1fc438386090bd1045608a800f023102460c980430c220aac0d8408f8122002c04748118976009400b850d0a1618ec1fa480f8012204440743f980f60fe29a0c7d90ee6201c2a68712a67f16b43fe933d925a23421fcc3bd0a0e18ec1fc533b8746202a99cc19505ba074299bc6e50c32195a99ac5f3033d13661cf880489ab135426c855ea66718cc0e85331813208f4062532f86da0602996c6030cd54cae0b5813b265300740635327830a15d40bf532585020d4a991c57708dd4c863a187caa63f09e4176531d809e045a439d30b10e5230648d88e8902b2054460852ea63703ac09f480b8fb2202a98cc90110e94c5e1dd819300a2009a98ac4b30abd4c4e2129302a6233b6c76c855ea61f4c2c4754893919e224a986c16b02720074062530b923a214a984c16b01954c1e17c8b40a60b10a4981c63125f94c060768352a4c30134158811690b305ac93048199032216204ec14d01394bfe48088c087e70ef41f952fd877a0fd2978c6370c7e0922972c3bd25e121169728844a5f71abc12652f9890a4bde40f884a904b209442247e18fa61f82930c0c7003a04e2452d26111494bd633b86d0a5e71f640e986390c7a202a978c63f07e94bbe31e81d0a5db06540e952eb81d604e2974cb2902f22c2a973c14f030d228645092e5925e2342971c10b020a009a970c70f0f314b7e100824ca5bb15dc27052db877a0fe296cc17b02fa2bfa96bd2bf0b594b561de863f07f14b4e0ca863f03a54b462b884a308d54b3e25984e6a59b24bc4504831920220c247ac90d11e94b2e383874ca59315c423552c78fae1fc2962c91d11194b0e31f81d09167234449788b2a58320f4469481f903e2292412c82511a216b295fd25b11a522e646d88b8a57b207445b52bb86de0ec295ccb3b256f2f0c0bb8b1ca56b224c4678856a5670dac94352b18a5e4abe446891d117d4ab64348917107d20163ec8804a557223448e88eaa55305240a680c69abf0e141c78d5ea54f1c741b087e4a54b19dc35652a390d2245c49252a18c6a1b4294fc20104914a763178668a537180c3a785d70cd119ce2e587948ce319c42e58672a533175c2ee86d0a52f172c2e686d0a52b20844945293813e1a0494352918c6a1e52947c10f07b213a2937c36324dd4a36496891ea5171f542c986b30fed49fe1af927ea513065c0cc8352a50f0804114528590b6246c44552838fae0de435587f2a4c71f4c9315281801a031a93fc7d30ada1c743f2527da4ce0eaa93dc883107b248c41e48679246219a93cc3bf0782157a93bc0b1034a08aa93ac29724d549ce07c871509c549c61de863700f60fd2937c56d0d121f9a936c27924d708041b88352a4d3050c2b68154a4cf496c441526584ee0b3a931c56d0fc9237e30783da910f214436bc91b10b51b5636a85d50dad033605d92528197032c00a80cc9047208c443480d901a237c2e45261920a24d292fc0eb004d497625984e2a4b7248c490525980d6031a929c7d524a5495e4409255925e2112929c595028a1acc1c887fd02ce494649b884d91b62132496c92f1259493e496892f110120864108840a49b124c925c5870b5949260a1856706b205522d8c44708d116be2d885350b5d491e33f834d0abd) (ReplayFast.packedGroup 6 0x49be370944ca4230eec9ee492f80d2508a491c3b527a9245e034943e921f0ea49df490581da4e8a480c0ed2421062e0c5933491cb1f5c9b047f18fe24d32471c58f26a1236e96c92e891b315dc9474155828605520b0c14502c1059e0a281668fd31f4c3f441a38316068a0d0c18b0341055e0a1815682b3050c0ac4151828605420a9c14302a50f1e1d983c687930ecc1e443cf87660f3a0b4c14502d105960a2816482c705140b141c1831a07020dcc18d03710f9e1da83e6837b06340de41bb831a06ea3fcc7d50ff11ffe3ea87fe8ff71f543fd47f78faa1fda467c7d324dd23363e992a68fcb1f4c3f247e78fa61f9a3fec7d50ff9222620b93da90df2224437484f9112213a421c889108521ee46d887a9197236c46c44b1919e12c240bc8cf102d2276467889c9073233c41c482f920a20ba434c91710d121e649188789027248c40948a9925e22a2435c92f10d52326480890e8b9323942e448c791c617222a0c8cd0a8123164638540918723242a048a99186150243dc8cb0a8121e64628540896322a4258433390f60cca409c879066500264098008902f205c00454878c5601a423c83e4a90b18dc1f8544380c6510aa41c06d28614fde03493f6a8331034a0c42bd877a0af28e1c19323854e9e3ed93a6833f17e40cf539980d24e629a2c7d726894d662ca9358a6cf07c49b3533180ea4cc207bc14b01ed1c4e3ed87128417065c10548038fb2200a403c7d9100d20263ec8808839f06540e741cd832a07320aec14702b906ce0c981b28363064c0d841ad832606b20d7c193035d072e0ca81ca8cff1f7433f47ef8fae1fba3f6c7d70fd91fae3eb87ea87ef0ef41fb428583320a1225fc3c1097d06ae0c981aa82eb05240ba47f38fae1fca931c36724c54bbe03c92ee923b18ec48e53f580f24fd29adc39f26b54d7e3ec935ea5a701f496952838afa4a0aa35c4b30a1151a620b946a845b1c1c3ce41bf8c3e0634a3481be844f089c19c822ca79301940c6942b278a4f22a40c63b25f951fe03892fca7b700ec9ed547d82b60444a3dc01d01694e2e0f0938aa8f318dc97e48c182be061242dc61d10b6230490c526d873649b2420c8410666236c43d5477850e045a43fc06f2815218e43f8862a80707dca2848978742061242dc18d076a216c44b81bf28060f9aa3ac2d506a551ce12e8b84a71307840c69337046a4e22a38c08728df0034064538b831a08d4372938aa8db4e1c329533b8b3e4ceaa35c03b26ca4aac9ed5469a70e1952977c19505d24bba995c06d26554a069408086a8cf203c44c540b832a502aa32c8d3115b248c45653db876617c49ed546380620212a2cc3b528b1136e9b4855f01e612fa26bc4db09ad51860c6823b03790f361d983cca8bf06340df41d380f2065417481d2a8bb17bc3d69218a8af0654a2b545b805a0212a2cc4ef07cd4f8e0c693e2a587065416f92c2916f13dc2a088b7122e231aa2bc2dd2585515603b92daa8a717c430c86e50ca5502e31e940aa5ab01f496a54518dd2194aa0ec5052839239e43185c910fe239a48ec3bd00f6141c1fb48e18d82172447e891d11c1513e2bb84e2a873078c02d86290f4a50e299fc589267d4d8e2908be8921b50d433648f3923a23ca446c1e305864d8c44648ff921a23faa26c2130bee50b2a25c16b027521de022808890eb24bc43b8332905721d4480882aa8931324297544786e20aeaa22c7070f2550de2779436a887188c24083e4a88317743695437876a078c3159437287f0b049fb543d808202221fac3bd0c6210b41fa543b832a4b0aa1cc88d0e0a244e3b7891310c54cce0ca933289d3010404344e589ca1514274539f80d24e7a1edc3bb07b550de9f583e6a86b173436954338aaa153c2845431807e021aa17c03f011150462199410923700ec26380e7079a04a44458833923620ca14cc2a505320d4a9cfd3f127d622360c6939e8a672234263891d117e14caa16c6750d1550ae0738128a853056c0bf542782d6031aa12c5d90bb6009aa11c3b505924f549fb93eba7d62272a10c16b2749507e414808488c7118c229855ea83b13fc2af541b8ee617a2a0cc05d27e10b9e385835285c70b8c1738352a82f1094336491390fe244aa0ac91d11c217220e8c19503a1504e318842528231814337540f913a1b044678902a81b063402d939f8c524e7aa05c2df03a150261d980310799501e33b86d2a80b1bbc31686d2a80713ac15f813ea8031bbc97a53ff907a211a9fec20906a54fee01893e0a7f3063431482c9037d4fde0c6862b037d4fd63199338a7e708bc06753f1876a189c27683e6a7df4b1444c53ed8f2e1e6431a934ca7d7233c43053e98a9e11a29f3c6350f3a177436c53e5a6e623a29f1c23503794f861d985fb098a0f329bec7950d9a17a2288c3bd084e4df2287c50f0a9a1442972c07d25c94f7e259850ca7bb1c1c30785e8a7b7131c1e648df8776237a9ecc0590252000c04253d185924f429ebc4ef17914f5631384f507cd20b690c805d11e20214179c8cf10590bc6178833f05e54f4e30187c30cdd4d9e0c59366a7a306349e453cf831a0b0c0f281bf270e195a9e6c00f001604e29e5c00b02754f2630f8065037d4f1e38387bf0f310fc61de83f0a78b217c41bc901106d0af603b83f485730af419b82b8a78705143ea85890722)) (q (ReplayFast.packedGroup 6 0x57ee307948f07b657e6057815cabef15542a7850cabeb059caf9c8450b5557c61b180a502ad57be20a8413210957b68f29069084247baaf5c57b0e76571e1bd87eea30b24b4adb516d8b02571a81fd03f230a079c8b655e98746579e3bd824f8b3e201a125c24f0682092aaf2c69f08d1578e36595de9b8f371c6cf83011b1d371e18382f91b8d57862cd95df87462022aeed25b2acd576e38e871f1c1d57662b992c6abaf18f40e655d58aca2332ae9c36f258d05a62cb83910ed205a2ae8c3910b2e1ff2ae7c59f2695573630681aeab2303e4ac8487d8faa1d7413b887d0ff505a609087ff24a205a297dc0b725f5572e30681aca5471df44034293a5460a4aaadc92d2ab55726308860d0fe555662c49558922b245446a55c786f64b1aabbc7232aed571636593c0ab871cf43f755c18d5e1ff287cc1c321f156fe34e86910bd1566e2c7959aab7b0e143fd559d8b265672addc3610e461f9248cc8cb123156261bc9588ab7308041d1824cab6f16541c8959cab6b1ad43fe55b384f20adaad8c54f08dd56be30583daab5b165caad55ab89c6155423755a98ae61fbaad3c1b5059955de1b095770fc956964368848ab1315ccac455a38c720732ad0c6cb0746092403a824cab3f24b43fe48b1908622c2acec6b30ff9566e3ad87faab33088cacbc60d0361565634087e6ab2712cc28555918e2a0adaac7c1b70599563607c82b8ab1701d40134d9d8e361c746ce55898d424b1aac3d2f7090d52c631a94b0ab0b14742d7558387221fecac0d25102cd55fe31d83f0aafb2294241557b8d7e1ff2abcc92d0ff555de9518294aaeb24c4ab9d25b119955c63fe88a5090d55be25984deaadb0d04112556b8ad21c6c3f255698b26556aab3c71b24c551069f686352881559694687e4aac721ec49b5561915e1332aafc395049955763b487faaab70e2caacc75d0ff5555e13b8874aaab4a5caa9c62d0cd922e645c8936aaa318eca3f554f8c2206b20d5c04d0355553608d875905dd552e18a8670aa93181c0d6554780f60fca9c1c05b081a18ac042938307cd4ac6263803b25620f32aa2c6072a87010c0d7403583d200d2a45c42d2915505e302941690e7546c1458872a4bf01cc92f55418c5606f2a9fc0ed0509536e03a94daa89701cca25553d874a168c403553b8b36201aa9cc07728f15276265949c9187207c4615537881e2d1aa6cc07529b154d62eb9440aa6701240d755278c26549aa91c04d2a4551de2ff9476a9df184c02894eeaa63073c93681d0a67301e499c552f809a184415881b0aa5b22d427b552b8be600d2a94c67d0415549e02883daaa4b0aa4088542780e6509aa47c04f291d4f8e31293e2aa47181ca90c2a903614c4e03e9312aa370a2ca8d551f80f64c0aa8ec5ff079554563189514aa3717f40d05519888e19faa8bc27905dd21ce439830caa2b10a415e55138c7e073a10ec2a3043954460379430aa1f0ff49ee550d87964aac3294035806a083c9b7550b80ca0b04a2f530f8c2206c290cc03d080206849879218aa1309e41cd82eeaa0f150c28655058b964bf2a81c371250d540630381aea9ff225440c81a0a9fb01a431593e2a9f7131c1e654f9808652ba187c873061d087610e81aaa9ef13bc20283e6a9eb010c04454f38086089aa78c5ff26de4ad41e654ef83a2073c0d8926d035d53b630981b0a9d70d0411454e98c2606ba1fac07107e92056a2c84ef102a226aa33c0e7012600cc1da946728b1539e0218086a9cb01ac04454e385ee0bc41608ccaa9c3007408b5477807a0f340d084c128ed529630f94a4a9bf187c0f381bc88e7016c0f3945a88db11b42a38472a79f18ac034823508ee4f3aa6ec6a30df5536e121863925d953661218830a9af0e74177545980ce5162a6ac72d0bd15336a6690e8a9a723442d554d187260ec2a67c5ab10f2234aa66c0db22f9532e10485e8a9934aac32b54c789e21dbaa62d2ab0c9d245e0ee8916a987300428e8bf0a7b718d49ed54c1a52e4de2a5fc62d0c021bbc33554bd8c0219aaa5dc6030c5e1ef433554b98ae216daa5bc39f06a552d60a794b38b4a0602a58d2990f3952be0368086a95b18dc96d54ab855a137aa54c8a9107514ce2998888a94f14545a653dd80c24f72a52c5f10dda194c47486d7287d119e233855ea94717c43d981bea943041c07b549f8bde1ebc32a549d8bf60f32a4dc2330379526631787c10cdd06e636b81b8a92f09ec07b549580de022a9dfd3bf22ea07848b35493a7de0f9aa48c4e10aaa11aa32cc84f0a81195e32c85b90cad203e049880ea91f137446f548d80e20fca9c4c7a92711522e03893a2a913168c0ba4f378892027279acf351e6e157aa43d2c5079151f6a1c85f1007623ac96283cca8bb14745e4544d8c3a0f92a1fc0610466187c0de54398be2194aa1bd3eb27ed508e3e787070f994f3e9e79398a80717bc3d78658a7bb521c3158233279d4f6e94c8792a7ab0afc3ce53cf913e218c0de53bf83ee07748b548318c72073a004c83100114ea631f83f6a74718c41fb53478ace4d1a26dd27909b54df631a937ca71718f49d453898c3e4f3a416c40f10594d86023947ca6a3187c9c553358bda500a986c61f2711223602d888ca5e701a4a1b52e980e64c3242cc07310b14b660ca92f2a48f1f7492352a788165172947c2c32871) (q (ReplayFast.packedGroup 6 0x382a6b9cd7306923df450481dd1eb535ce1a48a0903ee07847a34a0980de3aaa1a4c34d0686152c2ac8a091d56002c035806f00e201b41238f0d1d6e3c5c0f081d504663c7478583492a4602447908ee91dca3c8c27384811e26132c6b94eaba86214ca4f3c22113cd28265048e6d801600fc2994a099df23aac504808700d601bc03894ab1d460754a664a099df23aac504808d2cd6065479e4a098c16046c1a6855306861564035806f00e2091c79e8a090692526428994cd03aa3ed47a98ebf1e9e3d9c73684f51ae93be63068ecf9d9e06ba779c6350da53ba62a585590866138cad74ecf844200b2755c4570236154c2a58559011e021c21a842b00de142ca5584e11d4607847cb8efd1f623a847ec4ea38ab2152c27085530236142c7ab8f4f1e963bac750c4ef098e2f8a74fc14b028e0ac40884e978a164f5a443c88726dd3a560a5814d032a01f40134e938b2e059a748cfcf27c63d4a747c55306862022743c56d06ce1f9a73ad257075539b623d84791f71397e03e95129caf077c0fc8f5a8693006400d862d069132b60ee8101858232b2004c0090201394e300866c9a3b1dec284402d9a3a00b4690c0d301ae394a016cd1d0a66002c6908e531d1e01dc03a80731d3e3a5c74981df005a3a64750840d25e500b60168ea109de4e0a016c14b028e00b4b2a95251d21348668e853300aa0cec0a383430292038406e8e751cae01dc03a80731ce2399c72f862b02fe0ec473c84ef1cda227c4318e9504b634840e082c91d0d39b6733862b069a0d0c0a483e707f6102c1ff80cb1cfa39b412486051d371bccaa94e95829206f411780ca9a433474733853300160d3419d8ed703c239f430395010f8218bc11486f50cd53476299806d00e201ac6908d1d1d3e034c7634d219d26034c75b4d1d8a6601ac69084ef0a6601b42a9855900e2142c68e4d219d9e3a8268ec3430a6601ac1a6806f048e27065bf825b169914ce4e0966908ae14ca60bcd1d182e100420b8fac9a3b3e2c7cb840b1f25305e7518fb08a6714cc19d834d2c6e3aac02182231a42305c02080291a3a3a447798ef92a56105c42b88932a3934762ac854b008213840218b3d1d36083c75084c71695305e02080430102051c2a585592c4e3a547748f3909c2131c64f80a5182d14ceb1b8eab0082010c6908d1d028e05240fb81ed2cce28247988ee928163d0479f8f3903021e9c2d285329e7f599c0f684171e713aae04396369d470ffc7ec4d219a3a3a8c95480d31da53476b34963713820d3419d85530686180437a84350cda18b4319862f284a092440580431f36088c7da8d1d196e32f46598c930d663aac1078f3e9a3b0d341a1824904ca348468e8d1f0d663cfc0ea8f60accf3e5c0f68f3293cf010c4f34e9bacce3a6aa02c677280959ae0a5814d0776011401356699faa4aa4b3480db1d1d59a60708fd4acbb0d341a1965caccf083c7995665a5524c42b31c72d0e253f1eb318f93082a3f1ab31c419083e3e3ab30c1470292060a1a4c6010692156433b94bf0bd21f0c3e08712acbf1cb43f7565d84923e6ab2dc14702920602b2cc313056d595eb2b840d08063e4ab2bcf8b08323eb2b2ac02f00563a52b29d6530846106c7c956539ce21004736565181ae3b2ab27d64f083610847c7564f9cea104c7364ecf81a63b3ab26c06926a154ae0f6952aac97013c3ab564980ba0f9ab23c677271d59161dd83bd087952ae0a581470a96156408994ab0221590e30d87a70ca959060d28222ac7f01740f78084ac7b078c042563b8e761fbaa12c14b029a5092b1cc4ed27054c5e49083ca938327042ae854b262e58deb1b8eb301a64aa472b563781ba3acab1ac14d0292033e12180ce91f323e444983caac4f589c02880451cc5589e73680431e65240e44e8902abeb162cafa53f380b250aa98bc04508e13ed67da823704663d827dac55d0aa6152c2ac8ebf046a4c427cdc14d0292033a4f3c14b029a3ed24e0c9e71382084c0a6814b04223a5498b8f9a9f6b06bc0c985d1004d27064e08f9b8a9615742384f5d87060eaa79eca0908663b5e76b81d503d6399a76bcf2d03be398a504ca0903da07847964a099e7607547ad49c186760d34114814d02960eec01381491382284c1a192a92c4e282405f8ee09d4f4aa412349e786760d341149635029605347538f5d1dae009c0c98f3d041e07544f34ed786760d3411496351eba3a9c0a6814907760ef47cd8fb5006e18ac03493f31e7a083c2ff81d526de3b5c42853f38ba206ba76bc6d7293606f49f98ed6ac6b052c0a68195004e152c2ae83bb08e128260a5814d1412281c01348e58af20dd447254ef8c7e01f4a77468f8d1e1a6c2f4563387820ef428556318c16182426f562f8aca49f43f3562d8b421e0c09b850cac570dec2c095c7258e1cb4b0b56298fba19ec2af5627832e06541235625821e1d0c2725623825e04d40135621894a1a7c2be84b307a257f426f85b126a5587e2c487d50286159c43c561d89661382b0dc207049958661dd83bf08d1585e34c868d0bd1585639a87470bd1584e2c49559267a16aab08c5d70b961d4ab07c441087218c496d560d8d3e11c2b05c5672be155661c59558ac13159caf89607a58216aab02c4950b0e580e2b395f12c034b042d655ff817612540b388450b5d57f632e83e9086d) (ReplayFast.packedGroup 6 0x1b0286fd1d50f421ea43d391ca9d2b0ef474a4fd580a253a27e7c36f2bb13f2e2c095c69f8f01f49d44fb980a2470a7dac7d708ae112c9c692c69f370e4492a892d1f353e7eadb933d24993e6e2cb8f8b02ca1d6408d850c9f2f279c30681b11f27042c0ae4f8f84f20434b2c4f8b87221fea7bec3670ada20f492d81552b22498a7bcc58f2ab93dd63bb87810d1d3dc62cd839f100d3db62b884a70b6d3d9e2bf95fa9ec315acaf84f5b8b1216aa7abc10d1ea71d0c27144fb8b0a159c2d540938d964d7a019c4fb02c90026049803300113d3e2d58f4ba67a1fea7a3c73d0fd93d0e124824d012a562a7a0c35b2ad53cfe2b681569e7b0d0419a8f3b8d4608a279cc4ed21bd3cd602784d72b5d3cce35593449e6316940c24f2387461b2c4024f218ef2506a78ec3a50b464d7c40386c728353c5e1d294889e271144230855e905b1824b2342d3806217c430e8085105a20a441392c526e60f3428c964885a30b4c19482d09e1f00bc2f9882c9e1b016ca6f4ef98be24fec3d694c49ddf10aca174ee9a58a4c2ca3b4ed983ca528a762c06d26353b0ea2c93eb2a153af675e81f903be43b275ed02303c240aa755d02303aa408265cccb904ba3382753c14b029a3a9a748c6771cdb18dc3684e638c361e8432a4c17851e0682067d46d0379015e16081be805700ac74580570a6605249d280570a6639b47fe80cf182e0fec232814d028e02d4106845f06923b0c74f8ebc80af305c1fd8e6d1ffa01c4037806b005a015c06784651d56533260bc02d1cda3ff40a3814d08be02d40678465041a398ca12805500e201bc03594cd1d56305c3168e909d5705340a380b5041a0d2474f8ec49cc73ff473684651cc6022274fc5ff1d3d398e7368ffd029a051c05a8697041a3aac22f805500e201bc0358e631d213b2e2ff803d1d953b167c58f8f1e964f747624e9f807a3a7a765d49d051e53fa75fc62b00d21b5c9ce81bc9d230d2475f8ffd028e053405a82211d213afe2ae85530a9615647b08f9f1f9e3ee4a8793109d233af47618eb310a21b5c9f18e9101b63afa761cf8f01b63b1275ed17d01b63af2759c03d0bfe4dba755c147029a1a8c05a402b805a00ac7fe84651dde3f1a02bc45f005900ae0158eef005900ae01580571f81398e1a6834326d5015e01680571d863b6202bc0771db100ae731805700563aca731cffd00ae00bc0188e6308ca3cca731cffd1cc6033e0a3814d019d015e7fe802d08be015c0168eab1db20524763c07527493aae1a68343029209240658ed880af00b47fe80570c0219dc3778ec70d5a117c1108ecb1ffa117c31686ef0cee1b4c1178eab04863b6607196509d573ff422f805d0692038c7a98eab2a824a14a8e4ecb81c645f2763cffd005a398c0a3814d0d5602d2751c01b27353a7e1e592b526dd398e0058057069a0d0c73186331d3e3a8c12681ce9d3f015c7318633001614cc7fe86010cee1bbc74f4e639cc6002c2998ffd00ae180476c800b2cba035c75f4e639cc6002c299804b00ae0d247fe81b500b6595c7638ecb2cba3ed477488270dae4f8c0de862b1f713ba601480849d971bd400585330c0219dc7654ec7801614cc0258e632cae3ff402b860101020d2476384390dde554a76cc6770dde3b2e3168e9f9d9e19dc00880130676152c74f86d09d8f06d4005965d01ae3b1c76593cf1db13b3e05886ac9cc7015c005930501c63f5202bc0811ffa00b402b84651cc63bbcb274ea783260124013405780ae398e0168ffd01c6117c7e54057805a038c76780e300ae00b47fe8e6300ee117cb284e639df2038c02b8ee91cc64aa4b284e639ffa0d341a18ea71cc53ba677c85f12552035c75f8ee900b64d4277cc0e300ae00b477c807d069a0d0c954824d1cbd3be603e96352ca23bbe22f8ffc9dd315742a9854b0ab25992761c1492749015e0168ec300ae00c40718ecf9d563ff202bc3491ffa051c0a6805701c6117c05a8ee9041a088444a8ecf22f93ba674c8eaa819f088405a40579ffa0d240058057258a3a640718eaa80af507c0a6814900ba016c02b8f4f019e3b1a767c81903153b0e0168ffd01c63b0c22f8fce9d873ff4755834900623adea2985f111d64b141e54eab88be11947c74ea380164aa274fc1190aa60d0c4034e998be20f2a731c6770c6e1bc43694d73a5ae1f9a1a4cffd069200b44f3c04913cd0d261a48e8b03d63d0a504cd73141239f26b9cd731eb6076479d4d7383ce07cc7964a099cce076c73149e78c1a08840d74349869201b4a418532869335cc4f38a09011e051c0a580410222044c1a4854b0ab210d421984df1d3e1d0ca5f834d068609240a480cb1d31279e4f38d729d4318bca084e99a99a07a40ea8f4693cf39b41a485530ab23a647558433085a142c7508eb71d4601bc29981e913ce3c2a75bc06f0aba154c2a585590a6607a44f38f349d4701bc751853303d2279c79c4ea3829a052c0378195004e13bc0a3814d0a6609cc05a86a315a53a8675081dd1d453aae1a48e6d1d3252540ee860103d23b3c7964ea183ba3c3274ccea1292a3a647a34ea19ef23bbc78785530a961564219842d09c23db42858ea11ee13a667878065031a3de477785530ab2022c03580711d86142c7b884ef0c563aac22b84651eea3a6420294669d573de4777854b0ab213847b684c707fe)))) (q (q (ReplayFast.packedGroup 6 0x3a8c063801f00425c0a573d6bd169d2b8e1b88ae693f70e44b7f4989ae72052494f8bfd2e660c5c1888177131227ecadc8ae293f7052494f89fb2d7b09cc5fc49fb93f6343a4c4c149253e5af44c689892e055cfe2f185e52e055af63fa9299252e2ea49bc8c1925222fec5fc875d0c9648ea666d04d03c2421260ccccd183224c41b396bcac830dc4b2056d584f20baa4fdc7d904020dc44fd96d515cf069c354822495c72b9c5719702abb301b4aec56eb86ce5baab8ac09f2e295afe1b3856d2d7d5cf63798438ae7724ac3f45739969e096c5c0573784360d4ab9ac91f125a3de2b99c37107615cc6317880aae5f1d749cd572d907a3cfab76d6ed209952762bd949c9a433484770572b9f123fdc0fd8e8cae5318f403a81ceae4f40b488e81fb21fd5b5eb6b90b6ae4b19ac9bc862f10095c8e3178794ae430034062571f8b220e447bc81212d8d5c761c69700ae370e3cacd5719853a0d4ab8bd193209a07bc8b7571590423cfaa38c06b28e15c4e036813eade35bc45dd5711807e088ab20d641010d5c3e0d282251d9e088ab7fc201048e4a7c05b86af2dfe3a4ab86d5a32bae2012b85c06d295e003c09f5709838a0922b83c24d048e18e4b82c06f03a15906a189640ae0750fc36286c9283659e63ed9678ae031ad4b1f96ffa4a25742b6ac3a32da95bf63be953cadf713243f256f9898a46cab7bc3712d6a02cc1548222adeb4f34a5756f3874249aaa1fc69d287d5bc61378b4eaddf02b4111551d87421b2cb44966ca5a715eca8e41cbabae4b4c0e580790a1d5bb682081db21095b6e13c96b724da1f6cb6d56eba4d2498cb38c0f92ce11fe607c87f8add315dcad556e797520bfc5a741d38b460e940e956e586b61f92b71c78f10155b8639e8fcaadbf1d647c556dd8d423d1a3fcc09f02a10cc619887f8adb709e4936839b0fba51b2b6cc6350f395b5e068905cadab1b3c3669678ada71a8c1134f1da6be1b0c78e56d1a4f20462b44c3a30d9e092431e952a83a7074cb44952aaca31a7c9a256278d460892abdc5932af533366868ccd2ad233d2adcc6cb2c4e5b44adc86812ca15b461d082010d965684a95940b253d5b3e3a087cead9b53dc49c56cba5ca143ab64d43b0a1d5b1e9288164aa9b3e2caa68164ad8b15142aa8470ad870664b3d56c184020e8c3658f232cda18f494f52fbaba24bec74956bf8fce4a5479f56bda4b620f42b68f3f0fce027c3409502ab63150cad856bb867e0acab5cc7dd040a0d4ab5bc371034e1d0415a563f8b2e58fab5ac0b32ced0cc6198823905995ace1c68166ad63052c13d926aad5f15b41b396a502a95a0e0619682ad5b466c8aa82c1238d5aae3c782ee82130424afc56a981720e34a7856a780ea0322b52d29524c5537625294dcad47138cb50c7150fc95a7e03c81cead3b59d4423569b8e9a0adab4cc1030212009ab4bcbfb06022ea23dbc7150f6d5a562bb9590ad270f4423656918e2a1e6ab47cfd509c91e6e1b9879aad1b19dc112568b86e20d1c14e8222a5b304340c341d383a64b6403a8f16a86b172ca1a5689a9b64b6403c8174ad0f027c79f54958d525252b42c3d32b75532e1a38339069a532ab41c0c1004d5a0613e8712acff0ad415b804d035d59f613e873126814cee3bd933aacf709ec013567986e249ac944827d0bd1528e2bb83d12946137ab3bc57f02b959d641e949aace7279c15d56718e2a0aeaa87c78d2a1d59be1378269194559b61249659049959ae2238449041559a61038250a9974a24a658352accf0124a80566580ee10f2b2ec0752815596603a81d0acaf199c37f56559d4617a401080c8aca31f6406583a3040249d4ad093a4ac9f09f41a9563f8172059a0b0c12102c158f62e785cb0f3158de1a992892c6b08142f4555386e2554ab17d4af05e9589e1b887d907461b2c100929f2b42089414b940b24d6154c405560d887e10dc02294aeabff52bc78b55fb803a04fa65ac26f04ba32d2aecc06b1e2d571e2d18184ab77110421b807125b556d603781caa4eb08041b8802b24ea088aad7c0b3030d56461e88468ab1702641055583817616540b3555daa7a3bcc9af5553844a550614b8352aa57168c1d2880aaa3b04340ae55138d9e17a2a87c7870bd153fe1029518a9f70dfc93e54f790460eaaa78c59102cd53a692a838302cd537e1bb80b30451535e3669518a99b0ddc0599286a98b0e741a954ab824252962c88164a9471554234549d86e20434059815ca93715b4af8549587a61852a44c3d109c951de467856d252a57c2a36c5e928ce071417654678eee1e042f4545d84f2535aa1fc371034e507e1008224a8371b1436485e8a67f1f5499f4fb58afa3ed27cbc57b1f2d0b4e20082d29df3108c77c4ec38c563b0aa0bc35b2c5d50462c395fea7d7016cb1e53dd881a58fa90cc5ff24314f5e20994a49db3105c76c4f8f8e863e3a9d4c38f2b693d5e2bd8f569cc717bc7314c178bfa305a9cec57d2c194e6e2cb958288e7108c239538d80ce53da9c1c03d29e100ee01d94faa6d7149ca2e531b80c2526a258c3b909613e2e2cb8f8a9ef30e2c7bc4f4786ea3d1a79fc3671e7d3bbe0388eeea62300f4a8e52f380d2550296bc5692b754aa63189416a4af10649fd51d58076527210ec0490439470e0f0943e9247019c491448189021b8431182370cea) (q (ReplayFast.packedGroup 6 0x640625837803a005c06453af80ee4ebac1ac77b27bd60ce1e884aab06315dc2af845309cd38e638f8e38b02f1a041135557870e555a385c70b0e9d5fce02381109bef1c4425d82849ba70e541b597f28e4f1d743934dbd9b7a365cc0b8d909b7b36f4c0b8dd29b7b37dc17e8dbcaf430e14bd0582f897a1c4a116c7cd045a1f3ac16d82901c2038c80f582ba21e035c83c5829a192037483c52fba4aa24b497d580586ae607abc9c58f2f2549a6934926301f26012a7bd7df252a4b5a49cc367127123b6476868a927324c449c828d29ed609e1cb831d0761609618a83b0ac7715e4b1d52ad81fe4ab2c11c0c902e9608630f945e86630cc448f581f870a607618383aab0370b247c558198d3e1faa43ec75d10f9605e17c83011b65374e1838dd2b027125c24157bfab4e3c829cec3bb077e5efc9ce55a78afa604a43ec38b05fa09dc0a285971f164e6c43e8933016e07f443695a7048d60563838794b0271a9439c87eaadc70e7cb7154d58afa4d143f786930d4a5352c08c6310bd1603e35b8486b01b0cdc177580b8e761faac04d11b012a601e00580c8ae9f0e74ba758058e2a4972146c367051902661208098b0071c543e358018386091abffc201250e5ff611297fb80925fe630381b0afef0a04bfac72f274d553692a892d2a9a0d1c97d57f384024a4c498884725f55fc63408700afdf49fc946959aafdb1a042365693894a5a4abf5d0f90aaa4d72bf4c3d70c295f9e39f872f2a25556eaad927eafcb18ccb2c57e3a4d245dc1479262afc31cfc3e757df86be15ac07f8154aaef15b407f9576afbb0dfc1d5529386ce15b441e925b25254bee1c892faa9570e24a5557db8e3a5a92becc71b2d495f5e2e5874ea5273cfc94987e6aaeb15b4aba95acafab0e2cace57d380a253b2148c83f10d20a42146c83d24b649a41469262ab4b04842c882cf2b4a0592be8c19d22ed4ab69568294af9f003c00b8086af9b1cfc2f450398ada0d9c81c8f3eaec308a4112924780924c3a726d2471d45390e1e083bb09bd373e024804705651cae3958dcf1ba91cae3958e4d0ebe3912395c75d0ed2390a393d761110116ee39585bb0e4d5f2e1c2959caa271b34a8957c9a74a01dc035843aaf8f002c08957c5856e013415a57c38c6a092abe0c79723b15efe010801301695ef62cb839102c95eee1ba87490af21fca749c3911d255ee61ec810f25b95ede2bb84710aaa139abdac3fb26215ece5fd8be50a4a2f2ab4bd69717755ec69e6936cadcf5b9c5dd57af8a9a05d2b34c5d90c6a59a401357ad840e02a479b558d8e2a5632bd5c42d23755e1e35780b7049517762ee85d50f31225e44b9787169d5ea625990f987a24b72099c13321f15e9e30486acaf4b099466e57a38c7a1e62bd0d6cd0ff95e7e0cb819504915e762cf880aaf370dcc969810d2ee90b2ead282caab0357441c885972b013b1e1268ec704915e661599773035d5e5e03593a4af2b183435657938ed21ffaa36c2790e821cc4a3653fd8fba4ff2bc8c3952ea55e3e25996c78aee0f4426f42c7925a5b1c3ea8389028a49544968e93058e02dc43a81fd049904b6099812d004d5e36bc28079048d5e2e1c49582af1315dc92e42c78716165c7c582c702c9556e48f85932ab5593e3ed964eaf0f09945b45785849a091c31c81d0aa530dd4ae153158aee4c5204cc0992a515e0ea18803f002a02d26b2d2890b02051c8b68d650cee4d7abc0d5d9011104262bf837302115dfe274943102b95df641e95f08ce71c1c339874cad570e9409b96aaaef722e427b57798976157abbbc7430f355dae3a1857b2ed55dd6bb99533056555362cb839124aa24b4aa652a3873e4a8abb9c2b30c220adabb8c39d05d95dbe13c879aa98b09e4a62576d866658fabb5c10d24b90cce4268332aed30ad4306967eaecf0d94ab5576587620e5c0c057638afa1a7c3f95761925a3e2abafc07302710cc61c3892d10d60cc443a575d80d6021abadc5a102e95d6633387ceaeaf499c931575586d25bfaba9c36907615d462bb8468ae9f168409b8174ae9b18ec3ca573b8c7a1e52b52d6a5293540e6421973a83e3410c81c81f120915d2e2ab854909c15d261c792552c7d5d1e2d19278ae6318b4b9857458d4245b2ba1d27b07555d0625780338b2200cab9fc65d0df555c62c9957091db23d447656d180d601bc123429f868e0a7c1124d658fae54f49af85a30c6a5b4265accb519ba096c6b2573986e20ac4110815cae6f1a84ab6d56d0761225e44b83711e655cce1b882972e6d5c461ca83b0addf0dc40d296eeae1f17642ef86d0ae070dc40d29710adff0e641d856f78b4204d40ba49898c6619aa44bc9892e720e5444b56f183ea07e40ef9190ad8f1abcae856798eb64e6ab20c36724d156e625c87750e625a02a98c3910b2e5b1cae84c19886a023a4c4d6f12e720804b9996f713112b8e84281ed208126260c081772e722624b99953106220c5c0ca820117fa2b8c31c81c70c664ec4b208c190d461be260cc5d9040256e4b418c192d623a340fc8ff695c7052410093392cb20744b36817500362b8cb3c85512d7b19dcaa94dcf9ba61d6c6e75679acf24e3a60ccc191a1d54c60a482010fb25a2493695312cb201e478b55b98baa172c1b8970e93135ce4100929f048e26240c0814715ce50fc36486c52e7e) (ReplayFast.packedGroup 6 0x63b65a899230d122cf21e2cd0b02f60f145a84d0b86d65bfa1e2cb1f169203345ab430f8f7a1f0433286070cc21804302991d0bd61e7c1e2830f15ce63b43cf83a932461a245738d0b2adb0dacab64d0b9936327c28d85772ade3282187d1eb245e649c8f58723239e460c1d4803d061e06821e2c7bd0f82199430386610c0a64741d485eb0f3e33b4685992523d664a467f83c5230648bc8e78723324164a66768d0b324a47ac2609927a30648bc8e7803d2a364ad695a83ceb24b148428d8cff3232341ac91d23f23a246248f8828b007a6486187951ab23f48a426291f08b774e542dd591d8f7a1804c8a8b54b23715c49f485b6b23315dcab75917a2f60ffc8bc591586de1fb2c89c57502b964462b7925cb21f15b42d392bf24c54ffeb2093ff02c964361ad8f5b1e9e234c46e925b1046642eb7287a507554dd69ba96e4b2131a7cc0557bfb01654f434997beb20f0dbcb28590587462012c81c19d22f964061d498a0b1ff18c41f858fd8d265462c7dc6a50e8a1fcac7cc3912b3563de1ab981cab0f02fcac358f58b0a14742d5587386be0552c17c38f1e9d0b4e02e82d29e1f07cc78753dd805e4f729ebc1e127ad55ee1bc987282c30e240b054d78412535a7c7c38f2af5305e1b98f8e807300e460b4283850660bac79c34d00561a0419d822890b701a442d4f43af3e3d0aa71c11b29c5246e1d9891a9ae715946b958f186e65a64b6182baae870d64ba1559f8b12567c2d558ef969663b62908b46b1d7479c9069063082641ea9b1c52726c563a615a948f0565639e1b287e4937315942b389b8b1cb16242c58c52ae875d0c0ab58e3936626e438d89b6991b16242c585851919623e05c988ea6ef162c9bb58e180f21902c6fc83d1e7e027c1b88229068e3df2b59c0b92d65406606b80d301b64062808c0e301c2404200ac015001602d2c6ec63f0bd1636e07080db01c64042c6cc16701b616b2c6bc391267d40a6604852717a5406e80d902901ba4262c6ad2ef0a1162d60f981d92331411ec5a907b03c2411a80dc0d301ae406ac69c5550a8e138a7a5cf4b0b59567eacf88d0b1a316ac45984f8b19f1624ade58cd83aa07ac82258c183266302c65c5810fe563261c2933eb18f0d1c13c966ca5a70dcc96954a1896e5282b1bc27d2c6d53160a494c4b18b27c412e89ecb18734642938cf2b13b0d640ab51e7b13a479c20191fcb183065c112589d881e106c8ee4c5598aa09bcc4e58bf8d0200aa60ecc130a4e3072c5ed8bd03ea07dc83d58bda0aa07e48e4505783ee415ac5dd67f0bae1d32c5cc6030c0e0ad2c5bc5632c2562d60ef81f9233962ce30283da9be71d743b48df2b1632edc28a8bb8b15f2fac28a8bf4853f0dc414f56f186ea58543f94f4f8b123d3a821d6f120ae07840fb9042a0af5bc482481dd20ad62b61b996c3056e0ad40c99698b15715fc2344a0784d2097450354a184f65282c52c60d2a8558de39b93a6abe73f5427082b109bd55061b89636986f15942b38563186d48368fa920d081e41caa5bc07129e945d62c595f302c945ae2918b10a2cf629428e852317c50a8e1519540a07b1f6413c94b6a07716142d541fb96862d4c1808b4481ef05ac07b41f1a07a07ec81d81db03e607c20fdd03d03f607940f8503ba076079c8b3503da07a45ac0eb81ef03e145ae8c881d920ad40f68ba916b03c640f2c54cb470a4e2d4ac53c60f0e9962965f9851517d1628e1a38339057562862d28186b13f181ca4c56d580e601d4b6a589d84d23112c42d885313959ee944967b06a56276c4e825b04ae3262c4ecd1b04ca32bac4dcb370a462cbac4ccf4106b649f2c4bc523169562562c58383312716b4422816698ab312c1328c54b12339d40b3588f871a57d2c46cbb70a462efac45cb6d0a3a2d9a9b5d36b17e6146c5e7569b856e1c1cbb9969ab11309741378b3eb10f232c2d7588584ba09a45ac58838b0a13dac40d0f720aa034485955fb802a57eac3fd7df27fe52aabe6c72f2f99602e2bc980ab0f30524c3c8174b02f027cc0b587d8e3e4ab2c22c71530894dbe13b984e85ab0d4c16a82469c731b3c3cc4db58c221d3a6d4cda91c7236d26d4c71d1b51214e042885326dd5c860359721011161ee3088754b0f30b941a94d65874a051c3ec837b1ac961be1d296fd2bce04fa172c2e530dd5b5eb6b90fea50301ac9405807801a601ac3bc00d0016031ac3ac1b1002e173c14258738d4e1ce43f658718b3e577aad2c38905f609dcad2586f81e25e4e3878284ab1f09dc1c495a4a75b0e2c3b49793275a563ac36c6090ea961ae32f843cad6b0ddcb5a53c5824a4f140e04f938af60ddc0568f92b0d30dacc12586782ba54bc111586583b641d2b1fc38b2f25553e1c7963eaa9b16849ef53bd873655320d5d54f2b964ef47dc81ab2f6d36a638d8da8b0c713a40208017022d61863c1813ab0bf0dbcc12585d84ee4ab2c2dc36f2c7561660268222b0af05ac128585586b61f9ac29c775097214229bdc63b26f561461c483911ba9613e0ff835d1025613638e87e2b0971a8ca6f584986c21fa2c23c0172749611607c8294a9c30034a70582587266092c21c0ad02b961069b487549e670de4799565f86f2597ac1fc37906a560f62238ef2b06715dc238983308dd5fa639f97e8a55b0d7c95697deb0774ffcb545839803e))) (q (ReplayFast.packedGroup 6 0x16fc8e891d713ce45dc01e93e1112a20642fd8719033a17140d0419da3ae279c8bb803d27c2225440c888b0dae18bc0ce9511232621448e993cf27c646ec032948b0a0e0f12428c6770dde394c75f97aa8e334e0c2e2c1d52a22464a2dfc7c10902471c35887bd23ae46cc2fd91cf1b8a1e7c37583c7111e224447a890910a21a2c2e28729050e16fcbfc91768b7f1ef43e091cf1b8a475c8d985fb0d6212048e383c7111e23d437588510d1616fc44593730c5e4e0c0ea919325de5c148a48783271a1c62428c20d042255148bb44818d621f043de91d7236617ec2dd862f086a19b437a86f323a2474c3928481216d1c9601b88f924dd120601f8eef29ca46ec87f944312061202358c7c12366473c31783fb32611a0e8f283ff23f50f168b19149078a44f22ddc665011e0c3a1e2c03d2a350c3e30283c523d60f1483f87c10cca1a0c1e291cf061e181c3de803108061e7c8c1922f10e60afc70643c5861e1a0c61786050c02181c33285eb0f821ef43cf83c50d621c94846904120ba00f4262828b0b76546a392c7bd0f8217ac33286070c0a30bc341830f0c020f1483486b1881a10648bc91f323661e7c017828b034221cc4288855057e1b5c48487250b82478448e943b232a542c8a543cfa72a06821e2c3c5211210648f843c58f3e0f142068419236647848f99179123a00bc8a58873057e0b04a1d9194878b1a24820908d20d21314759803d25690c3e34186050c0e19943e0862f0d620c3cc9298ed08320ffcc9790410f06075cb8b907100fa0742187c3c50d621814303830f03d245e2187c30f185e29bc34486b10d06181430386650bd61f043de862f08220ffc91089210f065c148cb91ab22de24740388eef2a2a51e453690ab21d244f4032918b006e0b0411d8625079e4a140e0492187fe17aca45993512424822537c6830c0a180430387c10c5e47c48c483ff00de0744902878329151ac669d8682861f1ac4ad3830f1781068e01e81a294db45e48c684c52305203618297d08d070c3c3328683101a569c6f0480d8d06199435895a719e11ac61388c2e8d0730bc18786050c02198430386650bd61f043de862f262e1a0c358880d197e384417f8d8e901b1ac431787bd0f82199430386610c0218141878c2f262e1a0c4068cc705f246cc8e891770d123a7a406cc2f0c5e1ef43e086650c0e19843008605061e4c5c13886828e33522c8dd46b1985e18bc3de87c10cca181c33086010c0a0c3c98b86830efa1ac41388cf28d631ef43e086650c0e18043028c2f0c5e198418793170d061e0c358827119d51ac631787bd0f82199430386610c0218141878c2f262e1a0c3ac86b104e232fa358c6b104be09ac1388cb119360ddcbff46b1870a163cade82711272304a341cd9319ae1df42e685eb0d06378c6ec92970d66462c14592428d07378c5378a6d2366475c8e891770e321a0c988888b101a1ac436891d299af335c6c98db905f6473c8eb91d122ee3714344828f1bb634bc896992d0aee137c23880ef01665fca98bcbb3050e17ac3ac8e11262e2e843c1877d04f22f245e996b7056a0e142c78b6106e61fec3448b0d1262496c743531785fe2d1a708d1b323a245dc344803d262d30be3308665185e2f32706d201123a50ec8ac82c1234130be3308b510cc20c3c6178bbd05fe2eac617878303d264d26eec26316d530be69d87bd0f8218143328661061e473c6ee8c2f1c1a3716b7c91d69a771f043328605326d30be3308b510c0a64ccb1287bd0f82181c15c810d0cca1984ad3956d239e18bc8d9835b057203e4c8c8c2f1a765f7493d96409a7734ec6e287831c2164661ff841923764174046c071011934ee69d8c050efa2eaa69dc4eb0b9e1fd43ce82792d6e0ad4c8c91bb04c60ffc69d59338cc22e5c332866132662f32b66d6cd2b7964ce330830f177a1f04332860532660c14c9bd1cf0c5e64c48d959358c0a181c8c19179322e1064a459040b26719845a8593187fe106482e947f2375646619a8337123a3f1c175556d8cc2300a82cc4c520b10c3e3de87c10c0e1984300830f323255b2c93c0f909c964762c585ad267a3e2aab6d56d322a64741338b6eb23b645460159198f7a1f0433286070c0a0c3cc8c808f31da6494262908d231a07bc8eb5919b23a0c3c30286610c0e19943e087bd324e6462c92d92520d16466c76991917cd64bec97904103ae4172c97d71720d23f1c1ff9070b233139407c9919179a2fc428d8ae702fa05ec58b8b350ada0d9c0aa883b24aa52ac5d5877d180a0e44ac18bdab25b15542a384deb25715bc26f991f8a9a16da91fd91f247d649e332808eb2472f9c5fc85211799647618786010c0e19943e0991d3246023c84451ab807a075cc9591ab10ae131444983ceb23b1f043de85eb0cca181c3008605061e649cc8e592b8346075c14591aaa32f645c8cb81d723753d2e1c585891e9564a62bb84deb24f023cab699270d12020c834904120ba4234490c03d098a0a2c49059278d122d82c92d17903de46ca910d17d23ca48848d3803d098a248649083cea34f45f4910828b238d46268e8918903ae469ac91d18903de4742c90cfc70f0650eac8ec30f078b181c3e083c4b1db473c8c181ef20fd0f168c181e9239d0c3e1d486050c02198430387c10f7a1e7cc8e830f078a63b2be3c0172f8d) (q (ReplayFast.packedGroup 6 0xd442a88549032617ac32385ed0c8a46ac9bd8f551f520d141a597d32a4e3f4c155874305da3dec7f18d5d858633426adc18d1cde470c73f8d5b11ce39da6adc41d1cf5239e7ea834f067a070622b8e0c831b0ef43ee834f0ab61f6c1a88551068a15243ec834b03260ecc7ed85f1083647448d5937b0bd2185c31b91d300aa01ec03b807107de398417a82511cb239a47448e83059208ec0c68d5b1ab235740e086b90ec2239a8e9cfdb08360fec20b94f51cf547467ed841708360feca8280711cf53f6e8e18fdb1cfe0feca5b51c38326181c8624fdb88323f6a76ec05921513abe75794211db946ae3ee87db077a6372110c7dd0fae5e541108e55006e3a628d3c7db0fb218f4174879ca32f1f6c3ec863d0f2545ee7ac83bd08361f742ad83510aa215240c9917b1ed24dec30686111ebe3d9437492570f5a53228bdc41b0be200c43ed87d70c361e9cb21946911d63bb496282a922f64f84260987b1ec946563ed87d92e99458e3ed87d722c546363d69364a3171f743eb92411d620884bca51899f461eb47ca517b8be2106ca044fd18dca1942766d1c327c63f447d595391d993f4e2f685ef1ff6115c7e951798be21f6c3eb82ab0c221d546da84c10f3e0f349558920a2c70aac6da4fcd81ba3a9422c80e31f99377e3ed87d90f261e5427582bf2201371e994944a9b731d6c8074d939b8e36e46c982fd1bbd4406a1b83c4a18b1f743ed83bd30213e363ee855b06a215442a48fa51f1a0ef49bd4d718f663eba6b7cd710d6635ba855c7d92e1d3d567aa8f4d08ae3d7a854c41b28c53dde2f686dd0ca13b467ed840f1cf53afe7d484031d1939b67368e7b1f5e100c7ca4e6d9cda39bc2068f8c9cdb0ffc20c8e729c9b3e243d4900e9c231e9c3d98f849c1b11641144de38fba1f646f14ddb9bb61b626f1c6370db137863d487a71ef5376e99582469bb31f743ed81930776184c2f44d8f8fba1f646c78f491ede187ca2994391f021b6c7364d8f877a1f742ad87db06a215442a481931b1e4dec2f486170c6e37647d08fa50f524cda6ecc5f128a619543d490029b8b3fe4a298f9c9b1f18343088d8f0c3e3d7c7b286e92805363e99a949f1ff534ee69d93cf1b8a1ecc6c74dc59efe115c7bb4d8f9fba115c7e44d3b9e921ecc7ac4d2f9eb2470c7684cd78be217bc7d14cc78946549a656c36f0fdd326e03081e10466033a64ac211215130be03794f498270c5cb884729898a17ec3944a6f89da189c3b74a6d853a54fa490c61f0ca9033e30f80ce92130e142b2990c920f1ad499f4903893e02e447b48fb8d461bf247cc3650d1235ca47bc58b0aca624a45fc58b1ae522561b59292912302ec24a9894911f0dd42b995c290e30c04bee48558732201a2fbc0310bee0f32429c21103d6214a2e0c2ab248d075e0eb8ec28a5f205427785c10a5e1ca448388be90a30dc493596b90da51c0e428887120e106e606b910081bf215483f403587f616ec317866d006a004c005801101be01140dc9921039e074438c94670dea1bcc10495188373067401a80df009e01143de87c100a20ae4025800b0b7618bc1fd866d0d06223c37a822703721c0c448908d21120a2c1088c94912313fc2068854911f0ae41fd871907ba0fdc3c18b411686469c706841f211a0a2c82047198e32223c90084092429223e206841f23f51c6683f9079080a41c2381d041230610348bd4683ae2e078c0eb904081bf00d4005862f07f6037c97e84818d0647ec8f084112401037e01a80df007e16ec31783fb0cda1bd402182270f7a1f0402082b909ca002c0ce81b90e3207a42408289051644ea240ccc1192a084491f41b98c5e4bf206fc62f07f600d4005885109024bf443840358b7618bc1fd85c501be06e43cf87bd033a00d424088712a2a035c3814871a3c210649004703a232106488044818b7618bc33686f3033a41c4a8a908b205a08dc48e90372afe4b943c1904d049632b20dcc1b920d241fc2089078837306e420f841923c906e68f584152429037e3cf862f0f7a16ec0ce85c5006a0fec336848120fe480406f81b9091a1bf4a9c850581ae446206fc45708ca485406f90d089030fec2dd879f0c5e1ef40ce85c5006a1c0c20f888f037316ec1ed85770c5e19b40ce87c10f7a1e7c0dc84590de6112c24084ff81ba4312240c5bb0c5e55fc981877509fe141472641b98c5e19b48fd84810dfa247498981f52a724554b56919b061a443c02c8871046606e2381d0710e06223e22b846530591c0e2dd862f0cda1c0ca9c86f3205a036c83c47038dfa1164a8a901f01a640b201ac3fb0cda1b6c42883bb07b613044478405081a423483c845908ae1bcc80f90892116084c2fa86750d1623dc47d8909103200d482081932ff206bc14383710e5208a43819634911f214483f8409242a116442ac0dd21a12146428907f080647aa428c3ff081a41a2341c68323d60ff490a468387ba10143414719b22e460a358c44708dd17161fd808e89030a1c0d891a6833b1f040ce848120ba16fe219808e890306743e080dd216e116407191c6833b1f043de91d7239e1e7c8d98dc50d62067482e925711224bfc06e80d701c642dc87f91c7012a54548dd8481284e4522240c4ef0a5d0f163159396833b1f040ce90b7090203848e3419d8f8212048e386b10f7a46cc8e78dc5007e) (ReplayFast.packedGroup 6 0x3fac00183c90c3a0b4ca9788150f3e0174a348f0880bb0b4c30887db0fae3faca97974b0eaa0aac1e4861d00060f740c687dd0aa2155c0c98ef51ede01742858f1500ce13bca2c8ec313f2226c7a685e9106e18f4a1582c51f49017616986111fd654bc0c9818d0382000c77a94f907ba10f4737805d28b6209c9b98cbf28323e92169c3c90c3a000c7f581c107ba06343ed85490fae1f642ab819309be335c16991891f46195447488ef26e64c64a2c8f151056132477a94f9087a39bc4ff94192c920a1c1548fa509d63dbc65f830d0b964f52415c5570a92137c0c688f319d10b4e7f585570a92137c1e4861d000607041ee818d05a620ac5378ce9087a010c491900b254e1eb4474946926e65164a578ee694df13142638e8512463c12415c3c900063fac169861d031a20ac2628f831d0a1ecca7c93651e4a23a49b9945890570f247f585570a92137c00181c107ba0634674843d29f20f742a885570a1633f42778f110f661f3c68040038382000c7fb48158c223832001c00303f23a322dcc1f91d01000e00180911f1206340e08feb0086000ca9786111c1a07dc3cf8f991dfe131ca578f1f09de20542dc92b080073fac0e085490aae137c0018f991fe620aca7c8f1e905713141ee85510aae046c277850b17c5000e7f585570a92137c021818d0c3a335c0018fa310565164a578f249057063444c92c500763c1449181f71f05000e00181e11ed514a60f081f71e9104ae2768f6880073fac3d6861d0aae152426f81c1031a000c09594591136232429484c509923e9477a870514de0afc16297051ede172c297452989de15441ee85570a121f14718412b8aa20f747f585570a92137c00185090f5a010c0e0812b295e3c9c27687c50fae39247188723098a13246d882a91de904ae7f585570a92137c00187ad03821f2c0fb855107ba155c2848f851ede13b441540038c3a3fac0c6887f25de000ca2c8528800718f4b8282bf0aae0f742a88feb25de142c43f87590f5a12340c687d70fb2226444d92c5106e4bfc68280671c6613149f08003025538ce0fb8f6e9a0b4bbc43f852983ee3c42095c4ef1c6a14a4719812b0aca647265fd3730dae1f743ed87d913ea33cc2f4863d0c6a3d347d093990d7e4bca569c7db0fb218f416f8794946f019ca4949ff99e233a43918cbe9247010c15497cf022d0f1e2f887a10c9e23ac96283c691e753e421e45fb83ce3daa297c04d2a410f267fb81c191e6070430383dd031a1f743ed8551068a15243ec834b0aae064c29787590a1217ec70684df07923e547f089231df6548c7bd87a503ea346468489ff0ed217a4668863305d9248e313805d0fb2132c8ea888b26e6248c1f38f1b146e34143ad8d00879323cc29781c10bf615441ee85570eb214240c684ed2832226444d92c525fe2b4c1e487a324ae51247b795231de90f260e0852f0aa20f7447985570eb214242fd86071c1a13b4569941911324b140c68fa31f060f24a9184c71e092b4e3d581f51a110f2601883c89057131471845fb8c0e1f743ed81930cce197c2f480132ff215441ee85570eb2142441584ed09ea3c6c51b8e59062e17ec7bd4a3783be07d47ac93f51ef520ae569827313f117ee19e8345076217ea297c8f30382181c0c687dd0fb60cf41a28193146e199c32f85e91d46004cbfc852f1f4a1f041d885fb1edd14be143879f067a0d14018882b0f7a1f041d8852f25de39642fd81df1e9114be29785fb83ea3962297cf831ef63c442fd84c50a5d39664fe827513e120ae143879f00ba39640e882bf06263e140fa830d1056021272cc34f068a3da40ef89fd2156098412489ec946f07040c68a3707ba1f6c2a887d90aae3e94317938b1cc23d3251bc5570a92181c70684df03820f740c687dd069e1f6c19e8551068a1f640c9900f0c5e1e543c9938b0bd219acb1986f305c209241d88e59146e3d94730c1df1bbd39667ac81df318928de26289f704b628da70bc1e3281938363ed87d72a5e5d2c3a64de1a00254bc7814d5b9e0254bc7fd4c199f523fac9fd900a91e7070447986071d3606343ee834f0fb60d140c98c1913ea17a431982490c8a3daa60ccc190c66077c7b54c198c0e06343ee87db032625cc2f448f38c0e3a6c80346478c8e1adc35f8e168c8f382435a8e028c8b08d465841c198323a320c6c5c5031a0fec0e095271cd9103e2ad854908d6279c23441c18b8a06347368645081e013430381af0b8a06341a7833d0382356c7398fab083e3eba322c40f0c0e0fec32386710cde18b432289e711e6116437e4d5b9ab639dc2028e7a9ab710242068fc891e717140c68e6c8c8b156c2a486451faa11ac37a84708c8f17140c686472fa639b2323c5490aae3d4a322c34f067a3cea207c40f0b8a063473f8fb3081a3b42207c18d0b8a103c739840b1cf5103e0c6840f08463eba0c6c3fb031a52dc6ad418d831a470c3228f9923863f32322c18d07f61084211864511e607e432348f38f3e3e5447987a11bc2458c7f048f38aa20ef40c985490fba156c1a8861326f63f8a476c79f0f521e847b791631f45191e0c98fa91faa184c6ec820d2356185c31b86471fbe376430b8fd100b63f5410688eb11d223cc36b88ed0cea1b7434548ed87ba3b3422b8fdc8c8f3d547b186750dba23b47bb4645831a0ef41fd87dd0ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x11d43ac87d70fb2345467b8cb7081e1afc3bf8fdf259634443d6900088eb00047ea95270792190c09594dd0dda184c0d4851103c214a47a88f591ec6024429784771eca17ec776440f8fa21f5c3ec8cff1a2a344c67b8cb71a0e15a42c986bf071e12bc7dd8e510ffe11d4ab1412b8002184c0d485110792022c6ec97d31faa06342a887d90aae18d4284812b1f5e3f747ac8fe30d461bb403481e11a0e4e2468a875b0ed23dec6888313199d04ae2a880010c2606a428885571bb218d428483c90c86022c7ea83450fb20d2c09584c3081e54bc29785f705da1f2c37685291a2234246688d190d461da4920412b8aa2000430981a90a22155c6ec86350a120f24321808b0c2e3f540c687db0fae04ac04887cd0e99130e2a880010c2606a428885570a120f240458fd5031a0d141a584c3099216e404882ed0a5217bc3518fb71efe3d7c9cf92408bdf1f5c3ec86ed0a52341c6678d151a263de494687e0881f3bdc7808f07081e3bb22dccfbd1ff640247b2840f8d461bb427681e11a0d04ae2078ffb0d4604aa207c5ef0f5a1bb4095864f0d4623a47db8f5f24824dcc03493f082571bb467f8e2f03c204ac7a843c98352022c000840f08663fb44f383c8881f023c0d4c0e301163a044f380e11ca9022e0718e8d081e00046ec818d0006022c31c881511e61b6c0d48ec91f663d442f68c9a8353022c000881511e61b6c6ec86350c72103c30b818d035211e47608edf1daa20ac03485ed0ca623a436b937327e234ba0d4c0011bb2022c31a863900a22054a578345069e091c1a582f50352036c7608ebb05923b7a0d4cd5904b63322045c681069e103c246834503521bec0458815049a16e46bc825b19ed022e0018fbb081e123434086fb0352000430985490aae022c2138fb31f5e04c467b81f71ee602442978fbd1dee138c2fdc4c91c3104c6000808b084e014423d8130811752dc045440f8002038c6ec8617031a470c31686330dd616fc20745b988f211dc76d440f9ce63a0c734867508ee08d4a079398878f15441a287d90696155ca5782eb0a161e5a110c52f09c506a637386df1fdd04c6bae8ec880030004246840e80bb07dc7bd4043845e378a001c04300e2021a000c5b90002470c7fb40019f523f5c00080031f8a06a474640018b7200047eb81310bda01741109006819f079c06742218fba1f6431b86d90da208bc36d82210bf606348bd80cf80b6033a02ec3bd010200043218fd7026206343ee87db03265cac1e386170c3e186c2f486110dd21c9496288290cae23c4179805d1eb23f8c76e92ef1e3520a62fb8fea8e4b190c040972b031a20a44758d8f0cae437c97785f71dba3c6a2fbc7ad0f663e0a1e3c64301025cac09885ed031a0f1c96288eb28a10f1e32180812e560ef409885ed031a1f743ed81930dd2194c47882f300ba3f7c31b85e90c22306202ec18d026217b402e803124ae22241e38edd27d6035c85485f700aa3abc79245f783261844a9788ec878f3dbc7bd8f83111254bc778408b80861abc0c6834f0aa20d1461794e501163d44764825100da08ec6b681750176316a000cfd70b7206a47eb85b9077a186409886dd0d5e17b40c6834f068a064c0008e6f03f2194c47488ef11e21b5c41992ff05e60f1c7a68e5f0c7e50ec03e91ab057e4b6c30884eb1f463e548c494491dea03749ec804d1d3a3c540758f42878f08d478642218aa2155c31f943b00fa515c16f850d25b500067eb85b90c3204c436e85ed031a1c942fb89f91caa17047428001258a23aca29864f04421e7c3d08ad31d11000630c818d1cf613149f083c700023a249a892c31cd127e60c6803103f23ada2fbc9f9031a190cb95945311d64b147eb861902621b7435785490aae17dca3e8e5d2a5e137c34086f919fd27e60c686432e56514c47592c513f239ec44484c51cba54bc74249f9831a514c47592c50b7223c41798031031a064c60c8f891fd61844a97888927d623b68d58eec8b73000c7e2413180063f148e181311fda279c75280dd035239fa098c3bd0fba1f6c0c981310c6e17a43068ffe86a34f84955918c8263064c098822123561834972842b0b7108860f081f91cd206a621594b6826306a409882211ff2279cc528ead01ba3a0a110c18d28a623ac962822106a200c401b8e811dde3aa21a8c221031a0d440d786111ff64f847ee43518086012474080dd1d5108860c695cd00523a620d4c003031a0d3c1a281931f3a3e8430691ab1f1a3d3412488ed046a4c34658805b085639ba098c3bd031a1f742ad83510aa215240c981311b8a514c4f3860d1d5a46ac9bd80371ec6363c80191791cc64002098c8eb258a06340988ff913ce3ab401b8fdf11124f846f0413191d64b142f8818d0c321b940988ced085606a41108031079506a67ee8e8111123be46ad41318dca18641de87dd069e156c3ed8351067a15442a48193026218ec9bd95bf0c2208a47fd8eef1d023be47ee413191d21b5c4fc83bd069e1f6c19e8551068a155c0c98e5f0c7e50ec03e91ab2b7e06a496d82291e8604c428649f9869e0d14124818d1ed608d47868cb108563a32491c7dd0c5a1f6436848f38fba0d3c1a287d90da21b5431c824690573b540f08ec0902b01aca7343c981c23a92169c38f0aca3d3a0e0c06308f25132001c003081d017601b83ca8007) (ReplayFast.packedGroup 6 0x2a664a0848113452a4e1c28f4e94233dac0ec8e8c93a3125455449af8afe02cc23847cb91a6496c96b4725862e0ec22d3d33d0b4d022e56087cb011517be1df83bb2bc9022e2f784a3011617dc5498f3304da28422f7c5ef158e17641de801b00260eec3928e528c3f15cc2d9c59b0b6d022e0458ac70b66166ca5c45b38bb21744251866c811717dc04585df0ba20efc1dd85710bde11ac35680b30b662a4c577861f136916ce2fb808b0bde17442ef86ad077615c41df846b0166176436889af0b662bf430f89bc8b67274430f85b3156527464d885b3892e4d0a045c08b0b6605242518a9315162a6406689d08117177c2ec86d109462a4c545808b15312b1e1dd83bd1582128c21b4ac18bee25ca55dc5990a1126be54b8481135d28fe4ee80b9147d29be0f681d5233929561ca938093ff15cc4fcc5990b6d27de27a90a28bef004c1fd801b011217da4bfc20f2199257ec4389289207519426748f3a3ce1034211841923bd23b62cf855e91cf0ffc20590648bef0eec1de87028b670efc1e085b28bdf15c4b0c44818bde179c2fb83bd11ce12047f383ff1f81239e2fb83bd1fd60ffc7e24481877a0efc1dd83c1090216ce2da85b30abd17de1de83bb0bee123424045e78bde0ef41dd85e7090119e620883ff20d5179e2f3867912fd21ce0c78191102520ce1c689028bcf25e424685ef131a14842d788d324b60d9cab594f7029e179c4af899d030e20ae1b48c128bcf256424685ef131a14842d788d3107a496c4688e870d023cfc04f83672ad624b492a85e70bbe17642e883bf0bc60eec9ac8f8f08e2150cb2a8025003626744a389a9074a61bc0ba45ef8bde263430f89728fa302ec74947cb877a006c00983bb09521c9604384388cf30eec1e092dd0cae20ca2f7c5ef0ada1f2c33c89730776234c41e925b0e4a590479f92631d0e03e404f87150d025edc23684a5158209cc4fb46798fa219e441585ef0bee25cc2b683c111ce498c49488211196590407c90f9157621cc2d648e78fa21c544bf88338aee390a3e8c679105617bc2fb856d29ee1f4443985ad11a620f492d964124c613241dd91ea8cf317bc2b683bf0776150c2c188330bde17dc1dd83c10fa253dc55d86791c8521ce1de83c10b0a161c2c48aa51a3a2ada415c5ef077620ac8f247cb8f9616b2429c71b321d20ae2f785f7131a15b41df83bb1f4e3ea441592790b0620ce2d688d3107a496c79f8e87013e1a04238482b8bde17dc4c689730ada1f7c2e885e3077647ac4158577094a1d345638ae9155a47cc264924d25825902415c5ef0bee26342bb83bb23d620a6291897e8bef20a42da85f690530eec8f2481581f2590230fc4a30c3d17be2f789728fc30e141d545ef8bde12344c6861f8ae2187a3e8c89714a917be24683bb0f9617bc469883d24b63cfc743809f2fd91f2e2c389788f67267428e89848bdf12343d985ef12fd1ece2b685ab091a0eec1de84370a4625e44ce84930cce26523d7c49513a91c9641e925b2c82132c931467989c2195e38a80f92d5d187e1df83bb2c3211ac34085fb813e5afa2fbc3bb1f4e3ea42d992788bdf0efc1dd83c10aee137cba8846b0e2a1a0404f90388b7317e442942d985b251d2294c6770cf20932288c2c3046a06ea1e7c5fd007a0f3c39444c380de50f21e6c66f2e7a4de21e4c3650d1215943f343c7808a237a186c7ab061906a63d78872831b00f41e641318ae632b202ec05100023a54a77400180ba00047eb412b8efe1422048cf890f663fda045c6b3200d0006473800080bb0f240008dd90122017431e852901220f24321812b00025f4c3ec808b00ba04c43cb87430f9d04c604880011bb2017431e87810c7606a402883c6811700046ec805d0c7a18d431d80910792022c0c6813109863d247b993cf1f01130e3d98d711a763f7a098c0011bb201743bf8b5280bb024409583c90c8600046ec97d3031a15442ab9321026201747268d0919de11d61f4850880bb04c409580012fa60f243218091264237642a8855700ba3844294863f0a122fca110c36724fa3a1a098c091079200046ec82210a2204c4110809107920004309819308e904c67f584eb098604c223ac475235614a2288c6390a5108861e480911fd6384409580012fa6190c990818d07a233ba048c12b0352000430985490aae024411044c383520004207c427291904c635784eb02560f2432181a9011600046ec97d30c8204c420789e709863efc3d384f11e324cac357834f068a093476495b5046e0b749908d7a898713ac27784ed1e4e3ac4069932b1dbd103e7db84ed248104c627581a908ee11ec7df8ec909e24cac78c412b8792190c0d480011faa376430983bb0fba1f6c2a885570a22549c095938f0c7a1bb4a6e8509081e33dc683813108e9103e2a880010c2606a428885571bb204ac31e85091faa549c1e486430fba0eec3ed938f29ba1bb4028840f098638bc2dc8fdf03ee3e04048852f2002132478145b98352103c098c4770261130e23a84771f5e3efc27894af1e3111d67dd900309da3f7a207c3c90002184c0d485111bb204ac31e87dd07761f6c9c785510aae14243768fd52a4e190ca6e8e210fb238ac045840f038a37343b480e12315103e12d8d788257000430981a92a4e14441e486431bb23f541a7834502561bb4124864129ba)) (q (ReplayFast.packedGroup 6 0x22c4c68025003600844e880c7140a4ec42e889dd04c227222e8c5ad11a249545198a348027265400989790ba2022c4c68941011626342ef89af13a216b4468892d251626a24cac025147e0ef62d1934a802700943ac89c500260ef44a3c9af128d25661c98a0e928f26544d489472e3a25621dec759004a54ac4d4875d077926ae188931e8bb316249d443bd804a1d64a9589a90eb60ef22e8c9af1329004e3ac89af12a600941ca93b10402289451f899512a60dac2ec85d10036004c0e8816b141e06c411286ab04e626aa521c49f120f0e3c4834a2b87324aea512c395253d17beb7685ef03f2461a50ac95306d6609401285d9072a0804b3649afb20e2a644d78952941f0c44a8b495392a609944a649418ace2502501d77d11a527f69df81e903da07548c849f18cce1f324f6c1450faa0e44bb649c5873220122efc5890bbd26ce864907901a2443a4d8c38f0d7e02f4ab849a384223ffa4cec81b0fcd26161a789b292cb63348be45ef83d607540f690488bcf00041114025804a022c4c645df8b0e2ada1e0c369197d0ef61de83c112ca26142d081370a250efe8c381e122dd0eee2c487f6839f0e2c99f40258bce009436d83bd077e0eec4d889c50afe073cc55846b23ca47ec90d85df0c3a17bc4f3917c839f26c401289af0bce0094378916d039e1abc4f68177133a15944d149ed804a1bc48b681cf0d5e27b44f88a2b04d22a1a4f8c565267e0e14507826513e127b65128269150526c60128d5b153125ce83489fd20e11ebe1088e9e8bdf17c401e81ed2a19179e01283bf077612342f785e731562aa424089ec8bcf179c01286a30d0212342f781cf14062aa43d7893124b615943f38365092a28523d7c6af2ba21eba2f3c48d004a17bc34086a30bce27b40bb8973155215944d887e692e700942f389ed02ee073c48f892d12e6280e24a8ab692e71abc2c487fd070a25ca4d8c35b06ca283a2f3c0250dde12342f785a50bce053c24683bd077626c421b8a969363123c4d847a98f52280c9c8923a94071e8491647a9a3ae49143d4923893fb100484245a98b0e16a24f1ca4313c5276e2c585a8935726ac2408a02936f554c1d849b3800208922f1c3912b3d177e1de83bb23ca47ec200921a88bb57bcaf64025811600940c380250116263422e970f13d2177c69d81808bbf26dc045898d0ba2178c2be857713661d34c718523245d117601289db011626342ef85d9090227f4369970f15665814512836b147e34ec22e845b250d28fe045818093fb022c4c68a3f2e1d26f657e8481137900962ef85d9004a1b424cec94731ae26a2414c001069e0cf41124025877a009400d80210fb2292c0bb80c713fa20a42cf880102764464900923122b213d44ce4a4395ba5aa45214a4b81161f64ae389fc93b7022c4c685d90ba20ef41dd970f13d22b043358436933b2a9405d89da9053022c4c689e9077a0f043d9899d0b3e14245258828933b022c4c689e91339292e52585771a75292e045898d13d20ef4012801b07821ecc285878f027128fea5a857d1a7527a64f48d3b0afa27a451f8177153128fe4b68275039e2652392c3690e4927a64bc85a5128e02ec0c280210036031c4a380250732579c09d89e9130a259409090e293a3127c4e849ad935a120452149d5870650424e2c3bf07761bcc37798aa839f27140e783a9147d27165458d131516051c0e787d90afe27f468a859f138a159457a89e315662b741c1851d2821271654581470afe34543ec89fd0b3e26bc4ea81cf1122073c13489c493ab073c5458ab3155a2754552838331ea0d6c46988dd24b6208c7a096e5119a21c41d58a9f0e2a292c52f82f72edd33a61d18ce89ae34d3c1d54d5b9e664e7269dc1491a2934be4db848115e92a2ec8081ce936326c42408ab294e70e94af349f586d20c5cb7f48d7903e235c2d445f7aae6234a0e7c1cf13ea17da519c38d12b127d600d8021018e27d44a6825b12b127d61cc86cb1e4633a4125940b06725bfa2fbcf31039f25b42d185d90ba20ef4012801b00260eec010934b012603240e78f17295e61bc2fb83cd087a27d45198a8b017a3af251fc5a5030a009400d80210b46024c1d2986f304528162c3858b13a927f60a3857f24f127b624a89b093d30e7c18a877d301a60924dfc57709cd25ce24a8a7283e30c44baa40c592e600842ef8f33041617642e8801b0026073c0bb808703e226fc4f6985f0cd603144f4826d13f926fe7e5837b028e1f5c14d89be93db0dec0a387d7004a178c14289bf875a0d4a0f8c01b22da004c2c08f33010e05dc2ec81cf0ba206bc1bd83bd004a0eec1d8839903e2616cb70811702ba117c4df90430872394a4dfc9e913da09644fe41f18bb2174400d8013010e19ac0f889be818b006c01080c51d7a09cc51f49bf940a27b44df971d13f93476b5d83b0946b059cac180b9146925ce8b6801b002617dc0438973077a0eec21c86f52c8934563ec97469a271a7c8b64d0586f21a843f645ef8afa17ba458d7df116213424d7c3bf07761a8c4d74cfd8af233b635095d299d31b2c1264cd78d42507a667d2671eb933261bd815c997f0c44a684c1986d23062658c57d2a51326e1ba82b698b715e42704c2fa4f6055260cc27906220ada609c27906222f8e1c982ea95d3199c3804ac7a58216ba554c4951565) (q (ReplayFast.packedGroup 6 0x6a40488e8c810b403c7fb87a71ed615441a2834b0aae3cac28682f509e20b246e893c905861f1202cc057201e00047a285510aae01647fb85f3010a590c47486d703163cac28693d11f8e3daa0c5c057201e01647fb80011e8a17cc042964311d64c2c03d80911d1a00bc0c581a91ed606548d5860b134506a60008f45201e3fdc2f9964311d64c2c01781a1050e23c417988e90dae186c01a805b08e6517c78482bf291e013c3ab92eb0f8a05dc18d409180f621da042c057201e01647fb87a70c3600d42a88557084610747468fd700e251e422b82bd07ee401c7ff8ee30a1a3ddca2b88e91ed61b5c11d8061037901663ee87db0c0a3a8c97e405780b22d1c02c891d1e5600d417b80571fee06745698f6b00ca1f643ed863b0f2613ac18682bf1fd626bca09866f1e123ea42f5891a80b3015c7fb8feb0c7652043ee87db00e23a8c746860508323ea202bc63b00ae51fc7464057923a3cac01a8feb00023d1401781f300b2108c04288270dae015c3cf8ad3232a3dac15f982080af3fac48e8f2b00023d14017842303e6016404282f311e217cc4908043a5ca3daa01ac0011e8a3e240218e8d03de06a404880351fee17cc0f482e91f8a465448e8feb1e56108c02c805732423daa174c0011e1e3d120f4c0011e8a00d47fb81a90122010c74681e925ca3c3c7e241e9806a403c0f487c71fee3e240008f4500863a340f78f6b1c2e26d442e841b26163ea49b382c3a91e3c220f4c0351fee06a404880431d1a00047a28f0f1f8a50ec0488f8900023d1474681ef1aba3daa01ac1a901223e240008f4500863a340f7833d06963fac01a900f03d2402c15a87c905161c146cf8a57111a0f3c2068f6b1f523f1430291aa83d3004c01a900f00863a347c48feb00023d140f7802f0fba1f6c30181e90bd243143198fc52c723daa0f4c035201e010c7468f891fd606a404880011e8a06547b582c3111a296c14484191e12523c7d44035802606a47c480011e8a1f743ed833d069618bc18685bb0f7a00d42f4900b056a0a2c52440919f121e7c048830d201e1eac7f541a9885e06a4048c0911fd506a60218e8d085e3fdc0f4819505d23f148d580011e8a3e2401781ef057e06a4805860f1f52106c3048fff0de63cac02c85b88de724743e68bce885f07a40ca82e91f8a46ac7c480011e8a010c74681ef005e180c302900b1f52546c42b889324ae3faa174c01303d206540218f8900023d143ee834f0fb60cf41a582e91fee18cc2f486030c0a1804c5c900b1d7e3ffc112828b0422348a174c3dd03d200047a280431d1a1f6c2a883450fb20d2c2ab82e905de3c3c3cf938a85d300047a280431d1a07a41748e4d1e1d07a615f8f8900023d140218e8d03de0d141a58f6b05da0bac48e8fc527ee218417993dd1fd5040605d8d5880873e240008f45069e0d141a581e9008601ac037806d1dc6091c7b58f2b05d608cc080430d8fb61f64b91404380863dac9728feb0aa2155c7e281d7061a63547f58fc503ae0c340008f451f1207a48d3900f09da33aa186cfc51fd615442ab8e971e55075e00981950fba1f6c20583ff1fee3ea431986050bd1010e7f580011e8a3e240f480431e560c347e2891703ae21749858510861b004c79580651f120b041a2834b036a0bac3ee87db061a465431d842f006a16ec52d85e8885f3fac0008f451f1207a43ee8ff70f9e3b644f792111f510c3679581b51fd600047a28f8903d215442ab900f0a1a13c4a714043836a3fac0008f451f1207a41a2834b0086217c464830d123a403c17687ab0c520b0c21787cd19a110be00980011e8a07a43ee87db274618c4275876f0e0a402c30189ef0bd10c367c48feb0086218444e885f2632217498581b500023d140f48345069e3f14186842f200e0924288944326123b8a288c0011e8a10141ff8fd71f52116422b8eb5033e3ffa186c1b51fd63e240008f450aa20d141a58557201e0bb428482c31d8a3c24144830c885f01a431581b500023d140f487dd069e0d143ec863503760afc217910109d6376a217c635080a102c1ff8fd71fee3ea43798035085d06ee31a87db0fb24a443ce84eb07ce102c01a8ff6808700047a281e900863f1431593f725e64c6c15f822f25d23b8a021c0011e8a07a448e900f0c520b0c28881bb0086401a4dcc04126d926d61a2834b0eb20bb49b849af80023d140f581d51d1a130c7b5455b8ab6152423849adabb636746d049a9892a492a4cac3992f3920064008792931b01447ea950329d925e6338862f061e19b24b6cb4516a60c1c5a049539696529c5a7494db1622eea4a3c0130c1a591a299c0131d4e14ca4a0c00f27951ece24f8e028bbf03e492445d19f1e49449ac448186b221c2009c01312da09bc4a643bd8ace3d6c9a78020818b127c2d7408b89ea403a012c59b100500861ac87e080370e7c404401381162634062801312a6006c4f48f3315ea15942e8401b818a254c012801b00422502062c025077a004c4a9817709023ccc6978a15018912064d78953136a12047998aee818b022c4c6849f137226f448389ac8027004c2ef8177011626342b28561028e1e7c4d78953004a006c01089d1018e4ec44a387d924f2167c3d985af11a2495406289e2928f00944a980210036004c0bb8941818e4ec44a345df802605dc2e8c9af12a6) (ReplayFast.packedGroup 6 0x64124cec7d1128f21144d449218116201a48dc2990639245e2c28688921712ec097850c8be7007400b85f291e31e2c3c2808491d7566c927802091d3162cb5948b186f6160408595f8903716242b1881b25ad227e1008247250e251c111489d8b362152446c359185e0082445c83d24b649a226fc4e32c96137a443c59f100521fe2b985990b6e602c39d84572add21de41e925b2c8249cc3f24863a4aa4d62430d58726b1216e38e830726e9087e2b580ff1161016e01781d900b6221ca2f421b8436087c1a9482d8c5e1c3c04248278fde150c2a5880725120c32023c40709424e14a264013812a011c009481986f2597cabd92c70d2a0212045c635258e19dc04547f18efa3dc23dec07707e51dbe33b863701091ca69b484d50ea91bce47b83231ae51a3e33387c48d13158c2d5465582ce0026b2080091e7d191e1ea80af08d51916257858509f1189e2cc946a8c3b1e6481e87928027004c92f45fd80265efa2f9c013315917a600998f08ab7004caa0454980265bc2289c0132d851446009967a8997004cb4c44c380265f32096c013025911ce00994d4885f004ca3643f78026544a1e7c0132fcd0f16009968286a3004ca65434b80263c721a2c0132db50cf6009950e861f004c7a1430d80263c82179c0131ee90ba6009964685c3004c41642c3802656fa11dc013283507be009946683d3004cb1141d7802658aa0dfc0132c2d06f600996208377004c34741a9802658520d1c01325c50686009937c831b004c9d0411980264e3a075c01326a5024600987f08117004c08c4085802617a2013c013004d01a61b48d1c80cf167c3bd880280b315942c4899c80af208c021c2f92fb900f63199704807700041a7833d044611944c240398c8e35bc6b6403580023d1401a80431f8a00e47fb803d135e3c2402b8fa90bfe3fac1ff803b11164dcc02c8f6b00d20f149f884eb012203ac8074059806a010c7e280391fee00f47f589af1e1200047a280571f5217fc1ff803b11164dcc02c8e8d098e155c2a484e127ea021443f8f2b0116382a02cc2f700023d140ec94191ed6403c0ce8ad280af004c0218fc500723fdc01e80350c0a52648078627135e3c240008f450fba1f6c2a885571fd61424276805700ce2a3c44d85e9106e18cc7b581d900d23a34022936d1e560b24a1540579fd600f40218fc500023d140eb81d51ed500f601c8ff700863f1401a85510aae00f402b87c1012214247f581a1081a0ffc02c8e8c80af00f401c8ff700863f142a887d90aae015c0c68feb081a10147468fd71d4219c468c98c3094e142428f8e44831b3ea41ff8fea80af00e47fb8043006a15442ab8057061a03ac170850a80af010c2a885570a12010c7e2803d00ae403c0c68feb03433cac80783450696075c7b582f50592332a0c6c057007a00e47fb80431f8a00d49fa8f6b1a121d749fb885d261614447f5405780723fdc27580eb00ae403a075c7db0fb218bc3c9405780863f1401e83df0eb633e201ec0391fee010c7e280350fb2015c2758091007a3dac8cb8cf31b7233ba048c7c1201e13b47f5403d802600e47fb8091200e18b402b84eb00863f1401a80011e8a1f743ed87d70fb227cc6788cf327a617a480585eb0c0a3ea401e885d27ee0afc3b4879d201d024635781b5069e0d14124864480af00e47fb80431f8a00d46758057200e188c033889f10c60214a7e8f6a810b15442ab93f50a15019e1e283e71ed6019c9fa8f2a80af004c67580391fee010c7e2803500023d143ee87db0aa21f5c2ab862d13e633c49e985e9201617ac3028fa91d963c2401e8899078a3dac9fa84c30a260c3c569403d807a4b14985818d0e46068201cc0431f8a15442ab8feb081600e4807850909da015c6754039806a00047a2803903b607cc7b5887f1d1900e6042900700863f147f5803500722b4c7b580431f8a02148038feb081600047a285f32c9900e6205861d00023d142f9879f0f7e195480588eb11d24c2c9b9803928b2510c7848f2b1dc603ac170807310b604fc7b584eb10fe5924746408580863f147f5840b0c3a00d40008f450fb615443ec8557010a3dac31c809127160b7c43f87bf0f3a3a3480584eb03e659249f292a68123004c3ed87dd00863f147f580851ed64e3c31c81950816190c2a88557201e142427687a71c261f14be6860f1c163ea42638f09135e33aa042c40b00023d142f981db00d20214807964327ca4fc2042c06900023d140ed840b0c3a17cc31a8ddf0f3e24840df88e9057e4dcc0dd405983163ea202bc00103da3d12021c0011e8a016402b8ff703b6010a02bc059135e3c2402b900f006a00047a2833d0a921f5c1a585570c624f4c80582bb051e02147d484e7099636bc52690c50c023ffc7f587050bfa1e8c3948dad1216198440c8dab0d12068a042c0131e1200047a2900b051e0d2c19e82bb0fba1f6c2a485570c0a17a47f584e30992293202ccfeb00ae403c2a883450696155c02c8fa9010a3cac28684f11f8e3dac17a82c91b86105c20c8ff729163a32042c05900ae403c042951f1fed02160008f451f5217fc01e80350fb61f5c30d87a7082e0d44a34936520163c2447582ad01d64b14774818d008e1304c36855a80b3015c02c863f0c623fdc042809108463a340c5c04526d9024602b80590c7e18c4042807b1ed6)))) (q (q (ReplayFast.packedGroup 6 0x1e3c4f78c2f13960eac68e88830e2a20f440a82ba84430bdc4d2838514160dc415282a70442644455e826b142d098e17b893d1ab2195413182a714362be40108881125a56f42c98aae84c70bdc32a801f127a098cc8880f9054a286c57c83850042223444085352af1098e32a80110046044c5138263110224b44d295bd0b2609a45094655803e24f42e98011004617943a78111322229345418ac915f215ac4464263927a008451142218ad60d640c98d1d07565d0cc4c8221110620f4b2080f90992289c8c182151441062641e8cee823f60eca4d411d86e2261200fc01f127a267c131811d185e266408f830712b60dc44a78a0d28ee264208fc99f003e266449e8263023a0d641608a8f023e255438e83811a39047e5478a07185e15b40c98371145a0e04ba1981704410476011801902760d640c48999127626044a183830b2229645288f5d3132278c14388811106047408f9255107a195252cc99905ee0c0454f896094a315b41ac8a5112562a5c3f24a5186b2208c7ae8942949b293454196ae944f06640c9944693df0dc41d7401f875205fc13189ef0b364a8c00c8023003e04fc78b49ef84c60e942f283a904621f642e985db033205242ad823691d712bc10f426391d608c413182f715520dc44a449858332064c15a86570565098e47582310bb617944c2879d0626098c1188aa906e2288a131c23115520dc449e819304c60e141ac856d13dd26164758231127a26141b8899f0462286e4d28a0b870a286a4c2c8eb0462261449e898114460e141ac83ab110224b47bc82691415288e1348a2684c7288c1318a0094370d640cc81930ada3474b38888c93df3474ac6888c930b0654189898491d724f44f789990bca176c3c9819511d60bdc4c2c98505e123ae4d28385143623ac56c4a1b934a0e141ac8199032615b452c8d1d111a1c5438e80f914a20aec1b88269143529661c288ea93df24f41ac8199032627bc57c8a6b15ee2b541bf84811a3a220c38a871d107a2964b2080f905760dc4a4d8a2693df0e144f78021110224b4533959b14c655a455049ef93320c0418589ee95ab29ac1808af694cf2b547bc8a669ab3166c7b64d4385f234ee1ad94fb0fc9333e1ad8307199e2332697d2bf31e9348e2b296e49a3b5d5c1d54c2f829230ba68ace932f0e5742684c57d303133e6291868899e7496caea49cb87060dfc4e54cf18aca16aa677d64119d703e4c884151814a0542665c4a70e0133261b99912997f09a44a74c2f8fb20e949444a83950625ea2d4c4950b512f8e927981e95fb4bf42874af58b023322506ca8f04aa255211bc3af14f609b450641698d7e02fc0b44235846e08d48774ac38db21bf252bc4a52b2129365618a4d0e36295a577d16903c245fa56ec4132a192b0e38e8723158525264a48265129d2b4e0cb819906d66304c5f835295831aac1bc98c0955b0e5c1b792889507256c07f893c943f0dac35198c0930b065400c8023033204ecbb8813e875f09a413a8a1e84632b041188195002200640c98969075a0ebc4a480871dae09941399289129e264435189848463256c569817d02f625245418961046209941b5894e9507065400c802303320e4c5418aac95a725a4560c26f12912ade92d883d06c20a34bf14ab38952595a556c19503322f8a543d0f902b64d724f6c7150529007e00c801f0126032249cc2772aed1ffe2b785b68663128c2db42c184ea2642147c4a90b6d08e6008801f1e6602d2118ca8705822ab411c896906fe24f41af814304ee2a1c0118011155204440ca8019051e26941d283a30272250c4aa833112f658ec4cf87d3074e260409094ab108e204c118913e874f167cc1a4331832a03fcc3f912722462604164877b22550a3e11c8969127a09dc5438195051e25541d089430662267cb1d897b255a1c54ad481828663165c1bf835f1272278cc0d9192851f1fd411c822f074e05b449e8a87004600445548111051e267c49e8a870046004455481112c7625ec07f912c847324f41af8277150e008c00c8ab306fa0e5c1ca8399027226944a1859712aa0654c1c89ed2d6602e442690eb21b224dc11c82c90ffd0a3e3ea835f028609dc0ca8193225a464c8bb9149051e0b24198926295670b04556cf8925112a1e54382fb12912a1e554895a85830044011814715520444556895b004600640a48a8702723e1c0ca819315660a2478582c11e592ace77582c11dc92ab64b08a87868605240ca8019004606645434aa98022008c0cc8193056a0acc3a18112954b051c3eb837b25112a7e2ed81950bca066417582f1073e1e4a54cc56531e92a5e4cc895b0e3a267a547c59b2bc52a2e2c585970b2a3892543c2eb150761841764a5f8d1a297c40485430a9e4b1c19c867e94bf0cd41a092c70a8e19fa26cc33d09b1296e3c5888694970be4c2e480b8d96202a524c63128a928fe80c9011204e037484b4a35893e12546a148538a46214a519c49f092a2f6a50ac0b303010ba612682e9048d225644a88d2941f50ec5124a05893e125463f48e791a226a233cc8f331d619e4473905e93e70934bcf83c493d3048417e875f071249924f1ce7502c927762b783d125a2155427049d187be147c8ff49c98d56537a4dec7d30ad221e2244c58d09220f7c24449b5841263f24d7c51b093616ba4d1c7790d9e) (q (ReplayFast.packedGroup 6 0x9e408692d315b205dc5e04aeb815204b256cd7bb0e9259ca56ac2792a660aea569c201066e09fc11292870092009a487c90f12d92b2613c8c9a958329ec29c89b0957b0804ad08ce91e464e943bc8773058608a2557c3b7077221e2556c5370a6a1d6c27b4aa986ce35ca552c5772d5e498c07c89292e2a5242550c667094a110254fc30105fa2e3254dcb9905f22efa54bcda91b6638dc3918e4a9507090c04a96a694f70e3c24a86bf267d29ae35192b28ba70e641b7857d0ba5299e27884ed2285298e8d082c922b12966be987432a4d295e1d1929e94a3127cb014a4da286451c2769144947b2e3c58680ff178d278e38287a3298d004600889e28ba700442e94239802208e2152c01105490a9e00882a68027004400944d9802213623b7c0110edd23c600888f0811700440454819802220622fec0110bf928be00890c48bd300442f4454980221522265c0110995130e00884c2825b00440964473802211ca2f2c0110bc910be008842e87ef00441fb43cf80220f3a1e2c01107890d2e008834a868b00441a2433d80220cf2186c01106190bce00882f285870044161423b802208ea0f7c01103dd07a600881e883af00440eb41bf802206fa0dec011037906ee00881ba835300440d441a38022068a0d0c011034128b6008921081d70044075409180220242042c0110109009e0088026944f01949fc42e785ce1fba511c051130928860f5904c943f077c8204a1b9d56077c0f590e49293166496d4011929208340084a17a07e285c8d181d92101285e0f981db2095284e88e81db21dd1176af6845d2436106c83c46838d06464c8bb81d920b928361bb8186851f15bc1474a0b8aca26a2503c49f11f128061b8903c93f35594c7c49ef836e43ba0cac3a1032927aea1d98d493c70dbc23949d5ab46575c40149cb8dfe19dc38041a5834a144a4d5d4df0d0235ca4d2c6130a5d267e3bb828105dd1fe62a7854d26ba1fe487c49998b765f824c8c37b31952616155930e9303003c005813e843b087410c82d692f7089cbe9846c885f0c4c21749698aee295a322c5150c89086e000821a8c8f15fc323496182925bca416c56f13f106660cc882c92b70104a57490b8b42242a4aac36b2e21202e1d1880a8be7003c2f9494f872626aa4a1c56f2add070620381c0927b15f4c7d42c186820b0249dc69729fd24860008f2e911b0004732486380023d1231ec36724d10b561cd82d48bcb18f4b3445e186ee619a217c39b085d176e19f98c686a30004b99434586260d12151c00105450b061a78350854f167c16042a58b3e08e61b783990ba5006611b85db0db60a9cc848019047206f468982370ace30541528c1d13a908e611c8b4c8bb708dc79983ae8ba724849a543af967a09b45a842c191e2201a153c56316950a9660d9907182108e62b18b4b046e00642b385350ac214e411c8b0116a60decc7d82a516ae59445a8849f2b0a234492a92cd11d252ac59f8b43169202ec24386af136a1362152c51d072250445a44263892a127c67b423982be08dc2d2985b030908de2b28b54846b0e64af34233896e1382118c2013095065e6b885aa8047218c4684011929e004400c8022832708d488f82332351008e1b581970326088c059836b31821a040cb81930446027c11840118022008c4b44231927a5afc4cf41958fae60fa011c25d04de27aa00fc235267d00464a785e10bb606540088a25003e1f6450f86d0802325a44a783a9032600441bc8cd700450046118814f075200440c34231832e064c49e83770166088a110c3a306a506260ea81ed2349044e1bc8cd6803f0e545694019803e1f5c4a4837900324a245699660803308844a4837903260df40898019075a0e54b9b81888227044c1d08237046229ec12e8a3c846f25241bc86a1318108864a48379185e007c11b8399044108de4a48379185e044a118c27504c228ba110caa50301044e0c2801f803e0decb2882c1022506264c889a512aa5c044a1411d86ae2f8a089c01f02fa25a200fc01f2b12252200fc239003d008e5608236803f065c0c9801f046e0de4111401f832e064c1b78223129100660a487d71559004665f899f0226007c49e85d30022008c2f282a5133e006408e893c822708c400c8aa906e2007c2cc8f6d075d006600f893d04421d640c482310626267c4b0837f04620c4c17b83590022008c00c8d1d02261c541314189803e24f42e98011004617940c4874f02226444526899e831324f400f82f706b20a9c4cf894313320e0c7ae98991a3a220c4bd871503110a9e49e82f7133e09a44a78371141630bc4d242218442007c49e899f127608c418982f706b2004401180190226098c38a82a71a3a4034807837d2511098e118819903260aec19a95e704c608c200cc2310ada16641ac80190ade12cc3a1925d1116143407c92eb1106223453997dd14d524ee49e801f133e24ec1c283830442250ca9e89a492770bdc1ac819903260eac68e88830e2a20f492d964101f2644452682bb13de24ecab3899892770d641d58881125a356454d89a50b2656f240ac71519d5088600f893d044208c43bd8263140220541388aea902b007c32ac5991ed9098e2cc8f6d05ee26944f78a0a8443098c4cf801f127a174c00880230bca0884152c74f02226444526422185ee0d640cc81930442) (ReplayFast.packedGroup 6 0x33ac4d388a3071202449ad881514d1377eb20856d2951376e24089629bb35cc43344815a4b620f4b20881524c537462cc93de9b9f14944be4dc58e924a0a6e1d34909f136cea84895c9adf211c6b74d9f8096237a4e7ccd71b66129c7b6859d0a32273c6cf89709b7336842488ab09b3f367c24889769b3f367c4bb4dad89e23e2a4e7c519076a273c4e989d9092247ec90a957f2a8e36b26d9c65519ad36a61d983b51b5123162c983b5076e23126d8c97112fa145c4c14dada44613c48aa4da9a0fe47ac04692009adf35bc4a24da193c233ac5584d9f870633aa6cec51f1335363e31d82bc9ae30ecc1dc92d70e464dfa6b7c7d112ed35b64b88525133533ae05d8cea938f0e041c189c69abb2abca964aa5954a266a046c0450119294e529952915ad32ee3ea83b9076e164c65d461f817e33aa28cc4a30c3e25142ce851919df15cc2db45198a32268265fc1370f1e5532552c385137a260a4e1c71f043d26f61dc83b50b1e1d6cbbd959a8a331f4c6778519137a050c2b68aa504d232fc3338cef070a187c1dc83b71eda160c2ce8879138624c4ae094dc997f335c6774c63907a5a1a552c57118c5146628c89bd937a05e449f4519954a20b428c4aa599de357430f89451336269c0a487d912fa3d0438d94f712565a944ae8951104609742408cbe8a3326f46778aa51336146464d897c954b16743ff45fb87a22a9438a94a3325a1a042fd935c9abb187c4a28179127e15b46ae859312ed35766778143070a0d6c3e983b9076a0edc45488791076220448f893111463cfc1d587e52b7a034c07087a5090a2aaa6adc7150fce1a04a514cef92d605ec4dec61f128919662c983b5076e1accc09461f8cb226f4251861e99d70ed41db859525f2059a4dec9bd134d33962d88084997f255c9368962937b128c4de86591e66165c1c883b5076e25dc4a880bb2b06211c425883d103e3d84242893f092e0dec57c49bd8cb215cc2db854f0a9a26f44be4c15aca20dec0bf49bd9e66239487c936126b92316be586b32af9196665f89a1118a19644de8d5919ad26f64d088c50cb20e0c1ad89a7137a266c60a87aba4aa213444089371eba1eacade49bd8cb226f442689372ba21abc5598cd784ea264a4dec3831829196632c896b02fa24fc65f83670ad21f4c0a283b9076e26f445488471076247cb5996412be23cfc4ab84c912a2027c3f4868125650cc62b883308cb325f42b786590946318a32cc3910b2e25ac3e9814507720edc0be893f12ee15b432c95828a33260c28c897c9977558cace49bb876a0edc05d8484918b23140a28983134226ec4cd8cbb12fa2b6465fc59512ed32ee251882c99370ecc1dc871b0ad24dfc7a04c15ab0625da4ddc9bb134e16642b885b709522ab64bb80cd132526eeaf383a312ae26ec4bb48c5955a2684462856912fa0f4460a4c638b66269a60ac3b323d523163e98591028a0ee41da83b70a82231443d884f257a24dc49494ab09ee258c3ac8c151326199c34787cd0e2a0c54b72896a982b1fc44d395b712ed2ab6556899a97c7048427c88bb109e52aa019c75f071204840194aad8b2205141d983b513422b644be8be309460f448f188b9134e35644c9849712ed22e655688b931f12f8e0a285910fa60ee41da83b710f221ec44188b5125213dc3ac875b134e22744b5835b0706642a56cc56915b12be6b28899295df1c6c2b484cc95b30ecc1dc83b70fa61c6cab088c49377128c1db814515b216541dc87d310f215b42b089bd017e0ed42db854d0a9e166c9ac884b103e122c35f89bb150e2b3256cc84726b129be2d0959290c70da49c945ef8bde02f405c8c7e8bdf35e405d8c6285d70b2402d42dd82b6616408b421d94de2bba0e4c2190545025e1ce827906e6051c2bd810d25a605e40bb82dd0bde3054c4294a12d7202b40538027043a01d40e481750aa2025a10ec39d04f26214b5c8ad905d60bd410e8af915d6218c04bd4c5012e1d2c39b808495f340f419e874b012d0876c42827915b21e3410e8aeb912e08dc6578cd914f6339210ec2790c5e218c0c4821d077d17be1b98279021a4b4c2bd839d028e4ff45758863298a025c159874b0e6e0aac04281c515f200fc5f182f502d6092c31685ee97c718bc2f74af986e615ec08692d304f2051c1ce93fd15d6218ca6280970e6e1d2c04281c51936528417a83c52f852bae16e81771689242638a98e685bb4b4c086857b073a0dcc13a826f04d26224484816b15f22f8c16e812d048e092c0568097194a1d2c39b823a92136224134826f1976305c575837325a6043413c8147294224241e28049015a0aec64e871514164afc6914909873a5d3c0ba8f170aa249b46558ca731162422431c7db0002218c15d81d503da1d2c7b58ff70c66021265dc179112d32a61e2817499372f8c09642b3a5a604341b9979b04320aca04bc097073a09e415d804904323f540968ad509ce52842e6854d004e082c0618174985f053c95c4af794162f72575c37304f204349698ad915ee2baca508c2f015a029c013839d04ba09bc65d8201078a6002617caf706e609e408692d315b209bc1348ca8983b12545ef4aeb95d64b4a60ad2d317c604b4056817731092f8e57c82dd02d64b4c0bb839d014e025c123988495f34b4c13c83732f36373c053812c95d704245754af786e6))) (q (ReplayFast.packedGroup 6 0x260c4d388d7024a235c062848b128a159419288cd1252232c0bb8a0b14e10c962e381770fa615942cf87d9028e0ee41db8a4714ea12cc08692d314e2161c4d494cf11a60c9492d96a13061194e2c38a708b8f275c45789252ad60c9456c858702ee29c2245ca7f02ee277a062c99b11ae031424582f70602258c3c7839f0b86545c4ae45c3826e2512245cc9b15de161c2458883110a496c4658d230b5e1c5424d85bd953a5e3c544448b86b6167c43883ab06fa201c3c78a5c818b15942e385c30b7a1c7442d8307119a34ec3b88275124a24a4464881d119623bc3dd85af04de126c3294007927e001402d886f134e03143b68007159e08d453c40078fa615940038a77116e2a32003c5650fa60ee41da83b70b3e1dec11a800714fa578c033953d14e228c435789cd0b0e02fc0a288c30915001e11a85650fa60ee41db8007116a2732003c2350ef61594a9586af000e29c23b6cadb046a2a02062c05b11762b8456d877b137a2bb424f80c511a24b343b689e12a561abc45c8ab08edb016c570815f0ed926f63bd859f00b62b841da83b72bc6019ca9e8ab11482271c35789e10b0e02fc24592f702cd235e02d898a800f161c24980069177235c09289bd13b209d445d8ad093b7161c55149bd8ef654f41d4891180b6061246bc05b159e167c57395e304ba28ea45dc09304ba28e245cc3b5076e161c24148b787720edc45ac1450b16533a455c4bb025e040ca4b486f86f6016c1d983b922da3f2cb1d871510de2b9456685631e661a7c2668a2915e222b4469826b150a127c0bb89db13c921be1bd886f11563cccb288a1d04d62b42455cfcb22da0decb1d85812a521f5c0a388b50b3e11947898af509764c72437c37b2c76016c46b891110de158c56788bb14f121be1bd963b11ae3f2c38a805b07660ee426688ab259a22dc033823511721abc53c858710dd22de7e5871507720ecc1bd963b11ae133445688d31aca016c567849f116d24464888d1315a124461bd82352ca229f246bcab914ea22ee2cf85d2917308d453848b793b6276245ac72d0c120ecc1da80670ede4772459c6c700cd21be1da83b70926120a092c58b024920e645085ae8f4b0ed41db858709091db61c18645956212546d04125828a0edc1dc87d30aca21e44698cf0800b016c4c5893f000a158c2b2897d134204942b5d5eb1335049602d898b000a158c4be856513420dec49e83b522da3f2c47286930e6625740428125128a22e44d3856b0ebe258c26c8637240115ae02d898b07720ed4c4188bb10de27a44b1878d09b218dc905412580b6262c002856513421e7c2758d65134e2a940bb896a800b016c4c583b5077200143ac8124800b016c4c583b507720014092d883257a235481d4005800a26842b58125134d15ae02d898b0b0a1f5402d856b1315049602d898b0b0a0ee41da8d65128a04941cf8be312c504961bd805b131620143578977000e016c4c5849315f1001e1da83b711ae120a002c00512c6016c4c5858507720ed445984f902420b144a2817715de25aa002c6450fa6016c4c5858507720edc15f88b51a5e1f4c02d898b0b8e001c00283b90b860edc0af812502ee20e42d594cf12d62444469832515de1db492d87a50fc922ce02d88b3131522d602d89bd131519163e9805b131616141d983b9076a22dc3b4899b12c6305c4be8d7112ba0dcc1898ceb0236191445a88ad099e133407c87152b6533ae13c805b13160bbc1ce8ceb1289305e02d898b116e266c2c28c1712ba35744b58aef060a252a675c3b9076e33aa6aec05b13161f4c2c283b9076e05dc697c94519d70514a67419787720edc2d5819711a20c9c19288a895df15941ad8196918b124c4624adf8aca34bc4664a6991960312196c4dd23d5065e1dc83b7032e0cb419794ce94c7127c24a8aa6939f09ac50c42398af208e24dec3b507721614c6848b3a57a23542d548a38b46174a2c8c56329a515ae1dc83b71fca533a28cc3b9076a620c459891680b7228c0be805b0ad624fa02dc9cf0982016c28c8db08ad726f44e7856b02861644451805b07660ee41db87d50a8222a442188ab2fbe133c26680f90e2a260c4ae8c1914c526f64de89a68b2326f402d8a690b2e164456f4a69937a228c0bd805b13b2163c4f249bd914605f453448b7916e0cb44de4a638faa050c577876912c5273e4e7896b14c605f44d38a6982f629a44a24aef87720ed46ae4a698122268402d89830fa6051444e87590b3614641dc83b5076e16444b8893f0ada1504557884f116a52ac27b896325463672531c9cf12d629a45314a8d82ee2762534c8a314d2266c4be985b0a3205ec546856d152a27841c88db8951b050c4a287d507720edc2cb88791add29a64518a8d0a3205ec5348945076a050c45c88b6951b016c4c14a698a3e25c245bc7d507720ed41db858f0eb622da531c17d127d275e1d983b915dd187e1c6861e937711ec749405b80b6228e4e7896a8b6b0b249e4405b8b3252e428c80350b320ecc2e185bd076a16d44518fe7240247ac6d492e508b2112c22b91a121a2157ca0e922909661404918952714c6460c10a805a914716647b6817b0a32228c4dd8d6d128a08d44c98977019a269a4ddca8d1b9e2b1455f8a9d13ae08d40668acc914712342cc8f6d02fa05ec49f8977128a264c2ca80cd1376) (q (ReplayFast.packedGroup 6 0x170e4d087d3064a22a22c1c8d7000a133c27d89828ad716144ed405b80b6251211cc2391342001446b856702861f4c4bb8587155e234c505454191ae0c962c389768473209c19282390933001446b856702860ee41db8fe9299d0c962c185d28473170c4d3856b00b608e42d1894480b7001446b856700b60c943b688b6864b235c2c580050ace050c1dc83b7109e0c943e983670a8221ec55788431252234c9319347093215ac53a4325909e240c02d88d7000a159c56585230a2a2bcc1928ada8edb1f4c4d043258eda0c9445c484f909e1f4c49f484f800a050c1db83b911ae159c2c5887b12522444427871524c624fe02d89a09223235c2c5805b01f221bc4d0484f800a016c49f84e5000a050c1db83b911ae159c2c5887b1252016c42786811d0e0f44a278a950966146c56d484f800a235c2b3858b076e0ee40a185411086055c04f98d3155e234c2d6848d264512660028143076e0ee446b85670b162abc4698541109e1262481c05b11ae162c2e180050ace050c1dc83b715f61f4c1b3886f0a8221ec55780f9108624a4469815724c61f9c2d6809f0e2a4d1c340848d2dd22b32462c08b0ede142202dc05b0752057c488405b918a016c2bc8827054a25aa413c5c3134d016e46b80050ace209c0af8005029e016c0c1856b8b86235c2b585bc918b235c48188c5099d0d5639d8579000a235c2b3963b30160cd41aa815501f21394271860b0a9a201c404867706192316462815f133600140a7805b30b6060a481c00511ae159c41348c5800a235c2b38645104f3fa445b46458c8a235a2e1c8c5000a170c413985b120624fe1b389a0904f0ee41db88d7000a587c4988589127e1fec3ac85c3118a159c3ea8143299e209c421897d2fbe14844ae8971062e27c44c98cbb12ed24fe2e188c5104e210c00288d70ace0ee41db87d502861624a67832307220e3c1c5894512ae258c18a890312fa133cbef81370f0636ca481c00511ae159c413884302ae027c0aa80f90b8623142c483b9076e587c46985ad091a1f540a1887b1252616c4d092630fce23be38a86812dd1170e00288d70ace0ee41db87d502861624a6788271086587c46985bd133663d4293898312e212cc2e1832302aa03e487c45c3800a235c2b383b9076e1f540a18589299e266cb0f88d331ea260c2de85ad108e24c43fe85c3137625da462c96b11ae1624002856707720edcb0f88d30b5a209c42180e13139230e331870091771a64c8a47eb8af203ac3f54827800a235c2b3814307720edc3ea85890a81200e96d83f900ee3c5a346c7d72a523d1c1ba873d0a8a150c34c868d104e0c3419f871310061b1c0df48b9937a2bb245ac77f0eea0212458c3112f2121be002814307720edc6ef485b8af21fbc3f583370d4a1a4c19e84d9274e0fda41cc27705fa61f2344c6c314bd158625985a30a1904761c19898800b001446b40078b4207a40ba4005927e001c08e8005134215844a2817712d6344c66b456192fa158c2c487d502be05145578d6e818b18bc2b0866a800b269c0028007023a03144d044cf899e25f232cc8f1054e221c1d186370da5031602d8659018a35942b581848cb31604152805b1aca061230fc0a9015e009a2b0c6030c022642192cab10926158430f86af2676290208ec11d000e57ac4d0411d800e26844cd8005000e19643d2832512ba1a244a2817712d60e1408e85c3928a16243fd95590eb2258c2e1954c8d1300142938971037a264c4bb95b70d66124c49a881f117119664cd86458a3a260a192c9a1133614744c189a7064a264c2bd82a504ea25aa2e3cf1714de01dc04d83c5019116f64be8523133515ae4d3897d046a133e28a8982800f001c2674561a49a228445c44cf899e269c4a2817712d6097413a89570126264a267c58b0fa615940a283b7077222a44688a0b12ed12662c5856507066362062c0c515ae148c55c40c58a3a145456240078ad616242b287d307720edc2d688d1115205140624005927e001c46b80050aca1f5445b80c5928a05dc4b5825d04d209d44ab89510462264a002c005018a260a196d90703090316003893f018a0cb40bb8945320e2ab2196c93f018a001c46b817713c20e4432240c59342001c46b8589127e158407c896b099e03144be837b07660cb4bb1978f0b8e16f424c8aa68b8f23142478a908ad712544bb44cf899e1e942d788dd10462574c02856a899f16bc07c88d3115a25f41d983b90ac6133a2b0c00711ae171c2b08a7d093e16bc46892cd0cb229c22b0c5c7127e2bd42c087d711ae001c0a3805b030a16842b084b30abe11548b64561ad6a2bd42c487d507660ee41db85610b56533c46988ad0d12264438a84cd139e2afa344c3b308ca3e422e3cd13127d15862b196b504d22862062c3b30772158c4818688800f016c4c580071336171c2b180c512f90c968b68fcb0d1a03ac092c6c714b5031619284b3127e171c2b08007000a03144d0812506f61f5c0a388b1127a269c2cf855f0892111c47889110f7707a4aa64125854a05dc4f2990714c6049455a45c7800a24fc00380c513420c9449f85810b8e0a940bb89e5116e0cbca088ab48b8f171c4b547a58b0212cc3a48771821a138a2e3c93f134e171c0cb858b0b0e35944e945c78616252a245c30712b90c960028982824b02ec41c87a4818b) (ReplayFast.packedGroup 6 0xb5c97045df8b4a06041dcc4990bbe200c2c08ced077126f600b800b022d26ee18686c71389177e24c85df15ea02cc4b145df893216040ad85df1f96258c10085e093570b2488049a78b0232b410085810bc126868b38bee933708ec37e4993894626461e8843880f301e41234379aaf60c32089d28302260de434f9287009222a4987498b861a64124c1c37b1f96569c239872d13052066abd88192cbe260e1fb8779320925f63b983f6832f12dc0cb49779e2e5eb409646a78e1a03cc25f46958d4e1a54042405786ae015a4b8cdf51be636ea4b5d299050925164a28d5092c72574650826d1a0d257613982651a990b8e171870f2f45255e2fa800892a30d7c0ab494b8d025b124a3c8cb13510026004942c904b162c4124817902e17222fbc5f7135121164d488452f1525166a7875d1a5124feb96884691ff251c47448258b0e31ea21ad7d308e1078e87790ff03ca078c21a902c83cb43fc87781e522391eee2c5882511d112665fa87bb0931231e36088ff118d24462c997a092071f6c99248f5828e0ddc05996b506a629b4115468b8d16002647a88c6800b001400448c7800a231a2e4c0050b9123de0029414902f001440b4203840604b224cc323177223dc24c817d151e05ec5898bf716622f5c3e88847107a3cfca4d809f14d62d9a47bcbb906462dfc2ef817b166235645fb85d117ad177e2ef8b7e827751ec09d40f18e021a0417980f091df0dac351820111721bf438082250d92181c33748e7805623863748ff491af15a43919848917320ac1b586a3040229acbfe8700916f12a457448a9874205243518371040250fca81964f105202c411d96b113e521ee2b884a30b6521be35180b32b61213e070909a906b10dc31d95ba904f0f44550480f8d4602ccb4943238646200e5dc87bb84de2d3213dc27f078903de100837707420524a1f964f2dde08ec12689f302065ac413d855701ed17ce084837304f20c4cad981330be6132c1e297ac8edb02ccb69432386462fba2b5c58717ad0c8e4e08bf5064615ac5eb9605141622545b346538dfe191636495ba8c3b634cc1945fdac9e18722efc26117e1170e1cb87248b7b5ae4c3c98370509160e2fd936a8ad705dc5894561892a2b02191c323030915066ad87e48a3300141b283910aca16b499f88d111a64954496925b0fa23e2cc7387e70e0a18842fa868511c1133e94988d2899b09e47be4239862208e2191cbef064612665f88273169912063578a2486470c8c0c0836d2cb612045fa85651662162c5fb87d92dfe3c8c5eb849509322e9c412978a89332d3416b820104ca2d9a240cbf509022cc2245c8d1141512062b28b7f11d249544738bd6876f1a8c9ab432383020ee41918c85076e39040668e1e876f0edc1188d82876f1334642432387720604240848b04020e5424c832325f6234428c4323840216246438519093e234449689ab06460d843fd8c692f220c5c18883b68917122c2b284cf0a32234492a954f0fa235d228cc5650b12282c2d6849f1c41133e62f8a43190d12061dc818104621202266c5d11c3d12666458e47019a388a245cc8b1b0a5c74723448197ea2cc45bf974911a2282c5eb43b996ce09945a643b799121d7463543b5925a5b7a1d9c2c315a503c6c0187e880f303c403c413faad64afc67c407980f204fa1aac4930d666322193c49311f102fe1c68493017e23da11cc36904f23df402d41bd840227220cbc10521f104a60af818081fb001438e805f24fe5abc49480e701fa20840948f3f101e20d202dc84712623e2cbde875902362562002c197064e1914413805b06aa32fc46b8327047200142b389770b0e06f42d688dd1046376c4b541bd91ae25dc2c3849306aa065c46b83270a4e264c4b881bd109e26821aac8d7032e0d542de432f8c76200a193c3551335065e1aa819711ae2aac2c38498832f065c00288d70ace050c1dc83b7064e1db4a674327832e209c02d8239000a235c2b385870b862ac4538836719362a7428c8a5d10e20c041bf8883110a505c69d9743107a232c3408715013e59042d780f9091a5edc99183d707b2111c224832591e21eea0cbc8d7064a0cbc193800511ae159c2d5819711a60bdc180848b107a258c2ef8ac8865f08e446b865309310c9e11c896b0e2a001446b856707720ecc2a085ab11a622b426683b70286533c19388dd10460cbc413805b076a1204c0e84cf26be54f47e1935b0c6a200a28cc82700b61e3c09b85611539133e530874914890d56413805b14e6160c11c88d70bfa21bc3ac84cf06aa29d428c8a76899f235c530851914c90d560028359099e21bc3ac858306aa235cbee82f90ad614645278acb10f61a3455f487b899e160c46b886f0eb200141ac83552fba0be42b5851915963ccc4e745198a2a14622b5c4cf0f3e2b6c2be8a52899f160c46b856b000a1f4c267486faa7a016a2fed6fd00b5133e46b856702860ee41db84cf299d170e2b588d68b07160c4d085fd00b5160e2c185c2909f00141b387d311ae159c0a183b9076e22a4437883b11a2247c07c8f3f0b5a498c3f3809f091a23ba2e1c0050fa6235c2b3814307720edc4c18585299e22a4437851b1076234407c89711e7e16b404f848d2fd5160e539805a86ab001446b856702860ee41db88810b86220c41e835500b622144658a730b05)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80447a430194c601fc5328a5f14ea03dca398301175e2e945d18a7786b6161c09f4a7580fe29941d287d9028e4d7ca9e87850f1621441a388f494e309d46eb4a6d860209d45d54a65874a167cb71878f2e9e04dca6c855a94c701fc9ad831f239d23d621a88f494bf01fc52f8a630f8e4d6c5cf4a6380fe297c530875126b60c6c8eb4a6194c236646fe87231bdd29869da8d9b0e363652348c3a50d221a741534a5f915601fc2cf80b3021228845208a1d96ee286612d8b4493b30e943ec935f2a7a4d6c3c2878b1de610d410288f493131514a8347c7953e2a6a2adc27905e910d6354869701090d5650e8026853b565c21a421b8462032a0d1c44903450736bfc97d3087903b6b5a810302120ddc0a3829c80ff0ddc2d284eb030a168407688ab01665ad4a4e8109144229040e6821b02ea0d0479b84cb03ca01fc03883ef00fa0fac11182b1034e0aa433796d720ae63bc1aa907f23424a3c9174355b1de1f1a0f2c6ab25064984115407fad6a03b42d28377016652740c288ab021228842d08a41039a086c0ba83411e6e132c1aa82a9034e0ac4ba78a613096537c50c86810d2e3a8c03f806f0a1e1d6431787c703ca07de06990d080ff01fcb6b8a3f2bae262424687a90b5e234c92d855b2e4e034c0fb90d28ab7169411b8aeb30aa345a145c0db05150d560c285a102ea0d04111421b81da04242d28185115616841bb814702e2086c14ec07713b20634b27421b8b4a061407688ab021205c405996b506ee051c52f8f3300ea01ac2d2818501da22ac0848171039a16840598a2114825274b5a8377028e156c0d3829d0552086cb5c96d506aa549cb62850a86ab2984751850f0eb24a4431794dd208608dc1aa87c694c312e428547c78b4a08dc5758a9316ad156e2d2806b030a1684059857f028e156c3ed84b90abe089c226982c8ab716940c285a101da042405988ab144207342ad81710f8d28664ef89e106a91f1e05981470a1e142c3e3855714c21aa41e996c48f8f52741bb8673063e29c22add6b5016615fc0a385a5006a29b428541cd8b4a06142d080b301da22ac0848a21293a5ad42bf83772b72156c0ba834114323cdc26581cd07d60fbc1ed8ea30d2e111c23841cdad6a03b4059855b0b4a06142d088ab021228840ba83411e6e132c1bb8a4114325d3c2bf822305620aa40e6850f0a16072c45a855500fe1a5c237843108e10736047807f2bae073431987c68ab703b4adc85a5030a22ac2d081710ab6276608496b5016615fc1bb814700ee132c0c68449147208ac35186a90d2e02141f48035095629922adc5a5030a03b4455810902e202cc510855b2d6a0ddc0a381a7053a5ae445a850e8ab716940c280ed115604240b895b90b4202cc510850f0a161dfc2aa855713b2298c1bb81472d72156c522874129292766b5a80b30afe051c2d289d894e3298c15a4a6d8aaa27664ec8a6588d63cd42374a63ad6a02ccb454a6184f21e442ad44d18e3613421aad88d13b6277c1aa8a7b1afe148c6c340398daa00e490f4a5f831a297651c822294b71f1415687cc94730004b8c4a198682069c11142dba21e0a2e06990c881db053c2d2818502be0a2c16d92b92d6a02cc4eb83a1143203b451c4a53893612547044a4fa5ae2fb2523c3190f9d291632f8665010928e61008377028e28e2520c3a1195128ee25c850c9367161c5f04973893e125471548f3a366417420191ba86fb23cc4b9428bad6a02cc2d2818506ee051c79982db051626cc1be817113ca080450c80ed1473179c1a94a19840228621bec5a102ea0d041be83a113c228e43ac890b143128e62c48f4f0ff6276c4a3893694335ad41bb82dc93670a2cb5a82db0b4a3ccc05981850b4228e40b889e504022864b5a80b30b420ddc0a384bb01da58b41a989b3000208aa4f2c9bd306e279251cc5a12e9e05d41a094df13671aa434b88b50a1a12e43aa89b285170b6c2d28f332d6a06142d08137025e05ac08b931d051527663b684aa85175ad40268041016628e43a8831b2dae243cc4689d9245e0a2c8c14a39ad6a26f4059857f06ee051c51d87590a0e140c3ba877f0e0628e404286a90b7608ac21e861504021efc9768d5f13c21a0cc778f4e947702cc2bf85a514761424a1998532d8a11ac35186a90d2e12acc35808494775ad44de857f028e140451c89b314764bf42eb85cb0ea928ee059857f028e0fa451d847126d21aa40424a3b816628ec11349e18aca158c4f04a3b889a28fa4d9c3190f910b6e0a385a5030a16842bf84b3147202cc7c996b5020a288479983772a9a29bc31d8a3113660b6cc0a86a90c225d3c1e293ae936718ec25985a12f1e64a401a92fd2aa2135c22580772e9e0c6cb6b8d93093626ca51cd629127528c625984c3116a28a61eb9928944304d40b581e9143b063479b4547a5061f5cb5a857f0b42051c2598f930abe112422381e9034603ac1f78a6e82bb605431d8a6e813b04d4097818d025e0ddc0f48117014e05742a3809c943308041bb814705ba4a1c111815d0436151428687832f2527ce9729539253d02b6056804115e92796a37811680870d5c02149e19c3615846c049df9812148c5f649db97ba148c5ea49d99b323654c5b8d8c93af09745c449d384ba2df24e7d5a32bae26524e6c71d0e462fa24e4ca2122dd271e79984989383) (ReplayFast.packedGroup 6 0x29fc57a4103964602ec5bd402f805e16e201cc07f0b4a040c01c818106d60804c12882b072a052454a85a10852197c1db843c8cbf16841ca8a5513d605d221ec859141e142a214c36b040220ac1ca8149152a168411a8acd10b21434285877f2cda4a5c7488a83044a003c0d840399e66040c03f836b0b4a00e4bb24301860202e45484301990602f463341cb803a003cc1b8006807300e41db807f062e00e41b59825020616940e586610cb61f040c0836b029216841cb8a8903eb2b3c28641cb862e0dac11a81cb0bae172c3c784b314ee18dc09585a10301072e35186f90db217341028229044a02c40d8418daffa08a201cc07f06d6040c2d280392ec903b607681f5150900e603f836b304a040c11a85a5039600e436a84ab060206340c0430192765e3c56b87c70f8629c20c6c07f06d60e5c2d28039046a1b5449d84ab062e60941809837300e51c442c818d0f8210a4287418d8b4205243c78ae1144210f41f5818d06a62a54bc9850c860301fc1cb85a10292169401c84ab062e0dacc128175025e04d418080b112721f04332865f260a2a2428449398b4a00e4255807f062e1e3c555842b29ce614c21a82268073040c2d2818100fe08d436a893b007224e425990f914be256c47a493980fe0dac1cb82350daa24ec01c9825062e0bdc081893915ca1e3c5708a21088210dca3883eb28620b6a49cc495093e38a46e68c311b4e24e470c4a218b4205241e983d5151222d4231890b14421432572c5a102921f04332865f15121424286842d02d660aa01cc07f046a1b5408185a50072023c49d818114bf1f1c2d088f51216297c0b58301016228fa570c7db086a20a256ccad922492b6e3bf85bb0cd92b668b984c722e12b5ebc7893b09852b465f38c03172e53dc58b4acfaa3e142201cc7b30b4a12ac0479079242a00e404198ee94eb10d453a4acdae9e25aa565c20106d656649594ac9a9ce088a320c2630c81283ea9c8a0e958b173c2eb866c958305ac0c04641b1ca08dc32085ad0f76234465b8cbd230a32ca55fc14b26012a360c0816b2a990a762d28a8d04c2648a081cf3302060edc14e401f871e007a55cc6ff13961b62557c0b9017a2cb214ec07f02060a745578724853b01fc081836b053a0ec4557c34130950a76081829d155d2ad63e08700853b3e4c2bd80b32d6a1db414e952f134a64b2557c07f020661a411a8231155e023c0e58a9e956340740f09014955f2d045a58b5716aa63bc40d4aab955640b406e909a955b141483f4aab81ae034c80f4a9f953e2a9e83f81df23412a7e12d8a8d96fa14845bc4a8583ba41124b5c39506d64ec452a896b25324a5c9fe811892d70e5410097852762005c4b54193a08a078483a410380fe08d42d28193105656e418b86d502ee02ccb5a81091276032c081968b06025adc45a8085150a12ac3d98a9e950b0fbc52298e10a1d19066298c47120e313a0c9c07f06d602ccb5a819304022554297c223154614ba0c9c07f06d6609411a86d5127605dc06596b50afe02cc0a385a503263e4c08287c7060219041d887c906821782320c2350daa24ec3e38a5f0a9e60cc354836b075a072c14e8a85044628fc1a384ab2fea0fac7518a450c81064e03f836b304a08d406586d50396618cc6d8193151a2cfc1398d791afe36242b1899c954b5b44a184aa3845218341114a9fb05a0a2cb90910e953b466c0ef9078951b2cec4f08b23120e2a3254dc90308692a562ab8df706a52a4605d8d7c951b31fc2b08c8e951312e46fb96b901092a1600b806d00e2143c541c8b52f265ae2540c0bd01723202149c29330910e9e26183a694ff26f49754a7d976a03345944023804649324ecca7d13b231ba53ec0bb017a316253dc437008a10fa53cc59f2bc529de351893b0df2196c0424a7586e249da538c3e90c8129b63a086610f9d299631d862f087d298e08390f894531d2c5144a5f8966142403d93de874f1dec3e28667074d14f629e8cf88a9315f42a44a31aace148c4af4657af1e195cbd449e5896658b2443cc8119222b0463243a78966167c3bd83a7110e49c428449d9817235824bdc0b1060123d6aa687c78efe28c20cac20103291ece24a849b0f651e3e2eb85cb0efe1d543e2478b816225ea2a3d21b0dba48721aac14b2ef101fe03f98a086030d54055802684431f64100822081db414c0ef918e813b162cc49407f8b4a061404e8a7300fd02762d281850602151c2d28185060206f404e988d06025d143c7409d80fe0c04076809c815b097413a8b82813b02ccb5a81bd13ca3c5cba7809d0d220c6c056988081db1694076818483cb2e142918b7c81db169403f830111560e942cf837701665ad49418109144207943a38f17040a03b4478850e8603169418081848d231a443c5430180fe0c040a387d90b3e12cc2bd855f1f265ad4224810503d2171a3c5c7c7173d0c062d28185060262343c5807f012662223c7c27504ba1e3c2918d7e90133bcc404478b8b4a06143c5807e8f1f09d412e8d868d231f1c3c743018b4a061452f83010d2223d23c7cbad060e2e2a348c07f0f8e0bdc2cf837714c61a445328bad2dc61e3cba7813713b129961838b91172629dc5cd4a63a6b629b453848f580fe4d6c47a49d9ad560bc41a38a83045123d6180831b239d1e2ea9e878b0f0a4d6c1d287d913b2)) (q (ReplayFast.packedGroup 6 0x57ec78b46399de61b4c31c894e8de71c3c11041d7a2da16046568609110e075a0f5c1eb23050b8e100836b07321f643658a571d1e201437982e30441316692d883d2dd5315e3678ec695a70dc410085e712c11ede1a38339056d080e101945c858720743db40a7814e240c34e82c304765c22175cabf022d029e100839d06ee051c94382251052029c1758353048e030c5694c499be61d6c6df4c17a44e4f5c8f548719ef2315cb8d8c6c8d331a6443840fda4fe247c92a97bd01fa3a4a609ccf311a5280e50185ae97c709bc59e4bb984ca2c0257dc1492e9e04dc400823d18252be625c966295e309945a44ae5a65e609256ec23503092b6e49692552f7a345408d96c895af0e6c9c9491b8d92246a568c1c704952b2600082ea957b5f546244a9f86aa009a3fbc5890b4e1fda420c143108257c254ec25716dd2a461c787d526dd0a962c082a492bf127c4af83c8951b0d9409f4a778f0629be18a89f094bf09646014a3996da148c5b24a2184ae2d8a50acae9170527ce4968af293d72cdc2938b2a8e7b0dbc39e8f472dba1c9418b833f2ed1271e5808b4b01fe2d024ddcb790a4e2e124adc107021e009a48dc65d0dfd245e5b8960517c1243e9b18bcf0a462f1a153c377054d1bce0498abc8767127c37941b383660eca445cadb0ce10abe1578a38910f17544dd48638a2a245a193c587064d213e1d4890e85670d1c15948018726218a3f6c63510011ebe00f89c68f2b109c046472980d650c2307c60f0e511e3e1b3888a879b18b41e6474f8be22b723a0c3591a391bce2c586f28d33493caac46978d120dd432081a90a8a1fb434c81bf11e25a021d3c3a700cd19061ba81a90fdd0e9e45986c3074d16e612b8b708a5f0dd43a387ec88cf2db4aac8b5c88b756e43a0808487672ef413682611a3506ce13a825d04d2347a024c1b3009a012457a42eb84020eca16ad8752f0909ee8d081d5230501fe57886d2807318a4175401f80fe169401c801f04f60b543c786a3105229ac055839504020dac0a488a901860d4c569982688ab07e40ef91a4860320a4aa942e7acba143a16cc1f903d6461a13dc07f003e2554100836b0b4a09ec0c082a7ad6a02cc297427b8b4a01fc01c801f05aa0dac4aa8149054e0b9c13d82d90602289216cc201038a2b8416c4301891a0dac0a48201054e213c9ad83c102ee3ccc94b874f2f1e11541398ad084f7169403f8039003e0b54153814906d60e541278201305a28cc0588fd704f50b9e2d2807f0072007c16a82a702d605244aa839504020dac4f984ab0f66143c7eb82d6854f05247998955072a08041b5831d136e0d44b2786970d52088c76782a712160f1216ac955072a0dac9d88a550c724ce4570975b0402596c0c082d512365ad2153c1a1144a61c4b9d429d83f254da127c2012da208045528ac883c71f5c8b6858105cd072e36182a6820315dc1eb84e0803f00e403f81010396032c2d2807f007204040e5829d003e129422d401f8b4a01fc01c810103960a74233848d1e660dac0c0857f01665dfc037824f07620d041cc83930bc21904bc781e30602007a127c10100fe169401c81cb2cb63ccc127831d26b62b94320424f8782093c57295cf0c81119e2d2845b942a0a2a14ec08f0201072ea38808f06d60e5c2d081491e665d3c0ba9827026a52bca41895b14ee5c0ca73828b2f521aa4226845b068e0d3c2af85b90575007e00f8795110d040608080cb0202169450a8aaa82033ccc01c807f06d60e5c0bb83b102021a8c0e58467300e1ebc14e84a50dfa53644f58a9d092a276c55349eb952211523d7c07f072e16940e5846702d605dc52f87af14de2a7a3d7c07f06d60e5c01c81010396119c0b598070d4620a41d881770b42052479998a913d616bc469925b13c212cc2bb93150892032403b850f0f5e112c2278227130a549427347af8e0241e4c1491fb08a6627c8f284030f5d278656b8b528f5f48748be87af23c9040603f839702ee16840a48f330072072c233816b020228cc5728454853b5e3cbd482ad022104062d2867114be12ac3d9921b02022a742598b51053a25ee374921c88cf16840ba8aab026a25ea180c9e1060111565808b5516a628c432b8b4a853b3f5cc14845508cd040614e9214803f0c042c4801f0b5a2344496955902022882540c0cb05b529be5378d8f15190226044850e8d2b2a046bd80bb18c90b9e1738694936f20a41b589b6849f0dac36a87d907320ec4127831d040a5af2153c399054d1e563dd879495e72e8c5ee955917c12bc6102968c909f0e4c48142dbb056038c06d902c85170a2c42782da849f1b54779824e8767070c1d9853306a509ee13d835295df03345e243b3850207141d94aed83862952575c0bd18992ba63598b7a95cb09cc12d8b8291db1f644764ad796022d54ab38b4a959b12cc62d4a95b12e2d4a548c49516912a261f4862f0a1d2a162a193e8950743d406990b094ff10fc21c860526f129dea4194f3295d29c624d8bc494bf397cb94850e8f2b35ec4ce8794944331744438c572ad2319a507d6c5325127ae24a849b19cd24e687a80d720a51e5664887bb1b151e3e10d8180811312e43ca4041896601043c480888083011402084e08f1301b403895928e9b2cec332c5611659197e5828f3f170d16e625c874c887b1e24042442982ee) (q (ReplayFast.packedGroup 6 0x144cbcc4a198cc65a124f0c577107a496cb208f3f24c63a1c07c809f0e2a1a04ad5495f8aca127c55485ad0d02234c63196c492973cfc743809f1295230e4618b6f16362b1c60148c38b522284461871b14625a9451a48c396ca51dc5f348a19606257c58b45a998022db4a3b8b1885a715dc43b429985a654f450c8299003e4d7c31a85c306d234c468583110f321c340a48177278e049435785a30fb21ebc2c2801f0cf615dc2af84430b5219f6b63936a8b53096c11b85a9169119ee8b38c370b56096c31cc8d324b627822d4c5dd114216a22eec495017a121a14cc5a30ba605dc2e187d902924d7ca9e82990c723bcc519867b0bba4c5454e8d8319d628c412b8b6485330da42e1953d26be0f04361867d118654f49af86c311e20da42d183a50fb2052414c83b09b07095c5b648c386d2170ca9e935f02ee0f04361867d11e21a6c400808f1185295e4d489da853315dc98a84b30e960f5cb35829909cd230e4878aad3012037a400c4a5118519f631a83a50292295a31cc6390cfa20026bfcb172c122daa698c3a502924d7ca9e8ef30c6a08142fe4a19b1122862671cde71bd6281c6984c2b9932337c5038ce292e331244b849078eb630aa2eccf8f0bb1169e2c4813e85a7241cc4485a705a605dcc838261162d169e1698b0b17865b842c488e5311a2edc5da85631f1e12542d342d385a62f0c2b08bb485a7170c1694d7d8a2a2c42169d2b705a6007c0bb8ceb84ae2c0a169c17716322c6c6758d6f05a52b6e5d6956717492886101898b9ef22e7a483c9070ac2255e12d8b56920f159cc44890717c216244ab869f320e32c4bdd8de9311a5824c178d310eb61eba4abcbe112ae262c3d78a209317146c28a8bdf15b62f1425285fa92af0e3c36d85672b3e60bc35d86bd1afa1ebc2c485670b56234c92d883d029e58244c583670fca1c144ab4d7d8ace0e3cacf86bd0d7660bc3ad87610b121b6cb0489571bd6170c71649578b12159c2d588d324b6567c3ea814306ce01643f2887312ad241e2b38be11466241c5ed4ac7893e2b1cb054d7b8a2a2fb26bcc51b0bf62f4a345c5f50d150c961ec83d7064935d628e8b7e9ae33de45ba49bba942041c079944e86ff0dfcbd489ba9adf1474589468d8afa1a32696c79f128a1d7c69646d98c5a1b626b6c65718151a363a497bb09663c4c96741258d1a04922b5c5850ad535862b285150a362c442a08b0c8bb317645ed4d47892a369a69dcb910ac22e72612c5650ace3092618c49f092a30c2640c8e522ce485261ac03f22352b6e5ea856117d92ac67ad8be09317351cb058c3490b7496c2a047778eee5fda3b3c5a9114212221bfc7432f110a2612e8b86842f16241bf835b0aca505cbee8d3b2f4217d444088850cea24b446598cf13521c143b388c682b30564144821684930b0412448199562077c0fc90ac900f572caa486f88597079c87241b784ee06dca5581210595201683a920d081641aa3f5ca9723ad082e31a8084837f152c2a981bf1d1d05060058110824b05041ba935f024a1b1c10546898d3e1a24b2887eb066a1b1c402862f0ded1e3664092fc8edf12cc47645d58baa216c34986a50e660fdc26c47458e925e3a34bc20925411756a6b885b0fd61d1436784d88b031124013433d8afa022c4da833c88e70e8cad3858108e60cdc2ea83f7136a02122eac72d268116062ea86cf1315152634986a506790f861a9823f05e90dee3528548837f022c403404986f61604ae48048824b049434b41418d120f840a0878d037d0ed61da8ada8d9b143c4c4876f258d0de61d188190a86577c40386cd06f1357e1fb95de83230c1cc48418f831e064443a4103955e040a4fcc71d06c227e26aecaff02422c226adc7691759353e1b38365160535362c7859317ad34be1b08367160d134625784d09a5302dcab84ba78eba2e9a691c6cb1e461de4b364d1b9a362c8a68ecb090ed22c4a68dc25b163d34565e8808316a9341e59f826516b134165bd978b16e933ce54e8b8699e32db43ad8b6699db2e143ad8b7e99d72c643ad8b1297eb301c3ad8bf484a72c0c582825316010c161378b4685ff0c1417f9306860b2d0c1828b8a98cb3194a554ce78cc21a743804cd7b1122872648cc911785087e391821e90ef0d9c43b4cbd85fe2eb265dc33d1ee132a65f18ca196be09945a24c9bb0ee53925f1c26917c5322e64583f085c729e417146a184020e541b58ced0d4234142a589b72ec11c9e393980495d361dc56546b58d6a2ba2648cb770ba22ed2647c0bb17b50a7e14f976099171ef46404c8984ea2d12643c275176d32165858c83976e03fc5c64c818c6e4b94125496d888218c421c484f92da213c9dc8309177d31fe0bd8b3498f705ec59d4c6f84c22c12636c26d16dd0016073800498d7051c1bb822098d31dec0124c67819a2f7a4a7c26f16a114be08d8dd0899b09d45e043e398165c7c5d7420baa7a082c3cc43e18d1219042e583e0837f1e1c19e81bf0a5d0f8636384d8873b0f841f18816856b081c01342af86261332105d35f0d86024ca9e83a502921f64383870f1a0a0d4c105958b129d029e1ce837702920804053420386e205241ce831304f256ccbe282b52d725adc15781ef0405319642689372c7d317e1d280791e2d31761b894c498b71b2c9e096c094af17f404c820b129f) (ReplayFast.packedGroup 6 0x12b63eb895b0d190f9e2be88a30fae2394ae986930c820f9c23ec7b3121e48521f3c28707c60e84bad813515f60fa46c4960c80530a1c1f18d050fae2bec2be88a306d205dc2d083a1029216942468a3709560fec3a287ef2ba61d1c39a8693089a115c22f80850abe351c30b83e9095a001c01487af14723fa42d791eb22323f9490089f300c611f41f38587299e22642b194869b135304999824a9b0309cc6bf4a378b4a0a1c1f184ab0e8a0fec06180c11a0a1f5c57d857d114605dc2d087af1472574c349845708be509c32091eb21a245646c0861707d200dc9139201146e3a6251cca3913b658146284d8195124c14044c0890a1527ce4f988d09adf091c94c92970c6e0b026a9c5292f4d352688c920108f24852675c07b19d5351e1038f369a0b0a1c1f185a510063396455818698a345ac58c4c4189665ee252fc49f1882354cb028e2a91570e844558109078a5eb400347a5892a2f8232fca5f16dd0f8e32f805f027e04941f189f50b4a1e940c04af78b9e172c3ce47a58f4a0da4c1285df10c6234492a892d11d22c9c7bc8b3a95334954a558baa94af28cc2d649ef97d6282c5ea4871966a314459043e38cbe0f041f145839232160a363cb391efa2bfa1f1c125027e017c4f785a510e2234448f83e30301177e2ef8b2e87c713ac2c286c71212295c2468a9907c615942d5936b0aca5274c4583650a812a6659b8a99167121c692a892d11d221c459d46c789d61b1a4f7c65f0732017c275813f024a1b1c065970d13de23a492a88d114ae30742b298f515ed1b1e47291670d8d160e52b848d0b0a13acc7a85ab180e160c58c45a98b52301a554ca3314af1614ac285ad0aca301a484c8630b0a13ac8b385ab0aca2faa3d2c31706d25ddc19f83b08e9b1abc632473d97ce09ac5b246b7977a2d7c5038bc08bbf2e94b8f8bec80bf04942ef805f0e9916e62b2858b0b56234c92d83c917b5017e32f813f024a1adc092813f00be16e4c83873d0aca2dca39ec58b2d664954468884724b6641c00f85a50f7626a424d8ce509665ea4a278e07121234e22dcc125027e641c02f8aa9003e162cb59873d0f762134adc848d126e16e43578aae8b7357442dc405fb20e169411a859f26961abc0e58d050b165acc425881f0e7a14e42ee805e8e7b162cb59925511a2295cc4746b78d6e16940c08d490e7a5dac5548a330f751cf6065801f0b4a1cf408697a90f6612ac05c910e8e7b35bc6a346b78b4a06043d28cb11a92162c6c085390ac61cf46c486b7092621826c4d71d1c393606c478d7593b626744ef42a1af520a84bc74d498b4a0604b2d859f0fb23524259931525a6043422992dc9a93167c2e982351a9235be2b2838d106617bcafa809d092a276a6a4c01f1a8f0e342c580b902ce49544688cf91c7609646a44cf999f2301a557c6fd0dfe196c0dd474d8e9a197a2e1d89b0b8627aa4e7c1bb0b611d3609f81250e99169e5908b39165e169c59d474d8e9a032c9ad89cf13df2c7c55789ef164d34162bb874b07ae4b3c672c10d030131465968327167130ee1e48c50946328c470d4b7397be17446054aa98aca158c02f8a318ba238fa48cc5650ace2c6a459c5650ac62faa456d5b90ef622cc03386c308b6021433087c491231b0c04286610e010c8e252978f07a21cdcafe832290a715942b18e3a8e7b38642e88e3c83cb127c3dd41839ade30ea02fc5650ac6386a002c05f000a055209fcb73030604fc09281e5164627d45c4873d09a32e1c2b2837f933a2dea0f2ccb1170e15945c18b2313ea07945c442b196b20c9c5bd4183824a16940c18125027e2ddcb708b870aca2c8c4488b7a827f049409f865e83cb3e7c5bd413f8b4a06040f29907170e2e14591813f16b2007ca4e821b2d6a35d43b68b7d02060ac438d9114827f641c5c3858b06ca04fc5be810d06fe15942c585ab11a2234c92a925b31ce1c5460c8d0483cb52cc0f28b8510a6007c3d7949d2d6a35d42c2879901f216ac46988ad170e13445be48539646162c5c18b59140e2e1a3ccc5650ac636020f2c8e503ca1b1e065810322310dfe1bf8d748cbf0494798461d86ea59422e1c57707a212ccbc795fd14521cdc191c1bb19c90a6648c87b8824b0a645b98d47072e0a64092872506462e245c18b850b12127c0bb8b050ace580c2d68b5911a21ebc49686b511c50c8e5c18b85093e168c2d285d302ee2e1c5828a3128ee2df45ac801f0f5e35d42c295851552643c46986810e2a20f432f861d2c810b4ec69855e824b0c8c14c8d4716e6168c9a586c72a7a05dc0928b7b170e2c142c384950aca170c5c288531b12282c5be801f1a16234c18887990e1a0b4a191c2991a8e2dccc838b870b4a641c6c683230b0a170c2b28b85171235d40bb8b051b161a8c27d961311a62dd418898de9b1b05dc00f8d888b4f0d942d34d8b960a58245ac4d89960a361e5ac960516f5351e14c8d31b1122dda388c5d72fad19ee38882848533361c14c98891a62351c3d7801f0b462e3433d8261172d19ee58385670b0a4d2c3578b91017a26a446892cd0bba12242218b8f1e661a8c1db89690cf516f63ec81492aba08142de4d87b1120a646a38b5b160e3616b028b908c3b03e404f861c9a8f05dc5c64d3b893e351a698c2991a7533ae19794ad2a55318e4698862958f2c0c12c8b16946b)))) (q (q (ReplayFast.packedGroup 6 0x84411e827b84f20e840a483730be64ff4217423d862610aa108c28707c6136c45583b9021200a423683171962087423a81190422540413d803d03d508460148cb108da0c5c26d828707c622ac1dc821d023204241d0814904225d7416c8455047a0a8a10ec201054d084623684db04220a1c1f197ad11560ee40848029062e32c423a85a90bd2046416c806f043916a6014846d050e0f8c26d88ab042204242adc1af15ee1f122a1c54303f2423c83884f5206d150e91d920309ea457208cc585023114a61348ca484230a1c1f188ab077200a418b8cb107420ab415596b508ea354c10842d985b22b8a22ac4551999136e2d2802908da0c5c0c34211a44e48a48c182110dd207b465244758b4a253428a873c88db0a1c1f183a1029211b41b98475040202cc52e96b488eb11b414383e3115600a4658847489970dcc06080c3099628d223ac177077216145f186b682330464615446d850e0f8c1d085a508575d4c0c341c396ba3de45b8413393162f0a08cc269167903de28a851b178d019606080c3035e17a2017d3ab1ab63022014c42b02ee0dcc017828707c603dc049802909d60e840a4861d0212046413c809722ce3fac56b8207025a01943ac813305be070cbae8aa7046e2d5c5498b4483870dcc07b8093074244640ba824b0d921fb4a2285cf035e0aec0ad81f6826709e41b9813303850196275855b25aa019208cc42b021200bc30e828707c6024c01484eb0f2e11b4b1b847d26d60462236c4eb01261e5c8b3890911a224b4579846d092a05ac90a8065094a322a236c4eb22ce446455680db242a12949b68c8b00c90466645811902d611d20f5c1eb20fd10ae01484eb050e0f8c01780930b4a061c1e0879707420da41d8861d09b605ac236963708fa10aa236c4eb0f2e11b403294551236322a26dc61d09d61e5c14383e309b658dc23e936b011e2ab226dc4eb0f2e459c484846d246223444699215125a496c3d28c1d1ef22b6c68e447d894a246c0dd8801133511b62758797094a11f4215cc8b02310ad615a9784858b454427a91f4857f1b2456842a180de021a0e1c4cb2f3105be25587b324290466275846c80cb13ac8b3842a805f05bc017816b050e0f8c061802909d6019496994a10c3d01961b9811902ee459c032915882330e840a482a126bd019606080c3099644cc0738feb06e6057c1178119057e5314120823d2456468403286252789046618f8797239e48c41628bab04ea2e7a017c16f02ee00a414383e30742169408c8f1702ea070c96c8097050e0f8c47284eb095a15341b985a5293a00bc87c84aa83870e842758f17095a05d42a183730292459c8ac920109ea48c43cb93db04f2586c12593fd038a0b7c0e1864109965a6a256d2d51ade092a08cc02909d6169414383e302de05dc08c916708e904661b983a102924b6404b831f00a60accbb993fd048e04641264475821252bc556446da6d610ae8ac920109ea48c2017c54f09d60c7c2158347048e0934bc2806f252e002c02a92a5035e5a549b5918324521c64017907e885710acb3f976907ae2a12215c54f1aa62a1499184dd2ee905be0b798a0854354f412086cf0bf905be1b4828707c60e840b780c301820ec40a482a104020c041a8822308be28cc7eb80b10a210a8615080290b0a16a41d7851d1b010f9e3ad8d2c85433ccc01484eb11ca459c2c28d81075d05be14383e3078200a4275816f0fb23c5c087970b2bf626044b082a082df0a1c1f183a106d20ec40a4816f04020c04354964f05d105be0b7828707c60e841e0802907ce05d42a685430a9e10ac55485a90a3a11d404f846d11422c6a23ac5a5306614a4b1886ac88db234c41e88d1125a159caf88f3f1a563de46ab442b89d6459c46143e789d65c2cafd8981054302d4555416f805213ac47291670b4a0f043cb8369268a05bc5199231242a456427a84ab08be4804215901a82df0da40a487d70afa1fbc9a2802909d623940b784db089a28cc640410f868e09e462f40798212061a029c34700f100a6682802900a6641c24c40539a0a0a1c1f1802906d20f9cb8883c1095a15dc2d083a102925d6c1508135011e5e141a78207262a001c08783d9259e1d2c39b82ab0476014c125844f27ea1bfa1f3cd050052641c14383e3003e0da40bb80932e220f0451c847508da05ac1f38495242917961d081490dfe1c04120964f03750f9e00f8a39091a12941f3808f154e5974b65446d9a0a00a414383e301260da40bb801f0782641cb88847514720e84bad81352f0a081c003847d08da1e346a4446d850e0f8cc8383692e220f0423e891b03a20a1c1f1824b07aa007cc8383692e2211f451c85e50dde11b401f82da8bcb48548d08c17223111f624684a5011e243c1f3907f154e07e49fa922688eb28e4c838c3713e62ac2014c7af12c61ebc682802908fa11d414383e3095b05aca508c4107890c9625981490aee23b4223832488fb16846828369050e0f8c1d0814908fa0a8401a931508923104003447d9a0a00a40bb84ac88eb05dc23e42a189660e84bad812f026a16840a482a12f1e310451493fd0e6e02142f28474895b1ebc23eca3911850f9e31c85ae8233593c08c40299a0a0da42d08149050e0f8c2be802907ce030406184ad0fde574c3a387350d2602140b5847d15120fa421f8a7b2eb9) (q (ReplayFast.packedGroup 6 0x2cdc59c8b210aca0d940848b3b165a161c2d588d324b61f9c340818504c71b2c1b48a79269607c4b7f854f1e461be44b4963d293104260148b2116720d942b285892c2607b42d58b2706d2234c13c831124b61b1cb4887e481d3098c1bd80291e6200a44598065050e0f8c11786db01d215ac2d588d324b60ab4468925506d207c4b7f82f71e461d64b1e810917e652ac5d64109916616ac46a881d11a2495415987b9295604245a642ad966e2ce45909767165d03a645982ad191a05142d582e711a61f541c8925b2b3e3d3c8ba95f50c422fd4678836500b21f9443986850bea1c142e488f711fa1b0423f94cf01d213cc258956b17e50dee032828707c629e401485a5030a098c01482ad0b160b9c45982b885cf30246058b71151a2fb215cc58b0b562344496925507225ef47c5811b0eb22564a088af285672ebc5d28a8d16b90ab62d38b3684c70194014823f8b4a0cb211bc9eb094a170a032c06503db16940148184812f0e4404b4065850e0f8c4158064838f0e0c1c48b9e82df12dc53141538ace581c0a9410983da07e48c1954320fd02a62c28824812f0e245d8408b8b9617341bd40798b621b42032c0790b4a00a40c0810d25a6596c0c2828707c601943ec81c7012e022c9b540978b4a00a40c08079050e0f8c086806502de022e1e890f909ca153425a874b1abd01962d2802900f223940c0810d00ca022c646823f0771022e2bb84b32f5257cc047867105b262a2032c5a5005206141e0807911ca060496980a90212043404583b90f2e04f4a508027050e0f8c1ca83c111ca04349698029012e08dc763834700ca092cbae8aa680cb58dc1e08369287601d415080650e960aec3038542846f530494b81af03120a8416c408b8b4a5ea425587b3011e19c42d7921b20f223440fc8b51125a08dc372808b0bc609b4655423fb116530c28e8a07180d071e2bb84b30b3e23b4c1884470e961cdc47883f7132901e603c8263152901e62d2828707c601e4014818503020e8c1b483b1038e0ab41e08263047d0ab61b483a3268a0a947e586a50e6a0ab4b9283f715ea641422f846510690a6e59482751669025e2c282370b562344469925524b6025ca558b4284c709cc1328b6a847f00a413185af11a2234c92a925b012e162c11f816707122eac64b83c919a508fe05d8c9d0b7233ea04bcc4f1876311203cc0290b4a06141e080790b4a00a40c08097077103163ad8cd4812f32348b385df005e164492a892d15e60acc15c40798b4a00a41b4828707c60e540c0810907820ec403c8859018a025cc4d89df13b60334429899c812f5d7404b943b05cd025e51985af11a249544968af3154e025a062c3c106d20a1c1f1839500f221642d2802903020424bae857f2cb60ec427587d7268a1fbc11f86932b9a0ab414d81a9038e2bd41a983e907f6119422f93312f920314519919b12ca47ec91189ab22a90ae659d978b17610ace94587fb07162eaa11fc0293136277c4ed80cd133a158c5f3408b989a314c55e8c4e80f30a1c1f1839506d200a42d283b10782060403c955f0496082404582b3005228cc2d788d124aa24b45798097047e5e2c3e88bb0847f2c841338b34838f16940b7408b8afe4d143f78641055a071c57a977f08be0b6a03cc5a500520da414383e3072a0604084965b07820ec403c82b3011608fcb8382a3146653042d782d911a22c7c97d8b568567626c4ef858b076a23444ed89ef141633e2045ca3329824a5c2d781af11a2062492a8097169101e6357857f00524d143f7808b05661a9439a82ad15ea117c03c86cc831306241df4079823601e490a42b38052626c4ef95d1126e276c42687d0812f2c7c3e88b5680f3281424a849f2a6238aa032d55f0496071c1604029850e0f8c0148079105601942d2949d030d01e60148065050e0f8c41587430b4a025c03c89bb0789025e0148065050e0f8c41583a10b4a025c0ba81870a9a3d5a04bc029050e0f8c41580650e86025c18983a12f1a6284086968f314509ee22a8b46812f0a1c1f1806500521694415827b012e061a13dc5770e860e840c3810d02120acc26582b92f1a3f54bd784e6847b2dac5ed9605162d08461348bc083d74bc4a2a4119881247f2087c23b155d0196014828707c6043c454882b0b4a04640478667094a11f49ab87db0e6209f4c52818706e6019415d815b0515046608c828707c6043c4548029012608f445581090772084413d842b2a0203dc0f5442b86260b64155855a84f70a1c1f1823d1156043c1088c8b02120dcc4548b4708561c0c06080c31faa3d9c2f44211847a042414383e311560dcc014810f1152199c252935712361794ae682d90855046614383e3021e22a4014823d06e610bc0478211050e0f8c014810f115208f41b98109099609ec6588499074210ac08c82da885f11f49ab873104fa5da208cc4a5023229b432d8e9b0bb659b416087312cfd10ae2d289531559084614383e3005220ac2d28ce480cb04241b988a900ca10bc34d86fa823303dcc5e410f84220a1c1f1935f00521f64658823d06e605dc084842f005254f414383e3074259f49af83f70b7629cc3ec810f0856258408c442f8742052406080c304821442215d53d1e2e57fc97784548233046424c423d80520a1c1f183a10b4a1c940c342118052169414383e30742) (ReplayFast.packedGroup 6 0x5dc34e810f02ee0b8c11a81d7036e043c171853d86da6092171d907021e00140bb861505c6007c1dc853d0d391ab659b8adf1671185630a800516b609945a04615821e185453c83b90d4a2b7c5b6826516a51a965b7826516a91856087800502ee185434ec13f17362c945c8856511fd185608781770c2a19069ad864116462e1c5bd8b750aca2112320ca9d0c8257546c14641923e24a492a88cb11d2282c5964615877214f606581030522443c252936b22310a4624a8c1d15be2f72129c48d094a4dac2d7410f8b4a043c1298a2b030254f41a587bf1175094e08794b30696198404981252dfa4d7c357953d046a12641298d0b0d3a339c17b87bf0c2a0a44320425384a614f46c3410fb20e52cc0498125021e17de48c8b1b163217dc58745e596362b7c58c410f812604949af86af021e1ebc2f28d83170917962b3812519e61c74aea96a51252251c5b1410f8ace13ac2e186a50d5a301c5ee85e5135202f408788d3179e12944f046ad8ace0acc56f98f517d62f7c46880bd021e4b345e8858707a2110c35184a52ea11a966c18adf15391a3654c88d088df06ec252846e834761a41b58395040229ac3518577117202c422c88292ec20d4c291890509cd065e33384a5104e0f440cb843700e2187c9ae81a32fd51a16af897df1a9519fe5c1825b16a119f6c9698328cf72dd412c8b5c8cdf09841368273192515260ff8840876b0c549e0877d079e1f220f1c145076906fe62b81e281333f2c8b6860926b606fc3ec85d50d2615243a984d90502240c1f0809912824ecc886845f15e91906582825b16010a462b3864116ea2e1c13b957705222df230ac22708b21852148c35f050e066cbe99927052119062b3825b169202f408783b7168d14f612b825b167906de06580a90932040c683853d2d66211c09e81b704ae2d720dbc38d028a09dc09081b71d72613c59e453d84ae2c82087c51b0ecd0406080944f0e5e043a033d5e7067e14f419a877b00ce1b344c487390fdd0a46148987285f709dc17d92ac8c732b1c58241b785f606da0b4cb1d15fe2c245828169161d17f60dd85fc8c5f52ac5d1935916e906de1c681b68bfb224437e45918b2237fc3af8dc0843f12bc10f453f865e54f2241c53f09050a6627582988beb2d7c1338b448be75a749ac45e999222ca22f2c2870ea2459c4e6922e8bc72f7456f8bde8bbf2e742eecc0b15be30222edc3bf17811726b7e8baa8b872dfc5c38adf170916e6673834a8b532d5c1338b708707147458c429997122dec5c28ced053106462c5838303210b9e13b82e683e315b40f845878b0e17722d3c7f512e10a7e1a3829e8b2313ac624455b8b2a21820f1c37703c5150e34d88008a83243cbd941bf867606fa0cac149032914f63ba8af88a6f172c44343e3850e0f8a02fc28700bd148e07a867a8a33165c28c44f3918a4b1a16ac34705a90b7616e811489b7165c3d541e3828e078a265c48d0b5a234c258c83d24b612c2086c95f021912d669c899d1a7903f6aba80fc8963252c43b44939b5e281c6d5447fac0a38b223ac4750426325223ac97f230111b607c93fe82a701d40a9442b885637b2217c58b140e1eec28c442b877e37ea1e4cd2525ae34fa1dfc7cb10c507b66f881ed1a650ed613b833329550dee3c788d286eb49544968dad2f790a6628e829882ab58040aa4323a2a6484c27791f885cf0bec9d642b98b962862159d7df107a234c291853d13850ab67bc924f00850a6624986b30fed098e160867e8097012cad842378e0e38e2108c769120d00ce28e803283e30d9c41e925b2df605520f6cded064e37920e8c49f1c4d06a61378269193900ce1c48121006614dc8ba409d892a02ec04e4153a8760744319843e821b21dc46940e9b17219ba045c5650ace310a02dd155244613c490a402997e62e9c5fb4005805216940c28005050e016c1f14065966e1d7c593405b80521694bc8821d0301001614383e3000a20ac0f640058b4a00a40c2808b01d2019414383e3000a1b2c53c934b26d6153423e87370cf90016032808b11ca03a40148005166e301c5b68c090aca0d94086936b17e612942a0971f24b6016c5d6410d91ca301c2b28029166e15dc259810d24b621dc3f28b190e2a1dc2086c58b1262211c46995d11d2616b423d8bdc800b022c47280e90a3a1264014806501d214740a98527050e0f8c1ca8369011623942bb84b3035240a45e88b6106ca00145d082790622016caf9979b18b22c32002c56512de130414383e3000a0b1c586891f021a5a8a0d4c4b3145215dc1914153846e2cc2045c06501d2022c45980293136459c14383e314f235d2002c3670eba0b1c9e1939b10760012045c90f094a0a1c1f183752ec61a7c0458735047626d4b9f81a881d3169401480e9030904261088b6e81d3019414383e3055a1b2c084858b0b4a03a4472857700520da453c934b03e25bfc131854d0a9e0bdc791869b0eb20acc32186f50c5e52649ae93c707a2027c27380f9021a054c48c8b19053216aa159c2630d961bfc0c0845f25a50ab62d28029030a042407488e5055a09e418882b32f362462159c31104f20a1c1f183690b1616ac46888d3277a496c6058b7131ce3df438a879b16390ab64728097055a1594a088bde855b025c15c941117c104262d2806501d22394014828707c6))) (q (ReplayFast.packedGroup 6 0x7e04c8033003e04247c9813f01260d2cb7e853f0cc2074c0cb83d72f020df413d413f80a6043e13a894e82131ebc04c805302120efc087809313a5043e04c87af02120efc029828717ce097c09f8b7c821302646b280530212024c14441098132359402982751805014e019809914e602642d1801100a60424af18bbc8213004450e405382120044401858501320644029810f140e2d7a087c0991aca043a029c3a50b465ad46358f93020a0f14520897700a5064600880991aca200c2c286db0322338c24a810f11f22d7a0c8c011006602646b288030b0a1b6c08485a50166127c087856506c216b46b988d111a61a04966925b30661f9422184470e2a19f41eb830d2a561abc5da858716ed043e0088bc08213004440180991aca042421580931439042604c8d6500220a1c36d8109021e04fe1d287d906ee5ad41008abf05b9043e2ed81ec8213004408483bf04c2358a084c01104c235aa05fc83d18c500ce02480991aca00ca032cb5f2c122c2a019c0330092019414387af15be0efc5f480990b463e4c0088bbf2d6a041412e8b852a7a31ac1728a4080cb00cc0328b870402301c0088bc106ae09d46018ce9016e06440498b3880cb00cc0088bc1180e0e04c7b888511961ebc14895848067019404c80bf16da00cc5c28bdd064e024c6004033802200ca05fc0650aca012456f871d077202fc6a1935b04d22d7205fc0652baa24a4465801114162ed204cc0111e610196008810880930044c50403384aa2efa008c0110092007c01980bf013220ac03240bf86f2019204cc03302ee0262032c36b0292088410096890fb254f44e08954806700440248201073200140198065296500ce087803300920044100809917362e5c5928b9101760ecc34094de813300440198049021e34ec00f84990b0a30942d688d317360dac9498c2304e6303a024c10f006600145ad826d172d00ce01985a30ba60122045c47f1aa9012601985a3050e004408783990fb2022c11a81772dfa268c42a935526be15ac519891907ee16b42dd88d3107a01241b5820130f22a8cb2c824f013e11544a88b00809300440458235006615ac0878a3302ee24642d688d324b620f49af85a326aa0fdc24c85a5009231b46a783bf0fca1f9c5038b650e2a1a0458183d71e7e027c33e408b806605dc05f87af00661614008836b021e04fc04580990b5a234c6039293163104fe00882012d1205241b582210b460a1c08783990fb22b7c601849f2b0a234c41e89190bca075cc3989510aee03e404f8aa300461c2c29182d2817f00cc0878177123217dc05480bf17ba58145b640bfa4fe1c7449496a511962dac9268b6281532dbcb028bde813312540e8403380220e64a5980a900660804032c1bf134d00ce00880a9021e28cca598fcb0e2a0a941dc898306da0a1c05f80992e220bdc0198b3700ca147448a9584806704fc019826d16b904fe1368b6c813345b43498fcb0c120a94008898306da051c1cc87d9067a175426c91670ea602641409215016e0f8422f901b128252ba05fc011021e28cc15283b913060db41cc8b351802530c5ed8033017602645d540a9a9660db4143801107321f6405496b50166080455f92b304463e5c16e40a9821e169405f8235015221c4519813f18da159447c8b6315ca02741c48b5c827f043c00882350932300c5ed83bf14162f9c1da868c817f043c05f813f093e06dc2c58870836f159447c85ad18262db209fc10f18da02fe6018b35180215942c595d51252232c52b4049821e08f2011c20106d64accc798a9a802304fc0248125004602fcb708010827f0124092813e8093008c0248d65017f02fc0878c6f162d0126143813f0023008cc2d836f021e169479980110afa4d14a5985d70ef232b40658a33020601244e29121221e617c874940505c218dc255845f085243bc509910b07f624bc871413f827e008c2e994b30b3e0ee209fc4eb0046043c79980cb02064464a61851d311609645c240bf8046228ca5a40238046007c05f8125050e168c1b5810f073204fc0db96fd10aa4d542d185bc836f049413085c2827f043c33f40bf8046043ca59801f0932161405f813f17062e1c1b08565093e35cc2d683bf0d02234c0598b7d24b6078a05fc0232966007c24c858507c6043c0db8565017e20cc24f8b250b5a0efc1b088d3165e35cc92d80b30d02078e3f287150b4a032c08198330cfa112c88740bf8aca2e5c1b080be836f043c1308c02817f2e5c59a83bf0f7623a45f3848d0936211c42d8bcc8047008c0bb810f017e06dc5c18b0528ee2d620dbc023024a02fc13080051a5e043c5b58b17028607fc3e9810f2d4a582c38e883b1802555c2e440bf821e31b46014023836e08d4002810f10e20ac432f80bf03fe122c2b2836505c614f40f18b9100462e5a245c10f0c7221c4158865f091602fe5b580bf16c5122e2f9825917b50ac65c182b1170d0b8e5eb802317e1078e32f87d3071a078c33d8baa83af2c6c60382b317d506de0eb810f0b4a060432081d7036e0ee20ebc0050d3906de51985c30d5a1eec2b2865e821f043c0bb82e3046a075c1dc81b718b661a409e80cb0206438c68d82098c5e048492a8ba309162eba0dbc10f05c60db41cc8537036e3c8c36595c52e22348c3b987c10412021434d86f8836f043c17181d7000a) (q (ReplayFast.packedGroup 6 0x20f4411813f06be2544c3997df013e074c02c828d29361a040108b652566321209fc019017e041409f8b10841305241cd820106d64acc1a980b1015609fc1e28aed004d04fe00c8c370b1216ac469883d1036074a082c0bf021e041409f8843125600445278c0a83ff24b4085cf79161102fe0858589017e07fc3d785670b56234c41e97df2c122d9205fc10b0b1207fc05f96091e662d920ffc1d11e66641c0858589003235fc0dec26d16050416008810482170064008810b0f5e06f441e88d30b5e0744c838a5e83a30064c5041bd8216043c09fc7af003204fc0088684821f0064024410b8032004458e8105817e2fb204ec0192965017eaca935680af219c00fd7a9308a5e3a00cc0050032007c5c6826f1681007e0de800500322e6c2b2801f02ee2c941c8809d1721006608786db003e00240ff801900be15941188057092a00241178ba312ea0be410b40578b1216b413488dd00ae2d7202fc1bd183a006400f858903fe06f45d78043110224b4ade8759055a0d5c17c97a10d5e2214465925509321a646038277070a043c3ea80090b5a14ec45988750966065c0fe8bdf0fa22ce41d085a12a9a14249729856803300240878019046212545788b62803300641b08565021e06f400f8589001216b4469925b0fca4b5c38a805f0f5e12640f2810502ee0742082c57f028e2edc594978f24ba168401a810502164c54520844903d107962b285890b5a234436d87d5001208bc0a28391013a063c28c8b6280bf234449680190aca07fc08786db003e002411780111ef204cc0bb8b270722027402f4019837a2f0460e81bd03fe05dc59c8009072a2ebc00f858903ca2dbc1ae82c711a216b4132801883ff07945f181e5003e07fc104836d304a05dc1068495165a08241b69825003e07940ff8177041a12545ee801f2baa247c92a80db1d2508362b285890b5a234c92d95d516da265c2178b368413079465041ff83ca06f435241cf800a09d45cb410f821e28cc00f8589037a079435b81ff1806263c5b58565085e073a0ffc01f0b1206f40f286b702ee21c40668b63140e2f7a0f6cc6716710796002800906ee0804b5a80b304462a8c02681b0837b344c0de41d19642099458f41bd801206f40e881e396d609945a841d1801206f4139826d1679073e0bb8b34803f0024008801f03a2301411881ce83a309d400f41cf84d22dc200fc011185e004400f81bf96e204961328b56803f00440028b9d003e302c1b08009040208c4a6f8c050d02127c45f401f82be16940c28011001206f45b8990704da3012004c009003e049400881bf17122dec5bf858903c605dc5828567039e641c5c394f716fa15dc32b8b79091e0dec2d641cf801206fc00f81e302ee00445c485890f5e07420dfc009003e049400884eb0b0a078c0f281bf17122c145bd85672c0a12542d68b59320e23442e1892d30d235c20dfc1e503c6007c2c28009024a00442d286d517122c140df8b83142a28cc2b3835f03a2073c14c85ad16ea3ccc18a88d3170e20f492d828d0fca61cc8e0871501f2522425541e5803e05dc0f1c0091a6107465ac8b8314a22c120dfc009003e049458280bf16f9048e2d585af0ace30c2004c123003e04940e881bf0ac22c3c2b38a4317b6641c0f1825716c61ebc2b08a4317b6641c5ef89750b1208341db8009135e2f120f1cbdf0bc62f743d7871d2d4a2d8a0e9cb1b2fbe2faa004c361071e2344469892d24b61ff43fd87e50fce1af435d87610e4200220e8c01f02ee06fe0918561035709745da41918f5e245a091c01112ad02fe05f97de8093004458e401f803e2c8c00f86650132007ea59812300921344024801e80bf0d843ea858b028a2344469892d06ea063c92d87fd0ff601643f287650ec219d439088c68093048c0c8858b009200440d5805f0f5e23a492a88d1037e065c0e885d117be15943dd849b04ae12d20e8c01114a616b42b28c0a837f23a4423925b024606fc2e8801117ba2e44aea8b72837f00446058b9d2baa30220d5c191009206ac0df819711d2495446889af04ae2d820dfc005024623a44268937037e63e45cc81bf0ba2178a0dfc0050022177a0dbc0110bb906ae275812300923cc40d59869027a02e410d820921c506ae0c884eb009223a405c9255109a234449b89af03561744c7c880f1c0906ae0c880490022086c407825314a64dac8864191a966048c0c881ab0f320dfa0d5c049024606440a288e90ac2211c92d83e3035606fc3d783b9036e159412e988f0f76276c24d8de5079238046d18a9114ee37220dfc0b927361d64474884d126e13ac7bc81b70aca0974c478bb722ce03dc5378ba4836f004451841ab91d2211c92d856103564b5c5c841ab80222dca0c8c011171200441c688e924aa23440c88e3f141638720c8c0110ac602745f0413f8022159c2b18c38824708fc024c049024619945914123809202660088b3a809301245c18099019a01245bd4099803e012604c80488213530cc2d8802813323a442689370bb101260088c0511d2212c40f80b90b16079424f8539301e00445f0401f9712004604c8011003e024c0924011800a007c5cb827500222e3400fc01f0091014e3b58123102d00ce46983d10961007e0088033013204fc539880300a635941a5809305120efc330801f050e274c34d81ab2fd1) (ReplayFast.packedGroup 6 0xce00380090022162400e87df0aca006402b80491b5600cc249849f00ca349a02bc019003a00442c4800700ae094cb048b5a80af001c0e78b8c8093001c28a87af172e29445ad40339b2a09d46d5401d803200442c48007172e2e6c5288f3316b500660038019160d00460088b9d000f001c00e80330092162402c856700be015c24c809d0aee195c3c788d3141629c42d6409d80ae1ebca7b80a880af53dc2c4851b00ae0274054809916c258145e240a996ca58145ea409d8a36162404e80990152282c5e240a986be002446988dd051a4a4c41187e106d62eca04ec3b701ed015e28d85890116015c04c8b6128ee2f32045c51b0ace1624004808b01322f3413a849f00ca2eca04cc5770ace0f4426585fa811713ac2b38589001216945f38275093e2534032c8950b59017e02f87af0151017e275851b315e2f441e8805f1806209c33384a5086e01c405494ad29b9017e2b3858914a209d424f8b6f178216b41b588d1125a3de4c128bae80b301242c48033000e0074108836100b21ebc24c806500be00d42b2858900322c34290849b162216b40f285770966234c57f925b029216843f293150e2a111c26f88f480bf0d842b28019161e282c469925b00bd019600c8b03140e2c5a02cc3610032146c5868059162e12946b089291196282c58740598aca162400c8a07093e09d458185ad16162344c3481fe8093001c00e8011021e08fc0c885670022161428d8d7b1af22f4c2bb848d094a0f442d6810d180900ce003801d0092159c02c858900ca00cc3d78499024615dc259808b0cae21dc46985ad1416126c70240338ace0064275916726d6301c2bb80330b05019602482b30a3a149c3d7849900ca02a432b871d2d4a2d82032c01903ae2d944e696a480b3012400889df205201646b68498809300642fb400783a2641c0e8800706de0074c2d804900ca1ebcc2f857d0fde1c5404c8589013a28ccb01409d96ba2cf417d8b64813300442d48c0480cb1614799990700af14545b28a5117cd01260e8800730b6007400c8d7d0f5e641c0de8b16800f07440048395003a0264c8380490ace015c03287af024616243d78109096615f42b387d7001202740a485a10abe28cc22384490b5a234c41e987301f22b3427183d901d6001c1e281e9121618ecac94065802213ac28e802f29862eb424f8f4a80af0d7c00889df205201643d78064809300641c187af16060d741c18183009231445848b1904ee556417e85271262015c586409983a2641c0e8836f0fae007404c8589017e1ebc085857d0212048c49e81048247006451c41098b4a26840848a513115042e05f81d106de1f5c00e801918a215e449e8183020b12cc04e8149026e16842af93df088e1e4421e40bf813216240e8801d003200242d284eb0a3a530c58c8a51027e2db204cc1d1003a004408789df2052085c1af805900cb26cc2b3801900220194bd480f914be0552032c0111aa22944084405980221474604401d817e048c04c81050b1200742b385ab11a2234c496883d00b20194129810b093215dc3c7410b8022582c0e140658b12159c2d588d1125a2ebcb048f790f5e2dba02cc5890ace16ac46988d1125a00640088059051a0ef403281330f5d01665e08baf05f20ef200ec1050b1202fc0918019042215941b080590b561a04469925b0fca1c5408587af093212cc2bb925d32523ee40278111003a02d400c84751605042e0918099020a08442b285890b56234449680190215041605f8123002207440878567047e094c1068499096615dc43b88d3136616aa04cc123017e074411e856706be06dc18a80990b1216ac469883d24b62544c39809f01f20414129805924c61a0438a97b71f722ada082c5670b1216ac469883d12a2027c18a8009073600642d2960916de041410080230d52175c3c081c505d22b041784099817e048c0e8823d036e159c11f8253041a126425985772c5a21dc9bb809884a700243d7836b099e13ea0dbc35f0ace002412981b70b1201642d5868111a620f492d8951119a027c959960916d906de0db87af00223024bed8b7084a7159c004839b047e16242d588d111a624b441e8951180e027c0528b6f0f5e008c47181c5090108fe0088c0a847b074411e98690032095211ec23d0aca043c2c485ab11a6496c4668019163108f6091821180322c6a082c8290209048e05f823d0b1208fc0e8985b0246159c2d588d111a624b441e8951013e582423380090d564aca091d85b0246162400c8b0916325564c83893714d235fa091d85b0b1200643d78cfd0422048c468892d1ef20eec5d586b3184d08fe11e80bf03a2094cc8385892c12159c2d588d1259a24b4c2d85790fae00642d282171afe127c12c8b670966596c0c085a12e9e2d8c11f855e84b32db43ad928b16c5094e0e880190012094c350825597722c0a129c0bf03a2616c11e85890af21f5c00c8b19162e127c2d788d1125a4b341298b13096602740a485a12e9e157c587823f816e110c11f425380321d6c9458b0e847f1acc243423d817e043c11f81d130b608f400887af09f600bc5d88c0911aa4a0c17e82c2847f043c0e88217047b159c0088b71320e25cc5014217803200242d2813e841b00442c2960916e104fe3eb86ab020b08240c040bf803202fc61b8009020a16242d588d311ba))))) (q (q (q (ReplayFast.packedGroup 6 0x641c253817b105a31dc4f48e14891f1f7c5d0823d107605ec92a8655093252ac5954467847a05f41828bb286bb05242cd87d9262a04bc09a8c410b010b4e29f9200859f1a8c66542cd971e1c745e842c7859a48e41639244859b0b343d087ad24610b3691d87a3244d0b1e3d3922e834f069c11e42c382fa28f2159c74307990a664f6813080970f6c0258f6c83ff1514c8f41e9b20e30520f2d095212213bc84c40a98fbe1b6c05483568273095415680ff058102a634f80a902721c02054c5730cce04e4c8480a90b6d04e63ef86db094e0d5a033c5750b6605e40a387f10b361f644478fcb2bd645b4396844d08be157c57a80ef137a12fc09c8066837b1bb491a41a5810e023c03884368323237c516844709a9001e13d818706fe001c12f415d8b424f7c0ae978e803f110c4d840078716001c12a801f04fe5fbc0aa401f85fa20e413b835f0eba0e2c1cb81490b42063416085930ff624c4499886724b621b400f927f059e00d411e835702364c5424e86b32eb6110c69440078f3e00cc00382b305a607a40f2819106ca1c9c13b82fd1f164e6c0ff8933017221b40d282cd072a21f40da835d13f62c0a003c32700660d9400382c3058e06f4ac1884724b649fc0668356800f001cb97803305320d945458167108e496c93f8154800f001c0aac3570db6015a003c0bb0066055405d891f125a56b40034155a4fe055207ec37b01f910bebef929511ad0d6603b94ac86af096417dc253054b0a946898254854b641c97341d783ae0a941ac81e483af0d5c1af81fe83230b4c0eb875d03d1060e0c882fb017a060a045c09d0115064605c80bb032109261d183f7049110ae0f584ac823310ac217811908ce41b21f3c3e71289017e02f848f1a2d128697892fc8613192c18487b4893f091c34b824a89370ab41088309047d125649081df1119124e4e481d5143d123e3ef805f1a021c8c66140a7814e061a245c62528c1121e4d6913a8903422436e908a87930f242a386df0dc648d223fc377308511d623a833d20a241541ff904e88eb020c10841518faa1f4c0a84375898e0dd2165cc0517062f6c2e88b3483b30b2c81590ed03b2439a165c2cb2046076c81042cb83e60b2a233c42f080e41ea21ed17d316a6194822442f8856046420e840520dd0466210841f023110ae402920d084610348fb4429ac5219620e0d37303810f8e17f93bb17190f8653391b887b32f045c68723176d03163af80c4879b1f244bc87ce879348f491b86e7243d0efe2e598ba877b166c1a08201040a2024a9d43bb87e255fc31b802487731d6c19dc3852d990c3e41684b30b3215ccae987d7089a157a149d7df149620e441d925505262fc4c3f8c7e8527015c5de8c01046a30141c58bdb02f6560c59a41b18b4e16446fa41a797a61fc45e7414da69a510444e4111894633ba067c56d052501e697a807880eb300c5ed8bab166a2c5c49f978a805b0cec1ca83b100561a041a6814b06760e5401698f3044a02c439485c10a660c3c039807500ee033c458882b034e0aa42e0811108b205340d883b580561154117c8e116a106c6bf8802a829b154c2ac93792bc608ec28587972d0104461e6802b03c21a042ae854b08d215644df965b094e1a042a5833b0fe62d545a58b5316a21c6c3748ff0819f63cc058802b0d020d3419d82250296051c2ac822f2ffe5f4c0d88111076626fc2f589c700563bac77e8e5b0dd2594c067402d829a05240638147002a00b21d9ced70766002c29943b39dae5fe40f0ce571cfa0784733438d85f2095c186438386d6589a1c0c2b1047e0c1c1bfc03305590df6302860b0e010dee2b689f886f310cc02283da86eb105c44492af05c900160028a96808f00140234365800a61421b1c0051b790d2e0029696867b0014b734333800a32d2193c00516650c360028b6885f7001463042f9800a2e02172c0050a550b8e002852c85c3001429842d3800a30a2163c0051b210b0e0028dd4858300145f242b3800a3032158c00517750ab60028b94854b00146cb4299800a36da148c005130d09fe0028bee84f700145d4425f800a2ffa12cc00517f109560028b1484a700145fe423f800a2fea11ec0051795085e0028d40842300145a7420d800a328a104c00519b907fe0028c2c83d3001461f41e5800a30820ebc005187907460028d0e839f001468641c3800a12820dec0051b9506de0028cf4834b001460f4191800a35da0c6c00517b1060e0028c7c82ab00146d24151800a393a01dc03b0896183a09fc36302a104de1c88597102a24c44238f8b02ca1d642974123ab760fac21b410f80d65992086c56f2c39042e11d810985820932082c7db0fba0212075c0eb01ef0e8ca9d40eb92fa578205fc33529d502a634f8d09150a367cad8409d800a59ba04cc0050ea21faa045c0052f4a34d2032c93901b6038c812405f80be340c38e8cc080bf1c6c38f8cc480b31bbc0c64057800a2b9a024d7350fc900ce0028896803305141b087d304ee0ccc0b04011800a1caa003ce25000b0014003400984020dc456981a50445001e00c8009000e36145ad400983a2001c3d785850032002412985150a362e4c04c8b8e8013001c0e8801100121a845cd401d90520822008c007172e004400c801d000e51dc5ad40118022006400e81d1006613043d7808b04a5) (q (ReplayFast.packedGroup 6 0x8041b5839506a5052e0a585710abe167499440b981722bac62340b9817202ec659423d891204da11cc00702fd01f631f807d129106d6137827304b6359a0d8c45d088204da0aec0012a4e04be225931482270f7c09b40e98d46007204cc1770462022a008c3a125e2128464582bd2ded001e13c8007002216742d180988023001c00884650d4603a409b84a50742044c0bc8015036a583c61a81748227001c0498279013100460748137094a004400392d5022605dc097807714aa0052089c011000e03a409b84a50742044c2ce815d036205d41ac8a490ded06c61d081b500f62164a5692de82bb05e4089c011000e044c04cc23d0471001e04c80e9026e00441f58a791216187c0ae817b000d05762d08f6d030d02660748137002229e42d0850702ba3db436d835700661f7c18e849b013104bea56973f25b5044e2d1832f10150046097811301d204dc2528011151e05ec0bc831f03f65e0c3cb8299036209bc13483e7194d0046097811301d204dc252803309360c740498797047200440bb91c52f060a52089c231040254743cb8007040204d40588113115203a409b859d14820a3c23e8751050504d61d088592f1904be07481370586129409783d5087104be1d082cd10b204d409782b4859b168452084bb0a150b0e2d083a1007e52bc3948174836b57ec4c080b481d303a40da817b063d06d604980e9036a08f6019831a81d303a411e817b03f508f611e8380827315043a88115000a04e489840e98b8a03a20b9d0b501c24712074c17301d20b0c82e91c7081246ea161c0c307f654e498186fe85770aec82980e1202d0aee07180dd21610a668e2829581c6416a0dac177000d05ce36d84a706ae1f7c07480c307f6024c0b981b50b4200d40a4816b00660264a17943d262a113422597b70e22605457e417387f6052401a905d01ba00cc85b809902e6113c22c931507e623ca074c0e907f60a540bd99070126126464580110f2e06344e8823e852b07ec07483fb19160fec047831f00ca129c23a808b08b2115c4c6822683f707ec14a8cbd177d0a561858303173d0a1e541827d81b60384849427982f608f60bb8093000f001c11f40e981d20c7c18e817b006503a61d0975b2f1a080419c80e9094e5c4404540e987425d6cbc6820106720d1c1fd808f026a1e3411e817b01d21a4403240e9aca209e40d380e9105a0efa13ccfd531d108f61fd808f0066126c0324119887e046409b410b933e042a11cc34b036b0044be041a7887619e409b41a1854a015a0ccc6a3094e646a024c71b009104de1828bb3047a05ec09b8b2b047a2e3c0cc8bd3012222743ac81a1179e069c11a8ba1093256945a341a1847a2cac09b8b8f08ce2c340cc8bd301222f446ac8bcd113a1d64166927f124a20741848b468333119c58682872fbe2f1c11e8aef179a641c2538bd11e7e526c04f8b610d4656c43ff4137826e0a1c0cc8467161a2f1c7998f6116c1066609b8b2b17a206640d0831708ce2c341438f3f013e2f1c7b08b612f222de4b8e8bcd1e7a1c920d0cb2b026e06644fa8bd28333119c586828717a2590407c8369047a06645d08279062208e4b4d889d17a506665e78467161a2f445e38bc52f16577442341378782119c5868287026e03e4b2088e517a104de5958ba1071208f42b78369034204dc5e988e5093252ac632884d0d5e24dc0da8743062e1f3c27184e50f920adc3db85bb03fe066422b9518836b2f4cacd8bce826f0684595823d08ce2c34c88874917a204dc5e941a1974208f42b78b2b0b3622749a689f5036a644441684b30f0a01043a584e111e2068422c80cb1a4258a20dac091093252ac090884910da22743ac859b0fb215bc1b493ed0e6e09f438682bb056e139cc4f82f71faa0b44167808f052a06d41da8462852b22749a6863507321f641b4873704fa0aec15b989f059e63cc4284287847a05ec595883b24aa0a6441d9255050e2e3c14a8bc926b62e84bc58bc4852b52ac1e08ba0850f20ec92a8287052a0b0c0af823d179252ac5d087f105310b0e11e817b16550a5611e8287179e0a545e8809117a620ec496817b165663e45e44295908624ac233927f16190a1e11e859908ce2c341af8843125620fc434883b24aa0a1c5d0827705862f3c17e8839061e0a545e380f924fe20b425992dd1f6a2f42187c23d0e2a1c74098817b18ee5e2c70342c3846a08f441d925502f60a662588b2a850f08f42cc828705320c543c187c90f9a180c2b881f50aaa1564259985f30810a6611e817b16560a1c187935b053220ec5e98bcd08ce045411e82c3179e0dbc3a8848686df24b4ae88fcf0262584430486690dca44da187cbcf047a12cc2b7935b02f6166414c88431256119c586842f18ea31e4639927f0d6631dc098836f127a0c3c39984f3200910be11e859910763e6c5e9429988ce2c34421892b047a0a64247842f096a166425984ad03eb0c543c181f50f9912d624787df047a20ec92a849902f62cacb548b79151e12c65e987d1178910be247823d050e20fc45782c30962119c586856d178e2f242538723085e12bc34084d30786646a258c655047912b693f8bce891f641c5e84299891e0a640548bd08533123c5d0827708ce2c341af8287107e21a411e8bcf05fa20e425682c30532383a256cbcf091e2e8411e883b10d6) (ReplayFast.packedGroup 6 0x5fc1e990fb259602cc689848a81df038413e90b32eba01ac2748045213a42bc2638b4b04de2eda04cc66715665d643e68ce71396082a02fc011310a08b4245403b80660c62008c45b011e0044199808b040206140c38099095613ea008c45b011e130c24580ad040200ec338805f09f605fc008811880bf00ec26180350ce202b42458571011e017c07780b10166113c22f829f02fe08040a4859d032a25841aa855f0ea212dc1e240ef891602b410085e102fe004406e84a90959017e01d831f098600d4338848b015a08042b8845b011e03bc2ce801106aa0304061805f00120374be984ac80bf0e840a492830162116422783c5081a157cb5884b700bd03be261803b0ce213cc18f87a9091612243d88d8f09c2023c25880dc8077130c24580ad040215c4047803b01de05fc15385e1079903be01d84c309c2122a01dc4e30986122c79980ad040215c404781490b3a0e8400883550182030c07780b100120c641e6803b01ba25e407b850286ab0e84bc6817481df130c05684e309160804008859d02923ccc2b8845b011e030406183c501de002418c8859079a204401d880301ba25e416540dd81ba12fc26084b481df130c05683c509c6122c1008011074205e42ce81490f3e15c422d808f08b2113c22f88292d620d542af831910b2200c25b80ef05960f3424389790e2a4c3c1ef8ad9317a472420891b5243246ba271c4c3091602b4100857108b6023c27184fb02fe0e8400885b30a060462283c2bb00120c62281d5552fca4a7a27dc2a701660aea003c007018d130e2618ca88097012cc8d44c3811e129c22d84c306320aec059817f0b3a3db2261c4a711f61abc32a8803098609bcc448b43151e22a45ab8c65163d130e5a28b9f04b62ddc54788a917863194594445b867a0ad422d8b45173e09cc12d8265177a2ddc5af84a70caa2a3c45488fb10062f0c3a68b2888b70ad419e827504d209741378b3f16a22cf45a18a8f0caa22a45ab88032e3e2c7a116c0a9151e2acc3339759123622dc362822d2846116c261986c8353315405d81a9176913ce2738d1104de37e2273c27504e63382271ca3f015a122c100806509c302cc0bf4065874204d40ba97070b3a00cc03244df96a209d41308b452f222cfa032c33d0632019226ccaa108ca22da26ac265061907a60418b5716922c0458f87d103d2211cb968d1489a732e4137825b1ad1134688184ef21b9133e834834320e1132e842840720d112d606e84bf20c60d2c83640dd896a037426544b587760d0c25a44cba0be101c83740dd81ba04dc1df90b88983037420490ba897f432c06e907a896b419406e90bc896312a425384ad8916115c11344a99faa5f4c22b84a72a0602b2250d07f210a0eec8384489891209d413784a0891312a405d848918e112a666c82731bcd128667b80bb189d127605c826f13b1042e1cd94f1294a02dc08d810a893732ec361801a892358f494e4411882209d424388eb1835104666d88eb182108de07b82372bc1081e2458a8f3109017e02f826f14c102d61038201016902b60568410891f19bc2478d1f04ca32da247c25704b632921c7c38f2fdd122e245826f04e6099469b448b891609b413a8c98891714a466f40c5818a33443b48d18891309cc6254487890e09d41378cfe890f37b41398cda88eb131c172446780e250c2231c5992629117651382c9122511060ad97c687c3002c1ed41618b2a0f7c25781210226370c0b042cb949a0b2c8da84f523990b2e27783e0805f1fd435a82ca805300bc014443fa5025c1a21dc4a913fd10be0908d5d175e2dd408f8b5c8277250400a813a8853020c1084423b20e094a0abc13d16323564c838c070ada0d9c5d694ab108e20f40ab8121094e1e5c01780e122a510863e787cd04161bfa20fc08f034d107616786a30b62196c5614199862e1c9419f96b70066106c1a08d0b30d220ac35183830332107452c87c8883b129c32a93e70df9106e5599759116e19dc10589f08833044c885441789464d72105c7070415105685f90c709de4282209c4f1213d104620881b504c232ba208c1b519bd0ee62c783b8881b472c8d88343236d0fee1fd864e85cb0fec17242e187f60b821e5c3fb07950f961fd83e483870fec0e14137883204da205c64d026d102620d8136880f105c09b4083810604da202c491026d100e29281368803127409b43ff882a04da1fec413026d0f9e20f813687c7147c09b43df8a2e04da1dfc40d026d0eee2058136876b102409b43a7880e04da1bcc405026d0dbe20181368697100409b434387fe04da188c3fd026d0c3e21181368613108409b4305883a04da181c649026d01262b4804880330e2400c4023872a008a15cc4a505710bfe03383ba853f0cdc14f406180c2122a17ec5030d4d0b56302837885a30e6c56442cd867e0b5215ac2ff07c62d1214ad48d31fe06c20a0c017028108d64018091093106ce1b980b3077a08a2033c77b046a0a5415a8c692bd2579c1a082d11ab20b34a9a943500ce1d543e2940529be06ca168ca73046a05fa166c2b52bce0d0caf48c690b3e1dec1d3856f0c4e12cca1a84288587104409b42b594e62b7214cd3df09662b3a14ac0330ef60a5452d887b18d218b445695e912190a5611a95e9115a29cc0bf96b503650a3e40195d309310a0e3ba8a3a84f3))) (q (ReplayFast.packedGroup 6 0x15200cc023001e017c1868013061a11cc12983a300ce09fc193808b00ae268c3928ae5031a1b2c156827b017659b40fe8018811709a4158405f801e019462d80568047003c01183a502921f6402f82010126022c3f8935f01d603dc4d185cf0b760264a6d80c30182029c1b88a750a21029e01187f1014e18440bd8a46814f1aa4112836b063227f4077409980be1fc478b802304020e94bc64097a0e2480c18792008117003c02f809300ad017e02f806585f2096c108405f8046017c25385b880bf05ec05640238046017c18640238046017e02f817b0915017e1d2953b0ef21dcc02ac4a70bf9008e02b80930027095c17c400f80222cec007800c802304945b8800f1786057c13a8c05002208c44eb401182fe003e0df8013001e0042009cbe100262cec2ca8b89001e097c7998c0b06d605f458e96b3108e20f479f809f0452081401184a711f61b64665400f8d46003c011cc0504c22e22007c68100262cec12f8f33181605f458e8e87123e4954100836706d62f842ca80bb02ce5afc0b18329012e027c08d88b1001e008c0e28223173a28940cd8635019e0bdc178403b8606486a009c17b04bd004612f8f33181605f458e836b25664a4c04f88471e7e210c4959263001e31ec04b958317c1003e7998c0b30d222c4604871d17390026054805701523ccc008800f00123ccc05482711bb9003e0088cb11e6602a4c2d813130be05ec0be8715001e27fc01d801312ba099c5818b6516ba61fc590403b84ca2d6a007c011001e569c6588f33035a04c43e184a3011e0b62009c17d00262eaa008c00f05ee32c45a0801130b604c4c2f817d16961c545a1985d160100467998b3d015200ec5a8400f8022003a01dc26b1689004665880a90022616c098985f02fa1c541398bab172e004e5f38293162d0046ad38cb11e6606b4054800904e22e5c4068b6a801f3ccc05483ae801317d45de40078116335c003800f041209d4004400f84de0ac2006c00f04de0034158400f842200362ce8f6d01d900260538258800f001c00884a300660ccc0458201030e0ddc004800f1f260b74b5a40098116061c1bb80090666061406080c302e20804013800d02b6179c55f400d81165ad40c340098666022c1008007006659840c2818707420d541bb9785049a15442d18353002e002c1668285044a1bc494c4007800e0ccc0458201001201940c240098012001c0734009800e0cf4045833300125d7401d82ba8013080419e800d001661dc28394e7141a088a003c0110192001cbe7805510065c4c00980872862003402280af00be51c4c3b83a10132122c100800903d60c6415a8a7b059600f4a58929e8133199c3228ab280bf032402a8007002650c405784e929ce021cbe79713013205fc993847f19920c6402f40998b3a05d419a83410742088cc424013800e5f3c02a971310060044035807100260c7c03987c1106a15c42db859d02fe026408680e103ca11940598ab509150436268910c8133127410e81a880e701cc06d808986460b1427884ed229901ce039808909e213d488240899e72436a009c00700d60044009805f013203b2009c055100603240fd801280ab001c06480110b32049c076843b021a6214a38809903f6134c143943100da1e24038850f00aa02243398a892221043607681270b32004400380c9045a07ec0a580872862539c2748135008a0804afe970502a6043402a4153a35a45f48de918f225242c40ea84c7041e277464f414b80d601b415f8071011104d6003801101da021c0228127019208b409a83f509d207ec275882d00aa46fc8d691bd06ea44a209ac0452bfa166404481352de9049e2cc80070632195424580ad04025c0c04394af00e207fc2854007800e195407640c594ca1f04a2a8118800f004416d8007063e0314076c0ef04de09cc5de40c58cce2acc1ac8118800f0b6c0648011000e031402f809902a603b2062c80303f60312076c0ed01df32245a840c990f60042009c797002643f406d91c4818b1e5c00991c4815f07ec18f88030f2e004c0b9405583f60c7c02a800680e7442488b84ef21c1004e062826f0b21001e05780e7091a0b6c05780730022004c41383d1087201dc04a80070191004e24682db002201cc2b780af012a122c1e880b1087225b40d8807715c2009c11984b7002664a40a5960f297657da039c073015f123415d833d05b603840718011056a07ec02f809902a640540ee84de80e7039c24682db002201cc15a81fb00be136405980ad01de02cc05880950a2602bc21c8465105203ce4b0817e815f02540588513016602d405792f107424e92057cae112c2031a039c48d05b600440a9857119ae02bc4b6807300be21ec26c80b302fe05c403c929e80e7038c008848d20aa335c057904f036225b403982db01e6121c996905881e7025400340af88a600441e9848d01c602bc82a8e6b05b6054c04a8073004e052c25e80f3097640c440184f120b62994124879c80e7038c82a848d05b600440398077018640c408c905102fe13bc0598803040e017c2cc8a89011103be061817e81cf56bc04540af816202bc04598850916017c11c405581b600440778729007e50c487b82a100aa01c4036844121d643cc86c90d70c5613bc073938d1006226c287883725fe049c23a82e505c2057c87884c90f3e) (q (ReplayFast.packedGroup 6 0x1940be808b003605ec25380a707260c54c12833700960bbc17689410276371c1508a3e8097129c1798ccb116e198402540a780d2022c00783910036641c032849900be35340bd817d014e357409087d12d3a2d72053c165108e496c0538b0716222c2405d88d702c21a0445b40a782ca211c41e93ff29362d9407f8b5a80d3022c00783910036641c03284991a9a05ec253817d06d21c940cc882b062e0f0419f8d4f085e18bc0b493ff108e15b407c883d24b65dcc03482b71e7e106ca938715013e5fb43f4408b801e0e4400d990700ca12646a6817b094e05f42b887ff0a9a022c0cc882b07823d4c217846d02d1022e00d990700ca126402f80b1001e05f469784a70ffe02ec3e88847109620f440f808b047a029c35788fa8163129c3ff854f104e199c1e88417007e0692053cb03160e129c202823d0d5e201cc818b00811715343fc9641293608f407c86af0d7e040447d8b5880ff641c253817d0ae22c6c60380bb0fa2211c425883d103e3db40ff807f01162e6c1af87f90226101411e84850d5e14e447d95f116dd022ec8381991ea62dbc07c813e80ff641c58d8beb03a63d845cd819916dd017e007801b00ca05ec253817d17ae2c3c03f8b63320e2f7c2b68367165a0e4408f95f116f620ec4219255125a24acbde98f900be2f7418a80f10cb61984085407fb20e2f7c0bd8b2d02fa2c3c25388fb0d5e31945d1986907822f741bd8b90803700bc136806502f605f400d802f04e62cf2032c06500eb0c34132821080cb0194799825280cb00cc032827f04be0ab402b818d00fe05dc12a836b011609ec1c58f792fde24c411f83b700ea4a4c17c408b82ee0954c3480e9047e0e3c17c407f864e02ecb8f967904f661a411f406580ae01941188093030101d635f80bd2c7e229411e405b9422125202ac593070a2204441892d107a496cade87fd0ec6013631086b924c63a1ca4d868a805f03b412c817d005e006c0f1402f82f60962015c6eb0379006e014859b066200ac014817f269a227431a87f5280e006a015c02902fe4d3444e863506d61fd4017801b0d0210d401586f2805f21ec014c571005e0134251802907a216dc0ff992b21f2153c2a88553082e2a1c0589429120209e2014c04d094600bc100802902fe01d41b5839512aa1f6c000882900aa088c354846512465f241744029809a128c0178f330ae2051cb5a8377016601fc2db854f0b32191c24c80a7027a022c3cb802900b6038486a40a784020e6c93682ea811701342b884a30b6e153c03a80b325a256c41bb96b5005e0804111808b05525ce43e784333059022e02684a3137a5384063828a80eb15c402684a30b6e16642a9802f02fe255413c80552532022c415986900ea0a14c23896a811705fc1ca82010856255402a836b049e29fa03fc4a30ae215442db404d809a02dc017800f193601fc4aa80550d5e090cac08b1f2aaa115203fc04d193601fc05b802f0402003c799817f0166537c340808b24a60a6a045cb3518062ef41c887d127360d6c42392550eb2496c44080df0fc60eac26d871505ee1f24600404d801e01fc053804d011602ba053c0a724a602be1398b1e80ff00bc0078f33165a2f7c5ed807f02fa02b613a8bb4814f023c0268b51010640b2045cf33001e00bc0f6807f02fa09d453e407f82fe374c0668b0e805f003c01786d50196040c88f4075872a0dac574889e80ab0e54100836b27623b1c0169877250e088c1519596809b323c59a401b801e166c2b8802300aa006c7b886af009a05fc03a807f151e342c24d80cb02060b7c167837d011e627c2348a1b08862cfc58f8b49080a156a03fc023001e166c02a935b00ea01340bf836b00360e7ca4283bd07620f04112954b2fa6107a03ac00f00460154026817f06d63dc41cf87d9094e0ef41d883c12a960b5c16f808f00560ecc117404d9ee21e1c1cf8f330b361f640a396b506ee02cca5c84a7077a28041158abf1b6a013408b8a0f0896135a02ac00f0b3615c402a807502fe032c08185b7001e008c25381b30d220c6c87f4075801e0e641b583b1001e01542cd8075011e2754540808f001e4d3444e863506d60e6401184a70ce2032c081807f077a3af41518b5316a20c0c769407580460c7202ac00f1e66008c1d18a8f01ee0804a66817f12aa0dac9598225013e627c03a88e703920c72011c00f0046006402a808b0fe203ac35494cd00ce08d407b8759151e11cc0bf895510564acc17b809f00ea09cc5a18b1f2b1e2d02045c08b02fa0154547848a811705fc02a80f701d616ec43d82ff2bc2022c1e7899907ae139418b9361011e0372045c067046a0154547887b01160f7c5f3826d16c9022e1d48067046a015407b875901d616ec23987f101160c5cb67408b814e022c46d8b2f1672087c592408b8712048404540a796122e945d7821f1715022ea529741108e2d94588967517d5015603382350fe204f443d80cb02060bfc02a817d0116436c089809983562dea045c08b08322cb2045c121173e2e8c13a840502262eac253910280ab01540bf405f97460484596405580ce08d43f8805f10f60bfc08180cb113a0154047897901162cd45968b1f0226102c883408b82422eac1308b7480bf21ec17f81030196019c11a87f1027a436c089817f00aa2d241398bda80ab22743bc859b26aa) (ReplayFast.packedGroup 6 0x1664002409d8ade001204dc59b000902062ce800480ff05ec0024079894e001203ac4a3000901c62db800480df15d400240658ae20012015c02b12f6486a02bc82d0009015600285710c5a01e2026cabb0009010e2e583da805300a40024033821e4e9200fc07129590076401813d0f2e0b2a009c993000900460be8004800f01bc418400580ae1b6c00283270292007413d8357054a001c0088177072e09540c6807506d600cc156827700260ec410882f72aee0b040d1825b05f1004e12f955b047d0046158809d00ae1b6c0028327003a0d5c152800704be0ac413d829100fe00cc12a82ad031a0154021400580ae00443fa8005003e008c344823f04a600cc1568361031a02ec00980a70561004e009830d006600443fa802300ca342c9ad831c8027004402b82690562019453c80128023015c460825f0102094c1488033055a004411f80fd04aa06342e882f9046201d2008c033055a015c00880650102094c0af804d1076247c96b82c10aee18f412a8021032e063420280bb20f2326c887404da4aa0132040c15f065a015a029c58d073a13e402984f6804300840be81770102086c02b408182fa01d2010c17d02ee0c9c040805700420b6a04ac09b012a4b4206ec0dd01ca47ac204922681cb0c3c09b91ee81bb132c83f40c387ce0de4161905e80d3453c278920a80cf1acc903405f93961082010c17d0023007c1bf8021108e0044026c7d103190086c83825324b600841a3804d00bd0086010804d803e0e440084021907a0084034925b02be0134572848d00cd01a6252842880bf1294214804d06726094246805f00cf0d8403380bb2b06212c41780e509aa08340e782133099019e10b8265036d017e1a7834d003e09e417c825b036e17440e8404d803e0d9436d83570066641c0a88145031a0ab413d978b06c209dc423883d102607f403a80218d460dacc2582292d0e095200fc01f151e057c0c28a7900c9007e253815f030a0e34351812906da5bfcb5a876d2a461be43578005091a0be42bd8147003e110c3b78064803f156c0c6401d81ba015c026802102ee0954034814900ea33f4414801b04be094c25985a10aee00740c686570abe0be4202801e809b01d435180568043003c15881a100660e143ea805f00ae1b6c1c0806704aa075c0a180211102220c0c7883d24b6094c3a0818d0b262444026833a80bf01a44f2805e80d3015c01980c304aa039c03482c0818705dc06140e78846030e01982ad05620554160818529ee0954033c26900fe0c32026c7050099006606391eb018641fa002c01900ce001400d406785f603741c082b1058208fc08e832680331fd400c40058db60d5c01987df0b3e019c073934b2bc6072c3a880050a860374065854103064452073d35b01ba019c1b1832705620b0411f81c7313103760d0800680ff05dc1588057046201fa067c177001902c631686710cda55542dd80b08193423409b91f2818f133c1df813723c1030e1b79200818318a422e40bdaa2a06e483440b7816e478c83083bf23b502de05b813706de47d205bd06b068641ca059d41d2afd02c601280f72869029e1838f5d199e220429a94e8814b25e414c409f813e47a418791ec813f102409b92248127489c18492148117022c8f5921507fe41fa045c08b23ca0f9c834408b858604dc83c404b894a2ae2024c007009605ec0bc808b0fea008c003817b02f2012436d85710b461f640a48093100612cc98a804108920c944a192dd25361c440a092fd012d024e3fa8023000e05ec056811309ce13ac1f182d28093001c0bd817900960124045c4a30bf609d458540498126001c04587f500461b6c0bd85a3074a1f640a48049013e025c6ec85cd2a7a5574248926d0915027e2b895d9285e5e04022847111b21d2ca9e935f0cee082a04bc4a1012e0efc14e92268127001c3fa80230db61554bdc85551452112404585710b460e9404f8ceb025a024c083823302de112cbc08dd90231024e67585a3074a5c4c0498447089e11342258a0f046e557204fc4470b465284520955c812704644c88dd88117168c3ec8149262a0d7462094a10b8d001e003805680d353dc15640078fea008c02587d300be00cc156836100d232fc13d8277000e05dc049825505f215b41c38549061a0dacc13407f84ba0be2034c03300be1fd401180070b4605dc9a581390a86072a02fc01b000d012e129804b005e05ec54782891781012e129817b0999012619794852a55006e032801b1ab2006cc8384990096003c02498f9126e21343e8805e8093012c007801b320e01940bd8b3902fa2bfc1b38b310eb61e7c02f84a700d22c941e08797164e488c02484050bf62cba034c56d06ce1d6c38e97ef24fe0cac48f8925124e24a4496881d10ca208447186af0dfa1bfc47d86810c862c843da80a502b1012e02f800f0036641c032817b094e05f424c804b15fe2ce459b83670ada01a4590949b014a20ec421892d125601fc37f86af2c7e2c9c18a80f080ff199cc7f8113080a023c0f4906a80d305ec25388fb30d222e40cc86af163e2c9c59182e71649012e00d990700ca126402f800f1a9a05ec253817d00fe012c58c815707821f44423883d29363cfc5b6809f0d460b3c113878b2ff1012e032801b094e15c4045806900961a8c16788b9083a0edc3c598b28097)))) (q (q (ReplayFast.packedGroup 6 0x9ec7f8631014e00dc3038026806f03b4336402787ea4b942494017802e63fc05380a8802f1e54972805b002e1a0422b845108ca182c1a4802700a25f4c0d795271b8a10d4098863b208e00dcaa3849902b201aa013d2e50f2a10f40708818802f005c01380438df60f240174027804e1e541e1804325ca410c03c845900be03bc02881af130a26944c680bf289e5e242a687bd2a8e3af40ba81510bdd017e0138459089601e43ca92e500b62824113848f1916092c053931507b6017cc3b4027a5ca1e542e58613057a286c12580b500f206d403f8102802f4b943ca805b2a723af400b85cd0c26282401380b581b610f2013c63700f2116405986d1044e03e42454017a8f2002c00b9485014e4b943ca805b07b6009c0f09314815303b4954406ba332077c0c94037a08e0c140fc8192805750c40d84021887202da00ac037305a41e416d802100fe01ac00a802a80d701fc0358015a74a05a400a406b88ca5f2201bc037002200fc03f806b072a02d4552406b84e6032c05c910e806f00dc21980a902ca006a01bd0c9051601ac139826d23ca539c01b917d1d6617fc42b88930795027e278809e81531184015406980d24802044c07900ae006a037c12d0242006c044880300f201bc993807101360502044c0790216020460a406f80de053c0444099803605fa037cbdd015201e4587806f00e204d45ee804b00f213ac04c82950185026603c8bdd161e052c27581450096056cc7f92d5290a1ef4abf86f70f8a119426e9677066a0ce4128809882b7012c03c8180829713ac03c804b17aa0f7c0a5808f02b605520a5c04b00f20a54047814a828b00445874141976a2f7c5f0835b02c62d2209ec07f027904d60538498821b63fc00c41018ce205ba062d51f0031017e03f800c8097041c025805f062a4d5cbac86090269017e02f84a5023e02040cb817e80bf012c33380a9094a0224037816500e2153c15c864700be031434787550bae0a0455c839b02020464150962e820301f496d807b05e903164e581ee80bf0c4c02f4089825a03b400d8144809704b40a0804b01122bdc07680810cce12940448835015212649ab810100be11940868241048a10fc062410d947e109c086841501b60792086c0d301c204320a2c08102fd02260a280a9093212949ab84650202060c1ac808901c206140c389f72181061e2768412830b429486784ef2185060e51f842700e5051e0dd8146828b199c2528652828304b409e8121810203b2025c667094a05040a2812100960462090c4a5024202a4213804d00ca12640388081027a032c03941458cce129421b804b809618dc080404b8cce012a0a0c12d27ce040209fc13f240205148f0413f828204fa0acc3e702b20c1427890328303023c0aa413f827e47aa0bec57d02c905ee30d8651270e289a0bcc08102e9019e089806682ef00a42454173a2aa0ff48ae41718c5a500204ec09d229d05be0d8807501b9009e2238449010a0fbc01340a5814e02920b4c0cb02cf059c1b58395005a0804763862d02d25ffc02c92f5020e394a0b4c201072a20acbc894bf0601059e065987715960dac100822300024acc340839524ea5e420b2c0a700e1058e18583b882bb31740bf412f825e422490283bf245104be0219089026e48a2021c04302ba04bc97291f102c6468c0ef92e5234601947fe922507ce485c22580b324820594aa3828f09e2456a0b2c6291ffa13ac053855f0a02456c1648a2710be20dc46493f313c644d4a47923282c747c4021815d1ffa63fc981800b316604c4225805682c3029c14184472bee16ec042415d9fda3e743028a2e825f010c833908100ca18147408ffd31fe4c0c053800b07b604c4225807080873ff4321804320ce3a0483e830520ee0584843948f205e019422580b325ca4904825812f09d6029c0ae855f142e14042da903482c341f418290771d023ff40b092410167019422580b282c341f418290771d02190c7fe806508964b94825812f09d6029c0ae855f142e140404f9034825f0a3caa384f12069027e3d080c08087027c184830f241e010c3de8459222603448664043861e0c249078fdd1ffa029c0ae918103e604bc972919f08b2433405384eb1fba3ff4032844b0abe5074280924122ae0b24513885f106e4fcc068912f2226013c02182bc82b70fcc1f885cb07c1027e321809e82b30c141f3908282af0e6c24f415582aa485483f83b5240105560aa83e7077e47ea0aad07106f241e20a9c1310f79030638280c082a31ba43709236813b452c18891548083029c04e8040829b0194235854f00e1030e04780b7816e030c0a5c0b70296418c188906c829702dc1da83ff23b9051e042823b04c50516203920282830d2c1a19226827f0eec8f7413b89664b7209cc43d03b2035406c901d2026076c80a40958c0616ec3e44005812a0012058c0b1000904d620d80048263118c002407d80fa0012096c655000904a69648004824f0cc40024125859e0012090c1ff0009047e3ff8004823b21fc00241118222001208bc3bd0009043e0a68004821733bc002410790f60012012c02500090406559800481ff2a3c00240fd9ab2001207cc89d000903dec8d800481e304c400240ef998e0012076cf6d000903ae9f6800481d34edc002409181220012073d2d10009039646d8004814f) (q (ReplayFast.packedGroup 6 0x860bf8017046232a2005c04b0015005e00b807f19ad005e00b8021311217a2010c017264e01e404d8070802f04b400d4007800e005c0108027827e062c0024021802e001c04b4017802e551c0024017811e001c053806500e200d400280dd0a02112c2af80171fcd001e3e1808f00162b1405880010042029400398ff16a2008c0338b488043002c5628001011e1f0c05880052a3e0064c59804f16a2008c5a48b4b0d6644e491584c92485002e04780790015007e06e80c500090076bfd81c92ccd001604780050017055404580210016007490d83e721090076187830520f1002e0aa808b0042024c83f4005806a001400e80dd00163f9c83f9227053a480400f92310896115c22c92e5025e43448d081e7144e2174985819f01a2460c88c815301dd007e83f829d24023f9c00f400b803a002c01384a1061e0efc9014027802e037400fc0350165005e745830f1fe9002e00e80dd000a00c42788027014e143c28693df097203bc22b8459025e007c46f801700164b94a3c8033210a413424085ed0f4e05ea019c30f230e434c8d285f9042a00e200fc03109e20374163801e8063423c187923a803f005c972801f061e46940609238803f4214846809f2099007600e83dd0032116406f801d07ba01e400284ef003e009e00d8802803b01e400e801f0036200c4bc8068803f222c287401d803a002c982401d803a480483f95150a09007600f801d003201e431880270c0619b2013c137021a029c03c80190ce20a0c2758e8b0f3e18c401a80050192131417188bd0dae4b94032816100024134a0e8a27211d007e22c801f09fe41c200fd8b3089600d4a8a98ff02623a2c06b8ee0803b02f400c40059e563ca4002915500f201d400e915d003e453c31893050ce20fd4c7f800b206e029c0b0931522b204dcc59914a803f00148aa8075003e40dc1df9158803f00148aa807522b20d0c8a58459008a429ca7280d321c500768ac800522aa01d420383bb061e452c8a78795206d0016002914b003a007c013914f076a16fc81b4027803e0074002914b091a008698198ff0016015cc59401f803a00148a5915d06120e9c81b808d229d007601b81270102007c8ae848d004e458400e90370042046200ec0052296103c8a7803121c6035423c8063214e011c232801c80635e5c0184027a2ba009c87180e301c240dcbcb90a6804f1b8c002914b01b211ec81b81c3081e229c0e0914e803f00148a583d105aa009a002c005003e0f0c24683ff013a0fd481b4005800a009e0719036800b019400f83c3091a10b409380f7229e153c04d808108d605c400289e722c2438c89e84770c46018cbda93ef07c9007e0188027003d00c607090a6804f1bb48ae401f891a05cc8ae83c3006e007c81b81a700620364871835922c218643a792d5004d007e2468173006e45742f883c322b2049c21b88352b76020403e801f22ca185c2eb8033228245843d3800121c601849c383fa804f079c8a0402181b20d64871401d8dce457a009c01d00260eec14e8e78803b3f6473e83bf1f61004e7d6830f1ce1001e40180f10931000e2ac87128003001c0018001002601e40aa401380ba01e403281650002012c07e8027002607ec18f801c8027012c001800100f2046432e80210c0a010c0098027007a1874c5380ed00f205fca14837310de2b5201ec003000201e401083d5039a009c025884f064203f408c865d0f2618140218453028e06ec032828f05965a7c341403780ea0152013c01b014e03b4003c273005d000e013800700fe000c0da4007806e000e013808f000600ac37f8007024a150caa18188800700ac2df8002806f00dc0138099002206d2001c04b0cba198c0014037814e00da013c03d004e0114000802b011e0a84043975d07a6092c036823b07ee014402ac06502c90146125880300e6055cb6c403d872a009c0228001011e0a84043975d07a611f4125806d07ee127c287801a804f023c000802b086e00ac2df8026805701d404740278056009c028824b007a18cc1cd810880a31ca4094854f006f049c047402b811e18045428126804f08ec1fb8054800b001492c4001804e016c015803700a2000402f879500ea049c053807d28aa04e202fc037004e00ac028805b0f2a18fc22a405d8102049a02dc0270056039c2a7812680a318c421280e701d2111c52294bc806f00ac0138075006e10940a6404380ca0214223846e806f00dc013402b88ce00aa01bc07501fa1bfc31b847d157100ae0008027024e01f4249400380ca02144e7866a8003009c032800100560f547ea805108a602ac00180a707d62a7a001c02b1faa014410c8465004e016c0018a232fa60a5c4d283d507a601740008043006e515403596b500be012c08380f30da901ae0928c19062e295408786d4808701d431b804280bf057418f405180563f5401383d300ea017c1f483ed00a1017e0328085086a1ac2028c02b004e016c00183d525b6509403a80512b62049a028cfd5134a5f4c14b800106a21a8cb5a83ad02fe25840da402b804e016c03a802b07da539c0d8402b804e01d4028805b010a1834074812300550146032805080b701d40328631084a181c0428051888e16c44f381288007000c0138075036201748214037810a24ec0d74027806e52dc01392e508a900de01392e50311) (ReplayFast.packedGroup 5 0x57c072804d001201fc4018021001601d4089804f008e4802010c04d002a002403f804b178201fc4019477004601245af86b300722e34010893102661ddc000c00116890086019800724b60a349318715008e00843e74039804600cc2c6807f02921d0c1018057173e24cc49a8769257a207c01c404d8012012c0af80e5001201fc401804b019e01345db8bc119620144641811507be44ca026c015001201fc401804b0292013479f964101460284641856d28ee1f4c0a1858d12ce2d7c5db8371095e03ec02b89311266496c157887903e24af47439263173e1114343871700a5015e01187f51f1e04cc1a28b76809b0054a3b87df001201fc401804b1076210c496892b24c61c540118b5f14420f62012c00d0049012e13a8014805310c40c54009802a09d40044017809a005c45a84470095009e0038027123a1f32005c00b0215000e001802880ab002c14c405180160442025c00b0abd00be00580708043473c0ce91bb09da476200ac003005d0026001802f0012004400a8a7d004500560048011177d00260bf801500122cda00ac00917ba0054066800e802b002404880210096125c05d802d221e61dc88d8015193660b2025ce2d186651dc6a2402d800601d43388025804a009a010c003001603e49a5863507321f64004836b022e019401080cb0d2a60f43699535280e3b842af96b901ea0ec41b580f907321f6416b89b70509008600580f9269618d44aa802114aa4ce402540218006255408b836b01f21f64994802d04420b5c387975f007a0082020c00300820402012c04b07f201eca3c8024804f009c04b404fb0161cec08e845709ca011c02589b9018d012e0058127000900e6002811b0071011e00398ff2afe1f32022c0030016002402084b300ae3ed40804043806e006a01ec037000900e62028113090613f2019c0750bf5008600480ea802701bc70c400d800619c2004c00b0012049c0034009803a001400e800b001a002409e804100fe4f3408f807900220f3415980a50e7e1d5c3e688b5027624743bf87dd0026064200ec00b024d005e005855702560412006c00b0012049c03f8005279a5ec400f98b311be1f3a004c00b00361e0c3e687c9012a002409383c103ea0a6438487548017029c00d80030102026c0bb400380f2005c07f800d072a019403f800b06d60494535820112aa22e447d88ef02ce02ac123838300b211f40b282d105560a5c00e87970005002e006801b006e01bc202800b001a006c01b808f00f241e2005c00d003600dc005990700420044041803280430224006c00d004100ce59e8b5316aa2c04bec8b4a8063547c981807702f1))) (q (ReplayFast.packedGroup 3 0x340098b63002e3d82009c0131a7e51dc70d40178002210c4958bdf06ce55ac00988cf1a7d00360058091001a001408d801710764954bde800e802f000c5ea8f6116c50036005807502fa006a005c14f02be05fa001c00300290026003801d0049000e0a7815f02fe000c0218001000e00b400684010075000e0af8002800f1e7c000c00900fe012c5df804b001201fc5da80090096008401b8149006a000409884470f8e23d402a80268003001c0328149000200f40b5816d004e00c404a801705fa1f24005802b0031002e22c83c715550006011807f00162edc5e094f7171a56e4000402382be0392010c04b0012) (q (ReplayFast.packedGroup 2 0x34014800307c6100c4018041190d000e001800b00ea0014006936d007e05ac0fb9118801b000c0058075000a05ac00f84591555002e032802e801301fc001c003015e0052001c0090006003c06680148007000c5878015002202b2001c00b17be000c5b194770029002e006800b003a011400d400d8006) (ReplayFast.packedGroup 0 0x80070012002c03a8015000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37366 : (runProg 6 (evenMask 217) (s37366,get4 s37366 0) p37366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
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
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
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
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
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
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h80 h84 h88 h102 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37366 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3254,Z6692,(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),(R Z4306 u84 84),(R (R (R Z7781 u64 64) u108 108) u128 128),(R u93 Z1070 93)⟩,⟨Z1821,(R (R Z5051 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u113 Z2549 113),(R Z5761 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z141,Z3614,Z6869,Z141⟩,⟨(R u93 Z1293 93),Z4547,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1996,(R Z5289 u103 103),Z1996,Z1996⟩,⟨Z2734,Z6012,Z2734,Z2734⟩⟩,⟨⟨(R Z483 u12 12),Z3823,(R (R Z7136 u64 64) u128 128),(R Z483 u12 12)⟩,⟨Z1420,(R (R (R Z4905 u12 12) u76 76) u84 84),Z1420,Z1420⟩,⟨Z2230,(R Z5400 u84 84),Z2230,Z2230⟩,⟨(R (R Z2892 u88 88) u128 128),Z6216,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4098 u12 12) u76 76),(R Z7547 u108 108),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1555 29),(R (R Z4974 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2365 109),Z5570,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3034,Z6520,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3337,Z6734,(R u65 Z30 65)⟩,⟨Z1140,Z4358,(R (R Z7816 u64 64) u128 128),Z1140⟩,⟨Z1837,Z5122,Z1837,Z1837⟩,⟨(R u49 Z2586 49),(R Z5824 u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3680,Z6924,(R u8 Z249 8)⟩,⟨Z1343,(R Z4626 u103 103),Z1343,Z1343⟩,⟨(R Z2051 u38 38),(R Z5321 u84 84),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2775,(R Z6074 u108 108),Z2775,Z2775⟩⟩,⟨⟨Z531,Z3874,(R (R Z7172 u64 64) u128 128),Z531⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z4922 u12 12) u76 76),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2253,Z5430,Z2253,Z2253⟩,⟨Z2964,Z6278,Z2964,Z2964⟩⟩,⟨⟨Z907,(R (R Z4115 u12 12) u76 76),(R (R (R Z7617 u64 64) u108 108) u128 128),Z907⟩,⟨(R u93 Z1593 93),(R (R Z4992 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),Z5615,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3054,Z6556,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R (R Z6805 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1190,Z4415,(R (R Z7848 u64 64) u128 128),Z1190⟩,⟨(R Z1870 u108 108),Z5189,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2626,Z5853,Z2626,Z2626⟩⟩,⟨⟨Z340,Z3729,(R Z7002 u108 108),Z340⟩,⟨Z1368,Z4660,Z1368,Z1368⟩,⟨Z2136,(R Z5345 u84 84),Z2136,Z2136⟩,⟨Z2810,Z6120,Z2810,Z2810⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4052 u12 12) u76 76),(R (R Z7331 u64 64) u128 128),(R Z563 u76 76)⟩,⟨(R u93 Z1490 93),(R (R (R Z4939 u12 12) u76 76) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2312 45),(R Z5483 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2987,Z6394,Z2987,Z2987⟩⟩,⟨⟨Z962,Z4194,Z7708,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5010 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2496 49),Z5662,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3087,(R (R Z6598 u64 64) u128 128),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,Z6840,(R u1 Z100 1)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4487,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R u102 Z1967 102),Z5230,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2665,Z5968,Z2665,Z2665⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3767,Z7066,(R u24 (R u8 Z369 8) 24)⟩,⟨Z1396,Z4703,Z1396,Z1396⟩,⟨(R Z2184 u108 108),(R Z5370 u84 84),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u24 Z2844 24),(R (R Z6166 u64 64) u128 128),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4074 u12 12) u76 76),(R (R Z7394 u64 64) u128 128),(R Z745 u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z4956 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,(R Z5534 u103 103),Z2329,Z2329⟩,⟨Z3011,Z6434,Z3011,Z3011⟩⟩,⟨⟨(R u24 Z996 24),Z4247,(R (R Z7740 u64 64) u128 128),(R u24 Z996 24)⟩,⟨Z1782,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1782,Z1782⟩,⟨(R u113 Z2517 113),Z5715,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3179 u64 64),(R Z6644 u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3261 u128 128),Z6704,(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),Z4316,(R (R Z7795 u64 64) u128 128),(R u93 Z1083 93)⟩,⟨Z1825,(R (R Z5055 u12 12) u76 76),Z1825,Z1825⟩,⟨(R u113 Z2553 113),(R Z5767 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3620,(R (R Z6877 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨Z1321,(R Z4559 u103 103),Z1321,Z1321⟩,⟨Z2002,Z5300,Z2002,Z2002⟩,⟨Z2749,Z6024,Z2749,Z2749⟩⟩,⟨⟨Z502,Z3847,Z7143,Z502⟩,⟨Z1428,(R (R Z4909 u12 12) u76 76),Z1428,Z1428⟩,⟨(R Z2236 u108 108),(R Z5405 u84 84),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2927 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z830,(R (R Z4102 u12 12) u76 76),(R (R Z7560 u64 64) u128 128),Z830⟩,⟨(R u29 Z1565 29),(R (R Z4978 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2385 45),Z5583,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3041,(R (R Z6532 u64 64) u128 128),Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z35,Z3352,(R Z6741 u108 108),Z35⟩,⟨(R Z1145 u88 88),Z4367,(R (R (R Z7826 u64 64) u108 108) u128 128),(R Z1145 u88 88)⟩,⟨Z1850,Z5133,Z1850,Z1850⟩,⟨(R u49 Z2590 49),(R Z5833 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3704,(R Z6952 u108 108),(R u102 Z282 102)⟩,⟨Z1347,(R Z4636 u103 103),Z1347,Z1347⟩,⟨Z2073,(R Z5325 u84 84),Z2073,Z2073⟩,⟨(R u102 Z2779 102),Z6084,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z536 u12 12),Z3878,Z7240,(R Z536 u12 12)⟩,⟨(R u29 Z1473 29),(R (R Z4926 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2263,Z5448,Z2263,Z2263⟩,⟨Z2970,(R (R Z6290 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨Z928,(R (R Z4120 u12 12) u76 76),(R (R Z7629 u64 64) u128 128),Z928⟩,⟨Z1606,(R (R Z4997 u12 12) u76 76),Z1606,Z1606⟩,⟨(R Z2457 u16 16),Z5633,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3061,(R (R Z6568 u64 64) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,Z6812,(R u65 Z67 65)⟩,⟨(R Z1196 u88 88),Z4430,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z5196 u84 84),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2645,Z5860,Z2645,Z2645⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3738,(R (R Z7015 u64 64) u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨Z1380,Z4666,Z1380,Z1380⟩,⟨Z2152,(R (R Z5355 u84 84) u103 103),Z2152,Z2152⟩,⟨Z2820,Z6136,Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4058 u12 12) u76 76) u84 84),(R (R Z7352 u64 64) u128 128),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),(R (R (R (R Z4944 u12 12) u76 76) u84 84) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),Z5492,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2991,Z6408,Z2991,Z2991⟩⟩,⟨⟨Z982,Z4200,(R Z7712 u108 108),Z982⟩,⟨(R Z1734 u38 38),(R (R Z5015 u12 12) u76 76),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2505 49),(R Z5680 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6604 u108 108),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R (R Z6847 u64 64) u128 128),(R u1 Z104 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4507,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u102 Z1971 102),Z5241,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2675,Z5980,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z421 1),Z3793,(R (R Z7094 u64 64) u128 128),(R u1 Z421 1)⟩,⟨Z1406,Z4712,Z1406,Z1406⟩,⟨(R Z2188 u108 108),(R Z5375 u84 84),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u24 Z2853 24),Z6178,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z750,(R (R Z4078 u12 12) u76 76),(R Z7494 u108 108),Z750⟩,⟨(R u93 Z1527 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2335 45),Z5539,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3018,Z6444,Z3018,Z3018⟩⟩,⟨⟨(R u24 Z1000 24),(R Z4256 u84 84),(R Z7749 u108 108),(R u24 Z1000 24)⟩,⟨Z1799,(R (R Z5039 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u113 Z2521 113),(R Z5729 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3183,(R (R (R Z6651 u64 64) u108 108) u128 128),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,Z6713,(R u65 Z22 65)⟩,⟨(R u24 Z1108 24),Z4332,(R Z7800 u108 108),(R u24 Z1108 24)⟩,⟨Z1829,(R Z5077 u84 84),Z1829,Z1829⟩,⟨(R u113 Z2557 113),Z5775,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3637,Z6885,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1328,Z4575,Z1328,Z1328⟩,⟨(R u8 Z2037 8),Z5311,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2764,Z6034,Z2764,Z2764⟩⟩,⟨⟨(R Z506 u76 76),Z3856,(R Z7152 u108 108),(R Z506 u76 76)⟩,⟨Z1440,(R (R Z4914 u12 12) u76 76),Z1440,Z1440⟩,⟨(R Z2240 u108 108),(R Z5412 u84 84),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u113 Z2939 113),Z6252,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4106 u12 12) u76 76),Z7582,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1569 29),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2395 45),Z5593,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3045,(R Z6541 u108 108),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,Z6768,(R u1 Z39 1)⟩,⟨(R u24 Z1149 24),Z4379,(R (R (R Z7832 u64 64) u108 108) u128 128),(R u24 Z1149 24)⟩,⟨Z1857,(R Z5168 u103 103),Z1857,Z1857⟩,⟨(R u113 Z2604 113),Z5840,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3715,Z6984,(R u102 Z292 102)⟩,⟨Z1353,(R Z4643 u103 103),Z1353,Z1353⟩,⟨Z2107,(R Z5330 u84 84),Z2107,Z2107⟩,⟨Z2792,Z6096,Z2792,Z2792⟩⟩,⟨⟨Z554,Z3882,(R Z7275 u108 108),Z554⟩,⟨(R u29 Z1477 29),(R (R Z4931 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2267 u12 12),(R Z5456 u103 103),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2976,Z6358,Z2976,Z2976⟩⟩,⟨⟨(R Z933 u84 84),(R Z4160 u103 103),Z7694,(R Z933 u84 84)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5001 u12 12) u76 76),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5640,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3068,Z6578,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,Z6830,(R u65 Z71 65)⟩,⟨Z1200,Z4446,Z1200,Z1200⟩,⟨(R u102 Z1956 102),(R Z5206 u84 84),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2650,Z5938,Z2650,Z2650⟩⟩,⟨⟨(R u8 Z354 8),Z3758,(R (R (R Z7021 u64 64) u108 108) u128 128),(R u8 Z354 8)⟩,⟨Z1384,Z4679,Z1384,Z1384⟩,⟨Z2159,(R Z5360 u84 84),Z2159,Z2159⟩,⟨(R Z2834 u103 103),(R Z6144 u108 108),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4063 u12 12) u76 76),(R Z7370 u108 108),(R Z692 u16 16)⟩,⟨(R u93 Z1498 93),(R (R (R Z4948 u12 12) u76 76) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),Z5498,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2995,Z6416,Z2995,Z2995⟩⟩,⟨⟨(R Z986 u84 84),Z4216,(R (R Z7726 u64 64) u128 128),(R Z986 u84 84)⟩,⟨(R u102 Z1749 102),(R (R Z5019 u12 12) u76 76),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2509 113),Z5695,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3105,Z6616,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3581,(R (R Z6855 u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R u24 Z1219 24),(R Z4523 u103 103),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u102 Z1975 102),Z5264,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2679 u84 84),Z5994,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u65 Z446 65),Z3799,Z7118,(R u65 Z446 65)⟩,⟨Z1410,Z4719,Z1410,Z1410⟩,⟨Z2199,(R Z5380 u84 84),Z2199,Z2199⟩,⟨Z2869,Z6192,Z2869,Z2869⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4083 u12 12) u76 76),Z7512,(R u80 Z758 80)⟩,⟨(R u93 Z1531 93),(R (R Z4965 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5550,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3025,Z6498,Z3025,Z3025⟩⟩,⟨⟨Z1004,(R Z4272 u84 84),(R (R Z7762 u64 64) u128 128),Z1004⟩,⟨(R Z1812 u103 103),(R (R Z5043 u12 12) u76 76),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2525 49),Z5736,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3208 u128 128),Z6662,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,Z6723,(R u65 Z26 65)⟩,⟨Z1127,Z4343,Z7805,Z1127⟩,⟨Z1833,(R Z5083 u84 84),Z1833,Z1833⟩,⟨(R u49 Z2576 49),(R Z5819 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3644,(R Z6894 u108 108),(R u65 Z232 65)⟩,⟨Z1336,Z4588,Z1336,Z1336⟩,⟨Z2047,(R Z5316 u84 84),Z2047,Z2047⟩,⟨Z2771,Z6058,Z2771,Z2771⟩⟩,⟨⟨(R Z511 u76 76),Z3863,(R (R (R Z7157 u64 64) u108 108) u128 128),(R Z511 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z4918 u12 12) u76 76),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2245,(R Z5416 u84 84),Z2245,Z2245⟩,⟨Z2953,Z6260,Z2953,Z2953⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4110 u12 12) u76 76),Z7606,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),(R (R Z4988 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2409 109),Z5605,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3049,Z6548,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3428,Z6793,(R u1 Z43 1)⟩,⟨Z1161,Z4399,(R (R Z7841 u64 64) u128 128),Z1161⟩,⟨(R Z1866 u108 108),Z5177,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2614 113),Z5845,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3722,Z6992,(R u8 Z308 8)⟩,⟨Z1357,Z4651,Z1357,Z1357⟩,⟨(R u109 Z2121 109),(R Z5337 u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2801,Z6107,Z2801,Z2801⟩⟩,⟨⟨(R Z559 u76 76),Z3886,(R (R Z7289 u64 64) u128 128),(R Z559 u76 76)⟩,⟨(R u93 Z1486 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),(R Z5465 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2983,(R Z6374 u108 108),Z2983,Z2983⟩⟩,⟨⟨Z957,Z4184,Z7703,Z957⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5006 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),Z5653,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3077 u64 64),Z6586,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,Z6836,(R u1 Z90 1)⟩,⟨(R u24 Z1205 24),Z4466,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u102 Z1963 102),Z5224,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2654,Z5960,Z2654,Z2654⟩⟩,⟨⟨(R u8 Z360 8),Z3762,Z7057,(R u8 Z360 8)⟩,⟨Z1391,Z4686,Z1391,Z1391⟩,⟨Z2179,(R (R Z5365 u84 84) u103 103),Z2179,Z2179⟩,⟨(R Z2839 u103 103),Z6154,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z696,(R (R Z4068 u12 12) u76 76),(R (R (R Z7382 u64 64) u108 108) u128 128),Z696⟩,⟨(R u29 Z1503 29),(R (R Z4952 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2324 109),(R Z5524 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2999,(R Z6424 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z992,Z4231,(R (R Z7732 u64 64) u128 128),Z992⟩,⟨(R u102 Z1756 102),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2513 113),(R Z5709 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6630 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,(R (R Z6862 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),Z4535,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1984,Z5276,Z1984,Z1984⟩,⟨(R u113 Z2714 113),(R Z6002 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z3816,Z7122,Z459⟩,⟨Z1414,Z4730,Z1414,Z1414⟩,⟨Z2211,(R (R Z5394 u84 84) u103 103),Z2211,Z2211⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z6206 u108 108),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z807 80),(R (R (R Z4092 u12 12) u76 76) u103 103),(R (R Z7530 u64 64) u128 128),(R u80 Z807 80)⟩,⟨(R u93 Z1535 93),(R (R Z4969 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),(R Z5562 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3030,(R Z6506 u108 108),Z3030,Z3030⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4292 u84 84),Z7774,(R u24 Z1008 24)⟩,⟨(R Z1817 u103 103),(R (R Z5047 u12 12) u76 76),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2529 49),Z5747,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3233 u64 64),Z6676,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3258 u128 128),Z6696,(R u1 Z5 1)⟩,⟨(R u93 Z1076 93),(R Z4308 u84 84),(R (R Z7786 u64 64) u128 128),(R u93 Z1076 93)⟩,⟨Z1822,(R (R Z5052 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u113 Z2550 113),(R Z5764 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3615,Z6872,(R u8 Z160 8)⟩,⟨(R u93 Z1299 93),Z4548,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1998,(R Z5291 u103 103),Z1998,Z1998⟩,⟨Z2736,Z6016,Z2736,Z2736⟩⟩,⟨⟨Z491,Z3824,Z7137,Z491⟩,⟨Z1422,(R (R Z4906 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2231,(R Z5401 u84 84),Z2231,Z2231⟩,⟨Z2893,Z6220,Z2893,Z2893⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4099 u12 12) u76 76),(R (R (R Z7551 u64 64) u108 108) u128 128),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1556 29),(R (R Z4975 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2382,Z5572,Z2382,Z2382⟩,⟨Z3035,Z6524,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3339,Z6735,(R u65 Z31 65)⟩,⟨(R Z1142 u88 88),Z4362,(R (R Z7817 u64 64) u128 128),(R Z1142 u88 88)⟩,⟨Z1838,Z5123,Z1838,Z1838⟩,⟨(R u49 Z2587 49),(R Z5826 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3682,(R Z6925 u108 108),(R u8 Z258 8)⟩,⟨Z1344,(R Z4627 u103 103),Z1344,Z1344⟩,⟨(R u102 Z2067 102),(R Z5322 u84 84),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u102 Z2776 102),Z6078,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z532,Z3875,Z7177,Z532⟩,⟨(R u29 Z1468 29),(R (R Z4923 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2254,Z5433,Z2254,Z2254⟩,⟨Z2965,Z6282,Z2965,Z2965⟩⟩,⟨⟨Z908,(R (R Z4116 u12 12) u76 76),Z7618,Z908⟩,⟨(R u93 Z1594 93),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2424 109),(R Z5625 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3055,Z6560,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,Z6807,(R u65 Z64 65)⟩,⟨Z1193,Z4416,(R (R Z7850 u64 64) u128 128),Z1193⟩,⟨Z1871,Z5190,Z1871,Z1871⟩,⟨Z2628,Z5854,Z2628,Z2628⟩⟩,⟨⟨Z343,Z3733,Z7007,Z343⟩,⟨Z1369,Z4662,Z1369,Z1369⟩,⟨Z2149,(R Z5349 u84 84),Z2149,Z2149⟩,⟨Z2815,Z6126,Z2815,Z2815⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4054 u12 12) u76 76),Z7344,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R (R (R Z4940 u12 12) u76 76) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),(R Z5484 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2988,(R (R Z6398 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨Z979,Z4195,Z7709,Z979⟩,⟨Z1712,(R (R Z5011 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u49 Z2497 49),Z5666,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3093,(R (R Z6599 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3506,(R Z6841 u108 108),(R u1 Z101 1)⟩,⟨(R u24 Z1212 24),Z4490,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u102 Z1968 102),Z5231,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2666,Z5974,Z2666,Z2666⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3769,(R (R Z7067 u64 64) u128 128),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1401,Z4706,Z1401,Z1401⟩,⟨(R Z2185 u108 108),(R Z5371 u84 84),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2846,(R (R Z6168 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4075 u12 12) u76 76),(R (R Z7396 u64 64) u128 128),(R Z746 u16 16)⟩,⟨(R u29 Z1508 29),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2330 45),Z5535,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3012,Z6436,Z3012,Z3012⟩⟩,⟨⟨Z997,Z4248,(R Z7741 u108 108),Z997⟩,⟨Z1783,(R (R Z5036 u12 12) u76 76),Z1783,Z1783⟩,⟨(R u113 Z2518 113),Z5716,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3180 u64 64),(R Z6648 u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3263,(R (R Z6708 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1091,Z4322,(R (R Z7796 u64 64) u128 128),Z1091⟩,⟨Z1826,(R (R Z5056 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u113 Z2554 113),Z5768,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3632,(R (R Z6880 u64 64) u128 128),(R (R Z190 u72 72) u84 84)⟩,⟨Z1322,(R Z4560 u103 103),Z1322,Z1322⟩,⟨Z2003,Z5301,Z2003,Z2003⟩,⟨(R Z2757 u38 38),(R (R Z6026 u64 64) u128 128),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z503,Z3849,(R (R Z7144 u64 64) u128 128),Z503⟩,⟨Z1431,(R (R Z4910 u12 12) u76 76),Z1431,Z1431⟩,⟨(R Z2237 u108 108),(R Z5408 u84 84),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2928 113),Z6238,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4103 u12 12) u76 76),(R (R Z7563 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),(R (R Z4979 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2386 45),Z5585,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3042,Z6534,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3355,Z6742,(R u1 Z36 1)⟩,⟨Z1146,Z4368,(R (R (R Z7829 u64 64) u108 108) u128 128),Z1146⟩,⟨Z1851,Z5135,Z1851,Z1851⟩,⟨(R u49 Z2591 49),(R Z5834 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3707,(R (R Z6958 u64 64) u128 128),(R u102 Z283 102)⟩,⟨Z1348,(R Z4639 u103 103),Z1348,Z1348⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5326 u84 84),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u102 Z2780 102),Z6086,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z538,Z3879,Z7246,Z538⟩,⟨(R u29 Z1474 29),(R (R Z4927 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2264 u12 12),Z5452,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2972,(R (R Z6292 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨(R Z930 u84 84),(R Z4128 u84 84),(R (R Z7631 u64 64) u128 128),(R Z930 u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4998 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5634,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3062,Z6572,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3464,Z6813,(R u65 Z68 65)⟩,⟨(R Z1197 u88 88),(R Z4440 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u102 Z1951 102),(R Z5197 u84 84),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2646,Z5866,Z2646,Z2646⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3739,(R Z7016 u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨Z1381,Z4667,Z1381,Z1381⟩,⟨Z2156,(R Z5357 u84 84),Z2156,Z2156⟩,⟨Z2822,Z6138,Z2822,Z2822⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4059 u12 12) u76 76) u84 84),(R (R Z7361 u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),(R (R (R Z4945 u12 12) u76 76) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),Z5493,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2992,Z6410,Z2992,Z2992⟩⟩,⟨⟨(R Z983 u84 84),Z4206,(R Z7715 u108 108),(R Z983 u84 84)⟩,⟨(R Z1735 u38 38),(R (R Z5016 u12 12) u76 76),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2506 113),(R Z5682 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3102 u108 108),Z6606,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,Z6848,(R u65 Z115 65)⟩,⟨(R u24 Z1216 24),Z4510,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u102 Z1972 102),Z5252,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2676 u84 84),Z5988,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3794,Z7096,(R u65 Z434 65)⟩,⟨Z1407,Z4714,Z1407,Z1407⟩,⟨Z2189,(R Z5376 u84 84),Z2189,Z2189⟩,⟨(R u24 Z2856 24),Z6182,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4079 u12 12) u76 76),Z7495,(R u80 Z755 80)⟩,⟨(R u93 Z1528 93),(R (R Z4962 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2336 45),Z5540,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3019,(R (R Z6448 u64 64) u128 128),Z3019,Z3019⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4258 u84 84),(R (R (R Z7753 u64 64) u108 108) u128 128),(R u24 Z1001 24)⟩,⟨Z1800,(R (R Z5040 u12 12) u76 76),Z1800,Z1800⟩,⟨Z2522,(R Z5730 u103 103),Z2522,Z2522⟩,⟨(R Z3205 u128 128),(R (R (R Z6652 u64 64) u108 108) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3323,Z6717,(R u65 Z23 65)⟩,⟨(R u24 Z1111 24),(R Z4338 u103 103),(R Z7801 u108 108),(R u24 Z1111 24)⟩,⟨Z1830,(R Z5078 u84 84),Z1830,Z1830⟩,⟨(R u113 Z2558 113),Z5776,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,Z6890,(R u1 Z195 1)⟩,⟨Z1329,Z4576,Z1329,Z1329⟩,⟨Z2038,(R Z5313 u84 84),Z2038,Z2038⟩,⟨(R u102 Z2768 102),Z6038,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R Z507 u76 76),Z3857,(R Z7153 u108 108),(R Z507 u76 76)⟩,⟨Z1443,(R (R Z4915 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2241,(R Z5413 u84 84),Z2241,Z2241⟩,⟨Z2942,Z6254,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4107 u12 12) u76 76),(R (R Z7587 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2396 45),Z5598,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3046,(R Z6542 u108 108),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3422,Z6773,(R u1 Z40 1)⟩,⟨(R u24 Z1154 24),Z4384,Z7834,(R u24 Z1154 24)⟩,⟨Z1860,(R Z5169 u103 103),Z1860,Z1860⟩,⟨(R u113 Z2605 113),Z5841,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3716,(R Z6985 u108 108),(R u102 Z293 102)⟩,⟨Z1354,(R Z4644 u103 103),Z1354,Z1354⟩,⟨(R u109 Z2110 109),(R (R Z5332 u84 84) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2795,(R (R Z6098 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z555,Z3883,(R (R (R Z7277 u64 64) u108 108) u128 128),Z555⟩,⟨(R u29 Z1483 29),(R (R Z4932 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2268 u12 12),Z5457,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2978,Z6362,Z2978,Z2978⟩⟩,⟨⟨Z934,Z4164,(R (R Z7696 u64 64) u128 128),Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5002 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2470 80),Z5644,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3072,Z6580,Z3072,Z3072⟩⟩⟩,⟨⟨⟨Z87,Z3489,Z6831,Z87⟩,⟨(R u24 Z1202 24),Z4447,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u102 Z1957 102),(R Z5207 u84 84),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2651,Z5954,Z2651,Z2651⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3759,(R (R Z7026 u64 64) u128 128),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1385,Z4680,Z1385,Z1385⟩,⟨Z2161,(R Z5361 u84 84),Z2161,Z2161⟩,⟨(R Z2836 u103 103),Z6146,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4064 u12 12) u76 76),Z7375,(R Z693 u16 16)⟩,⟨(R u93 Z1499 93),(R (R (R Z4949 u12 12) u76 76) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),Z5505,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2996,Z6418,Z2996,Z2996⟩⟩,⟨⟨Z988,(R Z4223 u103 103),(R (R Z7729 u64 64) u128 128),Z988⟩,⟨(R u102 Z1750 102),(R (R Z5020 u12 12) u76 76),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2510 113),Z5699,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6620,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3582,(R Z6856 u108 108),(R u65 Z125 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R Z4524 u103 103),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u102 Z1976 102),(R Z5269 u103 103),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R Z2680 u84 84),Z5996,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u65 Z447 65),Z3811,Z7119,(R u65 Z447 65)⟩,⟨Z1411,Z4723,Z1411,Z1411⟩,⟨Z2205,(R Z5381 u84 84),Z2205,Z2205⟩,⟨Z2872,Z6194,Z2872,Z2872⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4084 u12 12) u76 76),(R Z7515 u108 108),(R u80 Z759 80)⟩,⟨(R u93 Z1532 93),(R (R Z4966 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2358 109),(R Z5559 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3026,Z6500,Z3026,Z3026⟩⟩,⟨⟨Z1005,(R Z4274 u84 84),(R (R Z7767 u64 64) u128 128),Z1005⟩,⟨(R Z1813 u103 103),(R (R Z5044 u12 12) u76 76),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2526 49),Z5740,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3209,Z6664,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3331,(R Z6724 u108 108),(R u65 Z27 65)⟩,⟨Z1128,Z4346,(R (R Z7807 u64 64) u128 128),Z1128⟩,⟨Z1834,(R Z5084 u84 84),Z1834,Z1834⟩,⟨(R u49 Z2577 49),(R Z5821 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3647,(R (R Z6900 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1337,(R Z4622 u103 103),Z1337,Z1337⟩,⟨(R u8 Z2048 8),(R Z5317 u84 84),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u102 Z2772 102),Z6062,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z512,Z3866,Z7160,Z512⟩,⟨(R Z1462 u76 76),(R (R Z4919 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2247,Z5420,Z2247,Z2247⟩,⟨Z2958,(R Z6268 u108 108),Z2958,Z2958⟩⟩,⟨⟨Z883,(R (R Z4111 u12 12) u76 76),(R (R Z7611 u64 64) u128 128),Z883⟩,⟨(R u93 Z1590 93),(R (R Z4989 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2411 109),Z5606,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3050,Z6550,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,Z6795,(R u1 Z44 1)⟩,⟨Z1167,Z4403,(R (R Z7842 u64 64) u128 128),Z1167⟩,⟨Z1867,Z5180,Z1867,Z1867⟩,⟨(R u113 Z2615 113),Z5848,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3724,(R Z6994 u108 108),(R u8 Z309 8)⟩,⟨Z1358,Z4656,Z1358,Z1358⟩,⟨(R u109 Z2122 109),(R Z5338 u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2802,Z6108,Z2802,Z2802⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z3899 u12 12) u76 76),(R (R Z7291 u64 64) u128 128),(R Z560 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z4936 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2301 45),Z5469,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2984,Z6378,Z2984,Z2984⟩⟩,⟨⟨Z958,Z4187,(R (R Z7704 u64 64) u128 128),Z958⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5007 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2492 49),Z5657,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3078 u64 64),Z6588,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,Z6837,(R u1 Z91 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4474,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u102 Z1964 102),Z5225,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2659,Z5962,Z2659,Z2659⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3763,Z7059,(R u24 (R u8 Z363 8) 24)⟩,⟨Z1393,Z4687,Z1393,Z1393⟩,⟨Z2180,(R Z5366 u84 84),Z2180,Z2180⟩,⟨Z2840,Z6156,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4070 u12 12) u76 76),Z7383,(R u80 Z708 80)⟩,⟨(R u29 Z1504 29),(R (R Z4953 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2325 109),Z5526,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3005,Z6426,Z3005,Z3005⟩⟩,⟨⟨Z993,Z4232,Z7733,Z993⟩,⟨Z1762,(R (R (R Z5032 u12 12) u76 76) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2514 113),Z5710,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6632 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,(R Z6863 u108 108),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),Z4538,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1987,(R Z5286 u103 103),Z1987,Z1987⟩,⟨(R u113 Z2719 113),(R Z6004 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z466,Z3817,Z7125,Z466⟩,⟨Z1415,Z4731,Z1415,Z1415⟩,⟨Z2212,(R (R Z5395 u84 84) u103 103),Z2212,Z2212⟩,⟨(R Z2889 u88 88),(R Z6208 u108 108),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4094 u12 12) u76 76),(R (R Z7538 u64 64) u128 128),(R u80 Z813 80)⟩,⟨(R u93 Z1536 93),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2362 109),(R Z5563 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3031,(R Z6508 u108 108),Z3031,Z3031⟩⟩,⟨⟨Z1009,(R Z4296 u84 84),(R (R Z7775 u64 64) u128 128),Z1009⟩,⟨Z1818,(R (R Z5048 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u49 Z2530 49),Z5748,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3234 u64 64),Z6680,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3259 u128 128),(R (R Z6698 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u93 Z1077 93),(R Z4312 u84 84),(R (R Z7790 u64 64) u128 128),(R u93 Z1077 93)⟩,⟨Z1823,(R (R Z5053 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u113 Z2551 113),(R Z5765 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3618,(R (R Z6873 u64 64) u128 128),(R Z165 u12 12)⟩,⟨Z1304,Z4551,Z1304,Z1304⟩,⟨Z1999,Z5298,Z1999,Z1999⟩,⟨Z2743,Z6020,Z2743,Z2743⟩⟩,⟨⟨Z492,Z3830,(R Z7138 u108 108),Z492⟩,⟨Z1424,(R (R Z4907 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2232,(R Z5402 u84 84),Z2232,Z2232⟩,⟨(R u49 Z2895 49),Z6224,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4100 u12 12) u76 76),Z7552,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1557 29),(R (R Z4976 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2383 45),Z5575,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3037,Z6528,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3341,Z6737,(R u65 Z32 65)⟩,⟨(R Z1143 u88 88),Z4364,(R Z7818 u108 108),(R Z1143 u88 88)⟩,⟨Z1847,Z5125,Z1847,Z1847⟩,⟨(R u49 Z2588 49),(R Z5831 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3684,Z6930,(R u8 Z261 8)⟩,⟨Z1345,(R Z4628 u103 103),Z1345,Z1345⟩,⟨(R u102 Z2068 102),(R Z5323 u84 84),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u102 Z2777 102),Z6080,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R Z533 u12 12),Z3876,Z7204,(R Z533 u12 12)⟩,⟨(R u29 Z1471 29),(R (R Z4924 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2256,(R Z5435 u103 103),Z2256,Z2256⟩,⟨Z2968,Z6284,Z2968,Z2968⟩⟩,⟨⟨Z926,(R (R Z4118 u12 12) u76 76),(R (R Z7622 u64 64) u128 128),Z926⟩,⟨(R u93 Z1595 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2435,(R Z5627 u103 103),Z2435,Z2435⟩,⟨Z3056,Z6564,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,Z6810,(R u65 Z65 65)⟩,⟨Z1194,Z4423,(R (R Z7852 u64 64) u128 128),Z1194⟩,⟨(R u45 Z1885 45),(R Z5193 u84 84),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2642,Z5856,Z2642,Z2642⟩⟩,⟨⟨(R Z347 u72 72),Z3735,(R (R Z7008 u64 64) u128 128),(R Z347 u72 72)⟩,⟨Z1370,Z4663,Z1370,Z1370⟩,⟨Z2150,(R Z5350 u84 84),Z2150,Z2150⟩,⟨Z2817,Z6130,Z2817,Z2817⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4055 u12 12) u76 76),(R Z7346 u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),(R (R (R Z4941 u12 12) u76 76) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),(R Z5485 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2989,(R (R Z6400 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z980,Z4196,Z7710,Z980⟩,⟨Z1727,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1727,Z1727⟩,⟨(R u49 Z2499 49),Z5668,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z6600 u64 64) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3531,Z6842,(R u1 Z102 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4491,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u102 Z1969 102),Z5232,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2668,Z5976,Z2668,Z2668⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3773,Z7082,(R (R u8 Z375 8) u16 16)⟩,⟨Z1402,Z4707,Z1402,Z1402⟩,⟨(R Z2186 u108 108),(R Z5372 u84 84),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u24 Z2847 24),Z6170,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4076 u12 12) u76 76),(R (R Z7397 u64 64) u128 128),(R Z747 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z4959 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2332 45),Z5537,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3016,Z6440,Z3016,Z3016⟩⟩,⟨⟨Z998,Z4251,(R (R Z7747 u64 64) u128 128),Z998⟩,⟨Z1788,(R (R Z5037 u12 12) u76 76),Z1788,Z1788⟩,⟨(R u113 Z2519 113),(R Z5725 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3181 u64 64),(R (R (R Z6649 u64 64) u108 108) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,(R (R Z6710 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1095,Z4326,(R Z7797 u108 108),Z1095⟩,⟨Z1827,Z5068,Z1827,Z1827⟩,⟨(R u113 Z2555 113),Z5770,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3633,(R (R Z6882 u64 64) u128 128),(R (R Z191 u76 76) u84 84)⟩,⟨Z1323,Z4563,Z1323,Z1323⟩,⟨Z2030,Z5302,Z2030,Z2030⟩,⟨Z2762,(R (R Z6028 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z504,Z3854,(R Z7145 u108 108),Z504⟩,⟨(R Z1437 u12 12),(R (R Z4911 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R Z2238 u108 108),(R Z5409 u84 84),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2933 113),Z6242,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4104 u12 12) u76 76),(R (R Z7565 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),(R (R Z4980 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2393 45),Z5587,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3043,Z6536,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3357,(R (R Z6747 u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R Z1147 u88 88),Z4370,(R Z7830 u108 108),(R Z1147 u88 88)⟩,⟨Z1854,Z5143,Z1854,Z1854⟩,⟨(R u113 Z2602 113),(R Z5835 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z290,Z3708,Z6965,Z290⟩,⟨Z1349,(R Z4640 u103 103),Z1349,Z1349⟩,⟨Z2083,(R Z5328 u84 84),Z2083,Z2083⟩,⟨Z2782,Z6088,Z2782,Z2782⟩⟩,⟨⟨Z550,Z3880,(R (R Z7247 u64 64) u128 128),Z550⟩,⟨(R u29 Z1475 29),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2265 u12 12),Z5453,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2973,Z6350,Z2973,Z2973⟩⟩,⟨⟨(R Z931 u84 84),Z4136,Z7689,(R Z931 u84 84)⟩,⟨(R u80 Z1638 80),(R (R Z4999 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5635,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3066,(R Z6574 u108 108),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,(R (R Z6817 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R Z1198 u88 88),Z4442,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u102 Z1953 102),(R (R Z5200 u84 84) u103 103),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2647,Z5867,Z2647,Z2647⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3741,(R Z7017 u108 108),(R (R Z351 u72 72) u103 103)⟩,⟨Z1382,Z4671,Z1382,Z1382⟩,⟨Z2157,(R Z5358 u84 84),Z2157,Z2157⟩,⟨Z2828,Z6140,Z2828,Z2828⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4060 u12 12) u76 76) u84 84),Z7362,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),(R (R (R Z4946 u12 12) u76 76) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),Z5495,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2993,Z6412,Z2993,Z2993⟩⟩,⟨⟨(R Z984 u84 84),Z4211,(R Z7716 u108 108),(R Z984 u84 84)⟩,⟨Z1736,(R (R Z5017 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u113 Z2507 113),(R Z5683 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6608,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R Z6849 u108 108),(R u65 Z116 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z4513,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u102 Z1973 102),Z5255,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2677 u84 84),Z5990,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3795,Z7101,(R u65 Z440 65)⟩,⟨Z1408,Z4715,Z1408,Z1408⟩,⟨Z2197,(R Z5378 u84 84),Z2197,Z2197⟩,⟨(R u24 Z2859 24),Z6184,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4080 u12 12) u76 76),Z7496,(R u80 Z756 80)⟩,⟨(R u93 Z1529 93),(R (R Z4963 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2339 45),(R Z5543 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3021,Z6494,Z3021,Z3021⟩⟩,⟨⟨(R u24 Z1002 24),(R Z4260 u84 84),Z7754,(R u24 Z1002 24)⟩,⟨Z1801,(R (R Z5041 u12 12) u76 76),Z1801,Z1801⟩,⟨(R u49 Z2523 49),Z5734,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3206 u128 128),Z6656,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3324,Z6718,(R u65 Z24 65)⟩,⟨Z1114,(R Z4340 u103 103),(R (R (R Z7802 u64 64) u108 108) u128 128),Z1114⟩,⟨Z1831,(R (R Z5080 u84 84) u103 103),Z1831,Z1831⟩,⟨Z2574,Z5777,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z221 65),Z3641,Z6892,(R u65 Z221 65)⟩,⟨Z1330,Z4583,Z1330,Z1330⟩,⟨(R u8 Z2039 8),(R Z5314 u84 84),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2769,Z6046,Z2769,Z2769⟩⟩,⟨⟨(R Z508 u76 76),Z3860,(R Z7155 u108 108),(R Z508 u76 76)⟩,⟨Z1446,(R (R Z4916 u12 12) u76 76),Z1446,Z1446⟩,⟨Z2243,(R Z5414 u84 84),Z2243,Z2243⟩,⟨Z2946,Z6256,Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4108 u12 12) u76 76),(R (R Z7596 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2397 45),Z5601,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3047,(R Z6544 u108 108),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3424,Z6774,(R u1 Z41 1)⟩,⟨(R u24 Z1155 24),(R Z4392 u103 103),(R (R Z7836 u64 64) u128 128),(R u24 Z1155 24)⟩,⟨Z1863,(R Z5170 u103 103),Z1863,Z1863⟩,⟨(R u113 Z2612 113),Z5842,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3718,Z6990,(R Z294 u72 72)⟩,⟨Z1355,(R Z4647 u103 103),Z1355,Z1355⟩,⟨(R u109 Z2115 109),(R Z5335 u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2796,(R (R Z6100 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨Z556,Z3884,Z7278,Z556⟩,⟨(R u93 Z1484 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),Z5459,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2979,Z6366,Z2979,Z2979⟩⟩,⟨⟨Z936,Z4176,(R Z7698 u108 108),Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2476 80),Z5645,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3074 u64 64),Z6582,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3493,(R Z6832 u108 108),Z88⟩,⟨(R u24 Z1203 24),Z4452,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u102 Z1960 102),Z5211,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2652,Z5956,Z2652,Z2652⟩⟩,⟨⟨(R u8 Z357 8),Z3760,(R (R Z7036 u64 64) u128 128),(R u8 Z357 8)⟩,⟨Z1388,Z4682,Z1388,Z1388⟩,⟨Z2170,(R Z5362 u84 84),Z2170,Z2170⟩,⟨(R Z2837 u103 103),Z6148,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4066 u12 12) u76 76),(R (R Z7376 u64 64) u128 128),(R Z694 u16 16)⟩,⟨Z1500,(R (R (R Z4950 u12 12) u76 76) u84 84),Z1500,Z1500⟩,⟨(R u109 Z2322 109),Z5506,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2997,Z6420,Z2997,Z2997⟩⟩,⟨⟨(R u24 Z990 24),(R Z4224 u103 103),Z7730,(R u24 Z990 24)⟩,⟨(R u102 Z1751 102),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2511 113),Z5701,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6626 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3585,Z6857,(R u65 Z126 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4527,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1978,Z5273,Z1978,Z1978⟩,⟨(R u49 Z2682 49),Z5998,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3813,Z7120,(R u65 Z452 65)⟩,⟨Z1412,Z4724,Z1412,Z1412⟩,⟨Z2209,(R (R Z5392 u84 84) u103 103),Z2209,Z2209⟩,⟨Z2878,Z6196,Z2878,Z2878⟩⟩,⟨⟨Z776,(R (R (R Z4089 u12 12) u76 76) u103 103),Z7516,Z776⟩,⟨(R u93 Z1533 93),(R (R Z4967 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2359 109),(R Z5560 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3028,Z6502,Z3028,Z3028⟩⟩,⟨⟨(R u24 Z1006 24),(R Z4276 u84 84),(R Z7769 u108 108),(R u24 Z1006 24)⟩,⟨(R Z1814 u103 103),(R (R Z5045 u12 12) u76 76),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2527 49),Z5742,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3211,(R (R Z6670 u64 64) u128 128),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3333,Z6725,(R u65 Z28 65)⟩,⟨Z1138,Z4347,(R (R Z7811 u64 64) u128 128),Z1138⟩,⟨Z1835,(R Z5085 u84 84),Z1835,Z1835⟩,⟨(R u49 Z2578 49),(R Z5822 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z244,Z3649,Z6906,Z244⟩,⟨Z1341,(R Z4623 u103 103),Z1341,Z1341⟩,⟨(R u8 Z2049 8),(R (R Z5319 u84 84) u103 103),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2773,Z6064,Z2773,Z2773⟩⟩,⟨⟨Z525,Z3868,(R (R Z7162 u64 64) u128 128),Z525⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z4920 u12 12) u76 76),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2248,(R Z5423 u103 103),Z2248,Z2248⟩,⟨Z2959,Z6270,Z2959,Z2959⟩⟩,⟨⟨Z894,(R (R Z4112 u12 12) u76 76),(R Z7612 u108 108),Z894⟩,⟨(R u93 Z1591 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2412 109),Z5610,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3051,Z6552,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,Z6800,(R u1 Z45 1)⟩,⟨Z1186,Z4406,(R (R Z7845 u64 64) u128 128),Z1186⟩,⟨(R Z1868 u108 108),Z5184,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2616 113),Z5849,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3725,Z6995,(R u8 Z310 8)⟩,⟨Z1359,Z4658,Z1359,Z1359⟩,⟨(R u109 Z2128 109),(R Z5339 u84 84),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2805,Z6114,Z2805,Z2805⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4050 u12 12) u76 76),(R (R Z7319 u64 64) u128 128),(R Z561 u76 76)⟩,⟨(R u93 Z1488 93),(R (R (R Z4937 u12 12) u76 76) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2302 45),Z5472,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2985,Z6382,Z2985,Z2985⟩⟩,⟨⟨Z959,Z4188,(R Z7705 u108 108),Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5008 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2493 49),Z5658,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3080,Z6592,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,(R (R Z6838 u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R Z4483 u103 103),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u102 Z1965 102),(R Z5227 u103 103),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2660,Z5964,Z2660,Z2660⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3764,Z7060,(R u24 (R u8 Z365 8) 24)⟩,⟨Z1394,Z4688,Z1394,Z1394⟩,⟨Z2182,(R Z5368 u84 84),Z2182,Z2182⟩,⟨Z2841,Z6160,Z2841,Z2841⟩⟩,⟨⟨Z722,(R (R Z4071 u12 12) u76 76),(R (R Z7387 u64 64) u128 128),Z722⟩,⟨(R u29 Z1505 29),(R (R Z4954 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),Z5531,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3006,Z6430,Z3006,Z3006⟩⟩,⟨⟨(R u24 Z994 24),Z4240,(R Z7734 u108 108),(R u24 Z994 24)⟩,⟨Z1765,(R (R (R Z5033 u12 12) u76 76) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z5713,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6636 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,(R Z6864 u108 108),(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),Z4539,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1990,(R Z5287 u103 103),Z1990,Z1990⟩,⟨(R u113 Z2720 113),Z6006,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z476,Z3820,Z7126,Z476⟩,⟨Z1417,Z4732,Z1417,Z1417⟩,⟨Z2215,(R Z5397 u84 84),Z2215,Z2215⟩,⟨(R (R Z2890 u88 88) u128 128),Z6210,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4095 u12 12) u76 76),(R (R Z7545 u64 64) u128 128),(R u80 Z819 80)⟩,⟨Z1553,(R (R Z4972 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z5565 u103 103),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3032,Z6510,Z3032,Z3032⟩⟩,⟨⟨Z1042,(R Z4300 u84 84),(R Z7776 u108 108),Z1042⟩,⟨Z1819,(R (R Z5049 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u49 Z2531 49),Z5750,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3235 u64 64),(R (R Z6686 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3260 u128 128),(R (R Z6700 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u93 Z1082 93),Z4314,(R (R Z7793 u64 64) u128 128),(R u93 Z1082 93)⟩,⟨Z1824,(R (R Z5054 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u113 Z2552 113),(R Z5766 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3619,Z6875,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1307,Z4552,Z1307,Z1307⟩,⟨Z2001,Z5299,Z2001,Z2001⟩,⟨Z2745,Z6022,Z2745,Z2745⟩⟩,⟨⟨Z495,Z3843,Z7139,Z495⟩,⟨Z1426,(R (R Z4908 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2235,(R Z5404 u84 84),Z2235,Z2235⟩,⟨(R u113 Z2921 113),Z6228,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4101 u12 12) u76 76),(R (R Z7556 u64 64) u128 128),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1564 29),(R (R Z4977 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2384 45),Z5581,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3038,(R (R Z6530 u64 64) u128 128),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3351,Z6740,(R u65 Z34 65)⟩,⟨(R Z1144 u88 88),Z4366,(R (R (R Z7822 u64 64) u108 108) u128 128),(R Z1144 u88 88)⟩,⟨Z1848,(R Z5130 u103 103),Z1848,Z1848⟩,⟨(R u49 Z2589 49),(R Z5832 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z281,Z3689,(R (R Z6931 u64 64) u128 128),Z281⟩,⟨Z1346,(R Z4635 u103 103),Z1346,Z1346⟩,⟨(R u102 Z2070 102),(R Z5324 u84 84),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2778,Z6082,Z2778,Z2778⟩⟩,⟨⟨(R Z534 u12 12),Z3877,Z7216,(R Z534 u12 12)⟩,⟨(R u29 Z1472 29),(R (R Z4925 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2259,Z5436,Z2259,Z2259⟩,⟨Z2969,Z6288,Z2969,Z2969⟩⟩,⟨⟨Z927,(R (R Z4119 u12 12) u76 76),(R (R Z7626 u64 64) u128 128),Z927⟩,⟨Z1604,(R (R Z4996 u12 12) u76 76),Z1604,Z1604⟩,⟨(R Z2456 u64 64),(R Z5628 u103 103),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3060,(R (R Z6566 u64 64) u128 128),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,(R Z6811 u108 108),(R u65 Z66 65)⟩,⟨(R Z1195 u88 88),Z4427,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z5194 u84 84),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2644,Z5858,Z2644,Z2644⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3737,(R Z7009 u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨Z1376,Z4664,Z1376,Z1376⟩,⟨Z2151,(R Z5353 u84 84),Z2151,Z2151⟩,⟨Z2818,Z6134,Z2818,Z2818⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4056 u12 12) u76 76),Z7351,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),(R (R (R Z4942 u12 12) u76 76) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),(R Z5486 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2990,Z6406,Z2990,Z2990⟩⟩,⟨⟨Z981,Z4199,(R (R Z7711 u64 64) u128 128),Z981⟩,⟨(R Z1733 u38 38),(R (R Z5014 u12 12) u76 76),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2502 49),Z5669,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3100 u128 128),(R Z6602 u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,Z6843,(R u1 Z103 1)⟩,⟨(R u24 Z1214 24),Z4502,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u102 Z1970 102),Z5234,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2671,Z5978,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z408 1),Z3774,Z7089,(R u1 Z408 1)⟩,⟨Z1404,Z4708,Z1404,Z1404⟩,⟨Z2187,(R (R Z5374 u84 84) u103 103),Z2187,Z2187⟩,⟨Z2852,Z6172,Z2852,Z2852⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4077 u12 12) u76 76),Z7490,(R Z748 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z4960 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2333 45),Z5538,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3017,Z6442,Z3017,Z3017⟩⟩,⟨⟨Z999,(R Z4254 u84 84),(R Z7748 u108 108),Z999⟩,⟨Z1789,(R (R Z5038 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u113 Z2520 113),(R Z5728 u103 103),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3182 u64 64),(R (R (R Z6650 u64 64) u108 108) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R (R Z6712 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u24 Z1107 24),Z4328,(R Z7798 u108 108),(R u24 Z1107 24)⟩,⟨Z1828,(R Z5075 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2556 113),Z5772,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3635,(R (R Z6883 u64 64) u128 128),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1327,Z4566,Z1327,Z1327⟩,⟨Z2035,Z5309,Z2035,Z2035⟩,⟨(R u102 Z2763 102),Z6030,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z505,Z3855,(R (R Z7151 u64 64) u128 128),Z505⟩,⟨(R Z1439 u12 12),(R (R (R Z4913 u12 12) u76 76) u103 103),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R Z2239 u108 108),(R Z5411 u84 84),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u113 Z2934 113),Z6250,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4105 u12 12) u76 76),Z7580,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),(R (R Z4981 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2394 45),Z5588,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3044,Z6538,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3395,Z6759,(R u1 Z38 1)⟩,⟨Z1148,Z4378,(R (R (R Z7831 u64 64) u108 108) u128 128),Z1148⟩,⟨Z1856,Z5153,Z1856,Z1856⟩,⟨(R u113 Z2603 113),Z5839,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3710,Z6982,(R u102 Z291 102)⟩,⟨Z1350,(R Z4642 u103 103),Z1350,Z1350⟩,⟨(R u45 Z2084 45),(R Z5329 u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2787,Z6092,Z2787,Z2787⟩⟩,⟨⟨Z551,Z3881,(R Z7273 u108 108),Z551⟩,⟨(R u29 Z1476 29),(R (R Z4930 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2266 u12 12),Z5454,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2975,Z6352,Z2975,Z2975⟩⟩,⟨⟨(R Z932 u84 84),Z4152,(R Z7690 u108 108),(R Z932 u84 84)⟩,⟨(R u80 Z1644 80),(R (R Z5000 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5636,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3067,(R Z6576 u108 108),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,Z6829,(R u65 Z70 65)⟩,⟨(R Z1199 u88 88),Z4443,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u102 Z1954 102),(R Z5204 u84 84),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2649,Z5868,Z2649,Z2649⟩⟩,⟨⟨(R Z352 u103 103),Z3756,(R Z7020 u108 108),(R Z352 u103 103)⟩,⟨Z1383,Z4675,Z1383,Z1383⟩,⟨Z2158,(R Z5359 u84 84),Z2158,Z2158⟩,⟨Z2831,(R Z6142 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z671,(R (R Z4062 u12 12) u76 76),(R (R Z7369 u64 64) u128 128),Z671⟩,⟨(R u93 Z1497 93),(R (R (R Z4947 u12 12) u76 76) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),Z5496,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2994,Z6414,Z2994,Z2994⟩⟩,⟨⟨(R Z985 u84 84),Z4215,(R (R (R Z7717 u64 64) u108 108) u128 128),(R Z985 u84 84)⟩,⟨(R Z1737 u38 38),(R (R Z5018 u12 12) u76 76),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2508 113),Z5693,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6614,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,Z6850,(R u65 Z117 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z4515,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u102 Z1974 102),(R Z5260 u103 103),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R Z2678 u84 84),Z5992,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u65 Z441 65),Z3797,(R (R Z7106 u64 64) u128 128),(R u65 Z441 65)⟩,⟨Z1409,Z4716,Z1409,Z1409⟩,⟨Z2198,(R Z5379 u84 84),Z2198,Z2198⟩,⟨Z2867,Z6190,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4081 u12 12) u76 76),(R (R Z7500 u64 64) u128 128),(R u80 Z757 80)⟩,⟨(R u93 Z1530 93),(R (R Z4964 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2356 109),Z5547,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3023,Z6496,Z3023,Z3023⟩⟩,⟨⟨Z1003,(R Z4266 u84 84),(R (R Z7758 u64 64) u128 128),Z1003⟩,⟨Z1811,(R (R Z5042 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u49 Z2524 49),Z5735,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3207 u128 128),Z6660,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,Z6720,(R u65 Z25 65)⟩,⟨Z1120,Z4342,Z7803,Z1120⟩,⟨Z1832,(R Z5081 u84 84),Z1832,Z1832⟩,⟨Z2575,Z5785,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),Z3642,Z6893,(R u65 Z226 65)⟩,⟨Z1335,Z4584,Z1335,Z1335⟩,⟨(R u8 Z2040 8),(R Z5315 u84 84),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u102 Z2770 102),Z6050,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z509 u76 76),Z3861,(R Z7156 u108 108),(R Z509 u76 76)⟩,⟨Z1452,(R (R Z4917 u12 12) u76 76),Z1452,Z1452⟩,⟨Z2244,(R Z5415 u84 84),Z2244,Z2244⟩,⟨Z2952,Z6258,Z2952,Z2952⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4109 u12 12) u76 76),(R (R Z7604 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2398 45),Z5603,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3048,Z6546,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3427,(R (R Z6778 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R u24 Z1158 24),Z4396,(R (R Z7839 u64 64) u128 128),(R u24 Z1158 24)⟩,⟨(R Z1865 u108 108),Z5176,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2613 113),Z5844,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z3719,(R (R Z6991 u64 64) u128 128),Z300⟩,⟨Z1356,(R Z4648 u103 103),Z1356,Z1356⟩,⟨(R u109 Z2116 109),(R Z5336 u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2797,Z6106,Z2797,Z2797⟩⟩,⟨⟨Z557,Z3885,(R (R Z7282 u64 64) u128 128),Z557⟩,⟨(R u93 Z1485 93),(R (R Z4934 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),Z5460,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2982,Z6368,Z2982,Z2982⟩⟩,⟨⟨Z941,Z4180,Z7702,Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5005 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5646,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3075 u64 64),Z6584,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,Z6833,(R u1 Z89 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4458,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u102 Z1962 102),Z5223,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2653,Z5958,Z2653,Z2653⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3761,Z7042,(R u24 (R u8 Z359 8) 24)⟩,⟨Z1390,Z4683,Z1390,Z1390⟩,⟨Z2171,(R Z5363 u84 84),Z2171,Z2171⟩,⟨(R Z2838 u103 103),Z6150,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4067 u12 12) u76 76),(R Z7378 u108 108),(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),(R (R (R Z4951 u12 12) u76 76) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),Z5508,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2998,(R Z6422 u108 108),Z2998,Z2998⟩⟩,⟨⟨Z991,Z4227,(R (R Z7731 u64 64) u128 128),Z991⟩,⟨(R u102 Z1755 102),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2512 113),Z5702,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6628 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,Z6858,(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),Z4531,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1983,Z5275,Z1983,Z1983⟩,⟨(R u113 Z2708 113),Z6000,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,Z3814,(R Z7121 u108 108),Z455⟩,⟨Z1413,Z4726,Z1413,Z1413⟩,⟨Z2210,(R (R Z5393 u84 84) u103 103),Z2210,Z2210⟩,⟨(R Z2887 u128 128),Z6200,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 Z806 80),(R (R (R Z4091 u12 12) u76 76) u103 103),(R (R Z7521 u64 64) u128 128),(R u80 Z806 80)⟩,⟨(R u93 Z1534 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z5561 u103 103),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3029,Z6504,Z3029,Z3029⟩⟩,⟨⟨(R u24 Z1007 24),(R Z4288 u84 84),Z7770,(R u24 Z1007 24)⟩,⟨Z1815,(R (R Z5046 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u49 Z2528 49),Z5744,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3232 u64 64),(R (R Z6672 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3335,(R (R Z6730 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1139,Z4354,(R (R Z7814 u64 64) u128 128),Z1139⟩,⟨Z1836,Z5110,Z1836,Z1836⟩,⟨(R u49 Z2579 49),(R Z5823 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,Z3651,Z6923,Z247⟩,⟨Z1342,(R Z4624 u103 103),Z1342,Z1342⟩,⟨(R u8 Z2050 8),(R Z5320 u84 84),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u102 Z2774 102),Z6066,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z530,Z3873,(R (R Z7169 u64 64) u128 128),Z530⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R (R Z4921 u12 12) u76 76) u84 84),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2250,Z5427,Z2250,Z2250⟩,⟨Z2962,Z6272,Z2962,Z2962⟩⟩,⟨⟨Z906,(R (R Z4114 u12 12) u76 76),(R Z7613 u108 108),Z906⟩,⟨(R u93 Z1592 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2420 109),Z5614,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3052,Z6554,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3454,Z6801,(R u65 Z62 65)⟩,⟨Z1187,Z4408,(R (R Z7847 u64 64) u128 128),Z1187⟩,⟨(R Z1869 u108 108),Z5186,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2617 113),Z5852,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z320,Z3726,Z7001,Z320⟩,⟨Z1360,Z4659,Z1360,Z1360⟩,⟨Z2133,(R Z5342 u84 84),Z2133,Z2133⟩,⟨Z2807,Z6118,Z2807,Z2807⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4051 u12 12) u76 76),Z7321,(R Z562 u76 76)⟩,⟨(R u93 Z1489 93),(R (R (R Z4938 u12 12) u76 76) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2306 45),(R Z5481 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2986,Z6386,Z2986,Z2986⟩⟩,⟨⟨Z960,(R Z4192 u84 84),Z7706,Z960⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5009 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2495 49),Z5660,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3082,Z6596,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3503,Z6839,(R u1 Z99 1)⟩,⟨(R u24 Z1210 24),(R Z4484 u103 103),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u102 Z1966 102),Z5229,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2662,Z5966,Z2662,Z2662⟩⟩,⟨⟨(R u8 Z366 8),Z3765,(R Z7061 u108 108),(R u8 Z366 8)⟩,⟨Z1395,Z4691,Z1395,Z1395⟩,⟨(R Z2183 u108 108),(R Z5369 u84 84),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2843,Z6164,Z2843,Z2843⟩⟩,⟨⟨Z724,(R (R Z4072 u12 12) u76 76),(R (R Z7391 u64 64) u128 128),Z724⟩,⟨(R u29 Z1506 29),(R (R Z4955 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2328 109),Z5532,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3009,Z6432,Z3009,Z3009⟩⟩,⟨⟨(R u24 Z995 24),Z4243,Z7735,(R u24 Z995 24)⟩,⟨Z1770,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1770,Z1770⟩,⟨(R u113 Z2516 113),Z5714,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3158,(R Z6640 u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z139,Z3613,(R (R (R Z6868 u64 64) u108 108) u128 128),Z139⟩,⟨(R u93 Z1292 93),Z4543,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1993,(R Z5288 u103 103),Z1993,Z1993⟩,⟨Z2731,Z6008,Z2731,Z2731⟩⟩,⟨⟨Z478,Z3821,(R (R Z7127 u64 64) u128 128),Z478⟩,⟨Z1418,(R (R Z4904 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2229,(R Z5399 u84 84),Z2229,Z2229⟩,⟨(R (R Z2891 u88 88) u128 128),Z6212,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4096 u12 12) u76 76),(R Z7546 u108 108),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1554 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z5568,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3033,Z6516,Z3033,Z3033⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4304 u84 84),(R Z7780 u108 108),(R u29 Z1044 29)⟩,⟨Z1820,(R (R Z5050 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u49 Z2532 49),Z5751,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3237,(R (R Z6688 u64 64) u128 128),Z3237,Z3237⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37366 ok37366)
