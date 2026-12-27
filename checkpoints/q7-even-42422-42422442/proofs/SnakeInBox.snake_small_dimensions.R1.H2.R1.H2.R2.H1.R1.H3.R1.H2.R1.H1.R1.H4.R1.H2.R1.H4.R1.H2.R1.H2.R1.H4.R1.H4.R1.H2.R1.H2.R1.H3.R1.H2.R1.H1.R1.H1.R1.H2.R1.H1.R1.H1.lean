import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s14638 : Store4 := (node (node (node (node (node (lf 1106053) (lf 9076653869361651826838) (lf 16443580645) (lf 100065222246416)) (node (lf 3154370575) (lf 12819292335) (lf 131407344877742) (lf 105563719991326)) (node (lf 101165137297544) (lf 15772262603) (lf 2039929) (lf 1130538757541249062)) (node (lf 8707709976289488437388) (lf 1108007568553951382) (lf 3375425) (lf 828759099465728036))) (node (node (lf 11074183301) (lf 12953526453) (lf 15638257863) (lf 98967589650476)) (node (lf 1225023080250851336) (lf 1613893) (lf 68727597867061) (lf 138000521560072)) (node (lf 1843393) (lf 8707800064226900869260) (lf 1040507) (lf 16845832248)) (node (lf 864788446912544912) (lf 1826971) (lf 3457359) (lf 1044949474571255888))) (node (node (lf 1122313) (lf 1466539) (lf 1117020816129425608) (lf 138550545711156)) (node (lf 12147925139) (lf 12027736550504451858438) (lf 139104664461493) (lf 1130538755796418572)) (node (lf 126456052433063) (lf 53331750395921) (lf 17114718431) (lf 13959913552)) (node (lf 64324987297813) (lf 1826911) (lf 3244397) (lf 64324987297813))) (node (node (lf 81000834017446539126980612) (lf 16980091061) (lf 130307900154029) (lf 1638472)) (node (lf 14429642887) (lf 114912455614661) (lf 140204444672215) (lf 891802896575283236)) (node (lf 11611234443) (lf 134704470319301) (lf 3482023) (lf 792724803009429512)) (node (lf 9002839869819446395028) (lf 193520556818512) (lf 3359103) (lf 9002839869819446395028)))) (node (node (node (lf 1204359) (lf 4362543159) (lf 15906676933) (lf 117657408552976)) (node (lf 96217938911367) (lf 17114325167) (lf 7986913395) (lf 112161863598126)) (node (lf 1269899) (lf 59928820162629) (lf 1693419988130267192) (lf 108863463579718)) (node (lf 131403519221903) (lf 778333) (lf 3506497) (lf 828759099599945766))) (node (node (lf 4764917767) (lf 1116998273120780468) (lf 16040911015) (lf 117659287601196)) (node (lf 97316511015049) (lf 11953940565910847266820) (lf 136905641320661) (lf 16845438984)) (node (lf 99517413499013) (lf 7449747527) (lf 2056427) (lf 16845930564)) (node (lf 3691421747) (lf 2056395) (lf 3375457) (lf 114361557975096))) (node (node (lf 13490004101) (lf 2056363) (lf 16040960235) (lf 116560447045686)) (node (lf 14295408773) (lf 126457260597382) (lf 9298276040563618513076) (lf 16845488142)) (node (lf 3825524773) (lf 123159329734800) (lf 17114800353) (lf 16846225512)) (node (lf 101716973740197) (lf 6510338079) (lf 3482023) (lf 101716973740197))) (node (node (lf 95117487743109) (lf 4362592303) (lf 139104127393965) (lf 1736788)) (node (lf 118209782210711) (lf 114912455614601) (lf 136905775308983) (lf 1130534359360454692)) (node (lf 1053937981860438154) (lf 1098999269653364884) (lf 3457297) (lf 11812274184)) (node (lf 31339772698647) (lf 1892581) (lf 3539327) (lf 31339772698647)))) (node (node (node (lf 4630618117) (lf 66524816023605) (lf 15369543845) (lf 100066161770526)) (node (lf 783713206245908614) (lf 1441187619047702584) (lf 16577880275) (lf 116561923440716)) (node (lf 86441664369572064459407374) (lf 100344237589254090412032012) (lf 16712130793) (lf 2056368)) (node (lf 7010555477762724118670) (lf 1827037) (lf 3195205) (lf 7674674288259443916838))) (node (node (lf 11208302727) (lf 1564861) (lf 1908841) (lf 139649520484396)) (node (lf 114908697043081) (lf 125908377247941) (lf 134706483601589) (lf 1130537656016338952)) (node (lf 125356406571173) (lf 12322848423588385046542) (lf 16980549853) (lf 1130538759554515012)) (node (lf 12282388627) (lf 6510321749) (lf 3514795) (lf 12282388627))) (node (node (lf 9597722763) (lf 4362575917) (lf 16040943787) (lf 109964048269376)) (node (lf 47832447049751) (lf 57729259987013) (lf 69827109511255) (lf 1130494775867523092)) (node (lf 7046897703) (lf 16309199059) (lf 139654890193120) (lf 16846340214)) (node (lf 134702322573461) (lf 778271) (lf 3424633) (lf 134702322573461))) (node (node (lf 918813498284261508) (lf 8523341879) (lf 9298226494919463764140) (lf 138552827412566)) (node (lf 12416376981) (lf 128107132035209) (lf 140204310323383) (lf 1130511269750145062)) (node (lf 97318390243469) (lf 1761367) (lf 3440927) (lf 936845488912203788)) (node (lf 135802102669479) (lf 1990887) (lf 116557896908816) (lf 135802102669479)))) (node (node (node (lf 13221568645) (lf 12416639157) (lf 7986798663) (lf 1294366)) (node (lf 44531361898505) (lf 175926223011896) (lf 2007157) (lf 1130480481410842632)) (node (lf 1581215) (lf 130306960662733) (lf 16712114361) (lf 134152231018612)) (node (lf 8781505959783715618958) (lf 1810587) (lf 3293511) (lf 1044936280431722552))) (node (node (lf 13355835527) (lf 2056381) (lf 136904835915977) (lf 112162266251316)) (node (lf 14027202705) (lf 1026932878649892996) (lf 136905641205973) (lf 1130512367516958732)) (node (lf 100617059360903) (lf 6510223437) (lf 14093884496544902398014) (lf 1130533262130511942)) (node (lf 1482805) (lf 14832804045) (lf 3178857) (lf 1482805))) (node (node (lf 13624270987) (lf 8389107757) (lf 13429788191944845590604) (lf 1572928)) (node (lf 10671546503) (lf 57729796874309) (lf 113038991888536552793096246) (lf 1130537656821645332)) (node (lf 7046733833) (lf 16309182611) (lf 139654621561024) (lf 1130538761970434152)) (node (lf 134702322458773) (lf 17114587295) (lf 3375485) (lf 134702322458773))) (node (node (lf 1171471) (lf 12953575607) (lf 140203773485231) (lf 2080894)) (node (lf 1220745) (lf 1044949476249747592) (lf 9372063017957968363702) (lf 1130531060959739942)) (node (lf 8707709976289488486564) (lf 135804653068487) (lf 3457325) (lf 936845489583292438)) (node (lf 7010591510958326464662) (lf 7047258181) (lf 86871082516496) (lf 7010591510958326464662))))) (node (node (node (node (lf 1138821) (lf 1515577) (lf 15638241477) (lf 105562780467216)) (node (lf 96216999387275) (lf 12819292319) (lf 139654017663150) (lf 9150503881753393463326)) (node (lf 253979) (lf 13758980235) (lf 66528440393833) (lf 101166882185272)) (node (lf 97318524510375) (lf 1108003719927611542) (lf 3408193) (lf 11812503588))) (node (node (lf 13221666949) (lf 136902151184565) (lf 15638257831) (lf 100067101294636)) (node (lf 1225023080250834952) (lf 46734412161093) (lf 66528305913909) (lf 1130511267736879112)) (node (lf 123158188507280) (lf 8707854109071898132620) (lf 2072827) (lf 1130531062167699512)) (node (lf 105564995960976) (lf 1728715) (lf 3539279) (lf 1107999869354557520))) (node (node (lf 9731907719) (lf 1466523) (lf 136355080093896) (lf 139650057355316)) (node (lf 14295408787) (lf 127008023060679) (lf 139104664330421) (lf 138000521609230)) (node (lf 126455515504774) (lf 53331750363153) (lf 9408965512754617893054) (lf 16846028880)) (node (lf 93089501971846011145191444) (lf 6510338135) (lf 3260781) (lf 93089501971846011145191444))) (node (node (lf 95117487743115) (lf 16980091053) (lf 139104127590605) (lf 116561923440716)) (node (lf 14429905047) (lf 128106595147973) (lf 140204444672183) (lf 1130512369127571492)) (node (lf 15772000427) (lf 134705007206597) (lf 3547567) (lf 7674593206973476683784)) (node (lf 9002857884217955877012) (lf 193520556802128) (lf 3383707) (lf 9002857884217955877012)))) (node (node (node (lf 1204363) (lf 66524816023607) (lf 15906676901) (lf 136349106503696)) (node (lf 711647915559436422) (lf 17114325151) (lf 16577896691) (lf 112162266251316)) (node (lf 10551960965571011592206) (lf 44535388872717) (lf 16712130805) (lf 138001998282822)) (node (lf 96218744414351) (lf 761939) (lf 3522881) (lf 936845490657034278))) (node (node (lf 4765048839) (lf 516157) (lf 16577781959) (lf 1409068)) (node (lf 11879456911) (lf 117111747322053) (lf 136905641320629) (lf 1130531058946473992)) (node (lf 125906229502117) (lf 5436399631) (lf 14020088513050675216444) (lf 1130531062973005892)) (node (lf 12282405043) (lf 1663131) (lf 3408225) (lf 114362363281476))) (node (node (lf 13490069641) (lf 2056347) (lf 15906726091) (lf 1490998)) (node (lf 14295670933) (lf 126458200121478) (lf 9150688575524852891828) (lf 1130531059349127182)) (node (lf 2617548809) (lf 123159329702032) (lf 17114800321) (lf 16846258284)) (node (lf 134702591025331) (lf 8523604055) (lf 3277173) (lf 134702591025331))) (node (node (lf 112711552868493) (lf 4362592287) (lf 1135037413930598604) (lf 138552693194836)) (node (lf 7896026205551422750854) (lf 128106595147913) (lf 140204310421719) (lf 1130537657895387172)) (node (lf 1417261) (lf 1098995421161226388) (lf 3522833) (lf 1044931879700856840)) (node (lf 65424767508503) (lf 1925349) (lf 86871082516496) (lf 65424767508503)))) (node (node (node (lf 4630683653) (lf 8120639541) (lf 7449944167) (lf 105563719991326)) (node (lf 1187857) (lf 1441187619047702584) (lf 16577880243) (lf 9298113888429124780108)) (node (lf 10671546511) (lf 130305886871749) (lf 16712130745) (lf 138004279984232)) (node (lf 8781505959783715651750) (lf 1810643) (lf 3227973) (lf 114360350015526))) (node (node (lf 13355786375) (lf 1548467) (lf 7047258185) (lf 1425454)) (node (lf 11879456905) (lf 117111747289221) (lf 139104933028069) (lf 1130494775330652172)) (node (lf 125355869642884) (lf 12322920488879407054862) (lf 16980549821) (lf 1130517868967493702)) (node (lf 16308953267) (lf 6510321741) (lf 3539297) (lf 16308953267))) (node (node (lf 11476770955) (lf 8389140541) (lf 9224444023324234301610) (lf 112163071557696)) (node (lf 10671546515) (lf 40136939708425) (lf 69827109511223) (lf 1130504671472320532)) (node (lf 7046750217) (lf 14295916691) (lf 139654890193088) (lf 1130533264412213352)) (node (lf 103916265447589) (lf 8523603999) (lf 3449251) (lf 103916265447589))) (node (node (lf 7527046280383705464964) (lf 4228243487) (lf 1135037413527748780) (lf 1835104)) (node (lf 1237129) (lf 1044949476249747652) (lf 140204310192311) (lf 1130512369261789222)) (node (lf 130304007577765) (lf 65426780905495) (lf 3473695) (lf 1062946278478807052)) (node (lf 135802102669463) (lf 1990891) (lf 1179664) (lf 135802102669463)))) (node (node (node (lf 10000375941) (lf 136901614297269) (lf 6912794663) (lf 136350046027806)) (node (lf 44531361882121) (lf 1581247) (lf 68727597867123) (lf 1130484879457419272)) (node (lf 1843359) (lf 130306960629957) (lf 16712016057) (lf 135251742646390)) (node (lf 8781505959233624260750) (lf 1827027) (lf 3457353) (lf 936857585956028486))) (node (node (lf 11208417415) (lf 1564851) (lf 136904835899593) (lf 116560312827956)) (node (lf 12013723795) (lf 1026937276696404100) (lf 136905641205941) (lf 10403020812)) (node (lf 127005875364007) (lf 6510223433) (lf 14093884496544365527102) (lf 1130534361642156102)) (node (lf 31339638464533) (lf 16980353237) (lf 3211625) (lf 31339638464533))) (node (node (lf 7453250302387237781643) (lf 12953559221) (lf 13429720636300764741676) (lf 136352327729216)) (node (lf 12282224791) (lf 57729259970569) (lf 136905775538391) (lf 96767426347030)) (node (lf 7046897673) (lf 1089988771796639890) (lf 138555109933248) (lf 792710509358055432)) (node (lf 6936804533563976614036) (lf 1843297) (lf 3391869) (lf 6936804533563976614036))) (node (node (lf 25840603766799) (lf 12953575599) (lf 140203773452463) (lf 138555109113976)) (node (lf 1515669) (lf 1044949476249731208) (lf 9372063017957968232630) (lf 1130533259983028262)) (node (lf 8707655931444491223180) (lf 135804116066455) (lf 3391797) (lf 11812388886)) (node (lf 9076653869361651925158) (lf 7315693637) (lf 95667175669776) (lf 9076653869361651925158))))) (node (node (node (node (lf 1204357) (lf 35737953558581) (lf 15638241445) (lf 109960827043856)) (node (lf 96216999387271) (lf 17114325175) (lf 139654017630382) (lf 139648580960286)) (node (lf 1302683) (lf 128656552321162) (lf 66528440295481) (lf 138001058758712)) (node (lf 97318524477583) (lf 1108007568553853078) (lf 3440961) (lf 1044931881579905060))) (node (node (lf 13221798021) (lf 16711622837) (lf 16577847527) (lf 105564659515436)) (node (lf 79724190736521) (lf 11953940565911115726917) (lf 68727329169461) (lf 1130512367248523272)) (node (lf 1351717) (lf 8707854107422429315212) (lf 2089211) (lf 1130537659237564472)) (node (lf 105564995944592) (lf 2056403) (lf 3424599) (lf 15570698344))) (node (node (lf 13490004103) (lf 2056371) (lf 136355080077512) (lf 105565330604086)) (node (lf 117110136283283) (lf 118210990497927) (lf 134705544077493) (lf 1130512367651176462)) (node (lf 126456052375686) (lf 114912724066449) (lf 17114833145) (lf 1130531063778312272)) (node (lf 93091568025198314593337380) (lf 794719) (lf 3309933) (lf 93091568025198314593337380))) (node (node (lf 112709673787531) (lf 1135012671898681516) (lf 139104127590573) (lf 1671244)) (node (lf 118208171532435) (lf 110514274869385) (lf 136905775440087) (lf 16845668388)) (node (lf 11745452171) (lf 1098999269653364932) (lf 3383707) (lf 828759097586679816)) (node (lf 9002857885867424645268) (lf 1843409) (lf 3473791) (lf 9002857885867424645268)))) (node (node (node (lf 80273610948740) (lf 8120639543) (lf 16443547845) (lf 94568603549726)) (node (lf 783705509597364358) (lf 1581121) (lf 16443662547) (lf 138550545711156)) (node (lf 10551960982613777399830) (lf 59928820162573) (lf 136905775554793) (lf 114361021718608)) (node (lf 131403384971407) (lf 761931) (lf 3547567) (lf 11812519974))) (node (node (lf 9597689991) (lf 516147) (lf 16577781927) (lf 136350985551916)) (node (lf 14026940559) (lf 117111478853765) (lf 139104664576213) (lf 1130533257969762312)) (node (lf 125906229436549) (lf 7449747471) (lf 14020088513050138345532) (lf 1130533261996294212)) (node (lf 12148170899) (lf 9224371956932425629850) (lf 3473761) (lf 127557308317776))) (node (node (lf 900799099506311300) (lf 9224227824150015983770) (lf 15906726059) (lf 136351656640566)) (node (lf 954862087049461892) (lf 1646665) (lf 9298262528114529304756) (lf 1130534357884059662)) (node (lf 7046750245) (lf 1008921229187940496) (lf 16980582625) (lf 16846274670)) (node (lf 99517816152213) (lf 6376054815) (lf 3252619) (lf 99517816152213))) (node (node (lf 112711552835717) (lf 8523358271) (lf 1135037413930598572) (lf 139652204838996)) (node (lf 1237141) (lf 128107132035269) (lf 140204310421687) (lf 138000521805862)) (node (lf 11068532865973856059428) (lf 9003002017000365523092) (lf 3359007) (lf 7674674271766769500168)) (node (lf 93696104730989123407855638) (lf 1990885) (lf 98965710602256) (lf 93696104730989123407855638)))) (node (node (node (lf 9463472261) (lf 8120705081) (lf 7047274567) (lf 116558836432926)) (node (lf 9346855575561) (lf 175926223028284) (lf 16309182643) (lf 139651667968076)) (node (lf 8191210140077751713934) (lf 130306155323589) (lf 136905775456441) (lf 138004548419692)) (node (lf 8781442908838841073806) (lf 1810635) (lf 3293509) (lf 936849889374634040))) (node (node (lf 10134610055) (lf 1548459) (lf 8121032777) (lf 100067638165556)) (node (lf 14026940553) (lf 1026937276964864197) (lf 139104933028053) (lf 138000521592844)) (node (lf 125356406513796) (lf 12322920488879407022094) (lf 16980484285) (lf 16845946950)) (node (lf 16308920467) (lf 8389402717) (lf 3162467) (lf 16308920467))) (node (node (lf 13624254603) (lf 4094074925) (lf 1941613) (lf 116561118134336)) (node (lf 12282159251) (lf 57729796874311) (lf 66528440148023) (lf 1130512368053829652)) (node (lf 3825508361) (lf 16309215443) (lf 1144052860462039232) (lf 1130534363923857512)) (node (lf 101716973625493) (lf 17114587351) (lf 3187075) (lf 101716973625493))) (node (node (lf 918828891648401546) (lf 8523341871) (lf 1957999) (lf 2031736)) (node (lf 1515671) (lf 936859236700815496) (lf 135805189939383) (lf 1130517866820010022)) (node (lf 130303739076749) (lf 12618104422856248672278) (lf 3490079) (lf 936845489046421518)) (node (lf 135801968418967) (lf 133056612319460) (lf 138548129792016) (lf 135801968418967)))) (node (node (node (lf 11074117765) (lf 12953526455) (lf 16040927463) (lf 138549069316126)) (node (lf 10035389073414974177288) (lf 1581241) (lf 68727329415253) (lf 1130493675550572552)) (node (lf 1581201) (lf 8707854109071898132676) (lf 1121531563521933496) (lf 1130511270958104632)) (node (lf 106114751783085) (lf 1827019) (lf 3457357) (lf 13288996934))) (node (node (lf 13355901063) (lf 1564843) (lf 136355080093924) (lf 1474612)) (node (lf 7748434236364146507923) (lf 1026937276964839556) (lf 136905641074869) (lf 16845471756)) (node (lf 127005338427527) (lf 6510223377) (lf 17114783983) (lf 1130537660177088582)) (node (lf 64325255864357) (lf 16980353229) (lf 3228009) (lf 64325255864357))) (node (node (lf 1155085) (lf 12953559213) (lf 139104127639757) (lf 138551351017536)) (node (lf 14429708439) (lf 57729796874249) (lf 136905775538359) (lf 16845553686)) (node (lf 3154485291) (lf 1744981) (lf 3187075) (lf 792711608869699592)) (node (lf 9002857885867424759972) (lf 193520556818524) (lf 3416479) (lf 9002857885867424759972))) (node (node (lf 2080514063) (lf 12953575583) (lf 139654017663206) (lf 139654889193596)) (node (lf 12416360585) (lf 1663051) (lf 9150697582724241866934) (lf 1130534359494672422)) (node (lf 8707709976289488486540) (lf 1108007568553951430) (lf 3424567) (lf 114359276273686)) (node (lf 9076653869361651925142) (lf 7852564549) (lf 7379517363785671557136) (lf 9076653869361651925142))))) (node (node (node (node (lf 1138823) (lf 66524279136309) (lf 16443613413) (lf 112159850332176)) (node (lf 96217938911371) (lf 12819226783) (lf 1144045712696983726) (lf 98967589650476)) (node (lf 1269907) (lf 1679437) (lf 66528306077753) (lf 138001864065092)) (node (lf 131403519221927) (lf 9076798001593970114710) (lf 3473729) (lf 114360215797796))) (node (node (lf 7231862348606289805445) (lf 16711688377) (lf 16040911047) (lf 116559775957036)) (node (lf 9731956877) (lf 11953940561512800755716) (lf 112434528969722038816768052) (lf 1130517864806744072)) (node (lf 3557138469) (lf 8707854109071898083468) (lf 2056435) (lf 1130512371275055172)) (node (lf 1466419) (lf 1728667) (lf 3318163) (lf 16510222454))) (node (node (lf 9731907717) (lf 1400987) (lf 7449976939) (lf 112162400469046)) (node (lf 12147925125) (lf 127008023044231) (lf 9298276040563618513108) (lf 1130517865209397262)) (node (lf 1035927981531652230) (lf 114912656949392) (lf 17114833089) (lf 1130534362313244752)) (node (lf 93091568025198314593337364) (lf 8523620447) (lf 3285391) (lf 93091568025198314593337364))) (node (node (lf 112711552835723) (lf 4362592311) (lf 130307497500845) (lf 138552156323916)) (node (lf 118208171532423) (lf 128107132035271) (lf 136905775440055) (lf 1130531060825522212)) (node (lf 15772016811) (lf 990909030104334484) (lf 3244301) (lf 936845488643768328)) (node (lf 1499191) (lf 1594336947366314084) (lf 3506559) (lf 1499191)))) (node (node (node (lf 4630585349) (lf 4362543157) (lf 16443547813) (lf 98966650126366)) (node (lf 783713206245908618) (lf 1441187619047702584) (lf 16443662515) (lf 112163608428616)) (node (lf 10551960982613777399822) (lf 59928551661581) (lf 136905775554745) (lf 1441947)) (node (lf 131403384938639) (lf 1007709) (lf 3178821) (lf 1044931881714122790))) (node (node (lf 10134560903) (lf 94905178124558540946620442) (lf 15503777959) (lf 138550008840236)) (node (lf 97316510998665) (lf 125907571875973) (lf 139104664576181) (lf 1130534357481406472)) (node (lf 98967590576260) (lf 7449665551) (lf 16980549869) (lf 1130537660042870852)) (node (lf 16308936883) (lf 1810525) (lf 3490145) (lf 134154378182736))) (node (node (lf 1006739467) (lf 4362575925) (lf 16040943819) (lf 138550679928886)) (node (lf 1237015) (lf 44535120453701) (lf 2023543) (lf 1130493676355878932)) (node (lf 3825524745) (lf 14430150867) (lf 16980582593) (lf 16846323828)) (node (lf 134702322573477) (lf 1040479) (lf 3309943) (lf 134702322573477))) (node (node (lf 774698310208405636) (lf 4228309023) (lf 1135037413930401964) (lf 1753174)) (node (lf 10134659209) (lf 114912455598217) (lf 140204310323415) (lf 1130504672680280102)) (node (lf 95119232770189) (lf 1098999269653250196) (lf 3408159) (lf 792711609138135052)) (node (lf 101717107859607) (lf 1925351) (lf 105562780467216) (lf 101717107859607)))) (node (node (node (lf 11074084997) (lf 106115288719541) (lf 7449927719) (lf 117658348077086)) (node (lf 44531361898509) (lf 175926223028280) (lf 9224480056519836713138) (lf 139652204838996)) (node (lf 1302673) (lf 114912724033677) (lf 16712114409) (lf 138004682637422)) (node (lf 8781505959783715651726) (lf 2056413) (lf 3162439) (lf 12349472824))) (node (node (lf 11208351879) (lf 1548443) (lf 13282196222757368004680) (lf 105565196386356)) (node (lf 114910844559497) (lf 954875284611965060) (lf 139104933028021) (lf 1130511268005314572)) (node (lf 10847144912193109417990) (lf 1712209) (lf 9335178535360133824700) (lf 1130531063107223622)) (node (lf 1089971177462849682) (lf 8389369941) (lf 3195235) (lf 1089971177462849682))) (node (node (lf 11476787339) (lf 8389107765) (lf 68726792233005) (lf 117660629778496)) (node (lf 14429642899) (lf 57729259986953) (lf 69826975031351) (lf 16845537300)) (node (lf 7046897701) (lf 14430134419) (lf 139654889996480) (lf 1130537662458789992)) (node (lf 134702591025317) (lf 14967038111) (lf 3219847) (lf 134702591025317))) (node (node (lf 918828891648401540) (lf 8523341855) (lf 8523735087) (lf 2064508)) (node (lf 12416376969) (lf 1044945627757707400) (lf 9372063017957968363734) (lf 16845684774)) (node (lf 6936768500368374268044) (lf 135804116164807) (lf 3162407) (lf 11812323342)) (node (lf 135801968320663) (lf 7315726437) (lf 139647641436176) (lf 135801968320663)))) (node (node (node (lf 13221601413) (lf 16711622839) (lf 16577798375) (lf 139648580960286)) (node (lf 1225023080250851340) (lf 1581233) (lf 68727597867093) (lf 1130494775062216712)) (node (lf 1843345) (lf 8117504253868195217548) (lf 1024123) (lf 1130512370469748792)) (node (lf 97318524526737) (lf 2056415) (lf 3359055) (lf 13960085584))) (node (node (lf 13356032135) (lf 2056383) (lf 128108541542600) (lf 136351522422836)) (node (lf 1220629) (lf 1630279) (lf 139104664461525) (lf 1130533258238197772)) (node (lf 100067236438150) (lf 53331750395977) (lf 17114783967) (lf 1130538759688732742)) (node (lf 64325255864341) (lf 1135030266232471756) (lf 3195245) (lf 64325255864341))) (node (node (lf 42334217707533) (lf 12685058221) (lf 139104127639725) (lf 139650862661696)) (node (lf 12282159239) (lf 12101532530700077006856) (lf 140204444672231) (lf 1130504672546062372)) (node (lf 11745468587) (lf 64327135043605) (lf 3449251) (lf 792723703497785352)) (node (lf 9002857885867424759956) (lf 1585320401457348688) (lf 3539325) (lf 9002857885867424759956))) (node (node (lf 3154255887) (lf 17114341567) (lf 1144045712696983726) (lf 95668115193886)) (node (lf 1515657) (lf 630859) (lf 9372063017957162926262) (lf 1130537658029604902)) (node (lf 8707709974640019669132) (lf 999917328870719638) (lf 3359035) (lf 792724804888477732)) (node (lf 9076626847213796245654) (lf 15906709733) (lf 7527091316375616405520) (lf 9076626847213796245654))))))
set_option maxRecDepth 524288 in
private def p14638 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14ea44cc40b02651f5e03c87d6838b08b40e247ad82721eb2268c3cb09a1095e12b84a50a55018e03480628523083c148457d8b9207fa031c063001907b60658368822309bc1e680d109aa04440f6857d0ae1225e2148140817b0d4c05e489582961e3a268c4d10a71224e0bb8891881604d2447c34f06fd223601b800c911701ac0be488984ee14e42ba810e8b4311dc29d43338a7616841994887848205e2442c3b7093e14aa441c4570ced135e26b853891031edc2df4131881e04c243fc305075920f61b28023107921f61f9846a90f7033c26781fc90f315a42b94877880a21d600b8132907300e441c42a986be0aa22e4c0370b91173e1f885ce90e3007409942e388060b8a247c41110e10dee24781b6857b104401282bc80ab01541bd445188a205a2439c02103b22192438c025057505be0b7824c90df029c410486d83aa04d2435c0cb03bd21a6180845290cf06ac0fe4865881e04d2431c1ab050207f2430c3910701217e12f87b490bb032c3d8485b81ae02f242cc4050265215e2118405028705140a181350b0604ca42ac4110269214e20881328f9f05c4099432780661f3a190c321072a0c9a2e4c18f0b9121460d581da909f059c1fa405388a2014c0b4484d8f6e1742418c41d1061212e1fb84369093109c1654811818a02f21fec01110210aa61fe82a8903f207c3c048478062201a422c0310099210e1ec81148dc70c0c02d46e18dc21b8c1d648118616204241ec409057120ce3dc8832903f1e140a8877e900f061c2e4c429028516c6216881e8b1b00dc41e451f8a3e201a17fc33905fd043e081810e8223040c088410d82060432085c103021514e629085388943147c250452b8a3e14aa296c51f0a5914ee290853a8ad716342b545af8b6216ba2cec5c90b39166e2e4859a8ad317242b448198a4e206203bc10500ed202e1e8880a8fd7108c3f540bd820e02f224bc527092d114e2948452822b041408a45378a4614da2e6c03f0b991ece1de87b29083090411e81fa907f034c006483d8152013241dc559096a155a0c0c031030a050a0bdc17b046a0602164c2e5059120e621382c88b070a042c1483780060232419c425106520d61ea87ec8fa30bec16441f7807607dc3e848338a7a13da0a3c03b03ee051a0f7c1ef0f8920be216882e8fe7112429e847c8bc70ee41b445d7878e1fca2dfc41d087d15fe2eb85be845f178c2bf822e8b9f0fcc240436f89d207fa1b5c36b07260dba2dbc4e90705169e20f843c8b3309040c844d98b32169c26c445b888e116a171c2e3087d0f9e2eb85b707cd169e2d385ce888310841718403088120c61ff843c905f07c40a2482d88921202415c16704990e16211843c87070e0c1cd83848fa700fc3e94829869e0e02413c48b081a0fd2160c01b1039080620c8373058107fe0ff823b0401079601c82c883c3079411981e08f8b00fc3e2482581ba0f5c1c04823803a04ba239c26b0792203a237c47307d611ba2bcc5c90af12086028806e8f5f122c26447ad850207e22aac7ad0f5e141c3d444ff8a4a148c2aa44fb89f60fc427f4147885a051a3ffc27b0ffd174e046816100a205fa2bec5d30af9207e27c84f703ee0dfa0f9c1f306fd2076028807090370424038481986a2125a40bc05101151fbe3f787a4902b058400645cb80560b022e3c5c70b95204e0d5824c8fcf10a41fa472580121f9a36cc15f032106ee39281bb0db117561fa852709220eb22e8c41d0879157e2af85d08b2f17542cb43118a4e0c42408c3f905b20a9a246c48102be0932188c48d07590bfe17f83b3062101de06e83d7022901d603a800300ed203e40183dc901b0ee4155831e9017040c1398081021d1f7e13487de901312fc25683f4900f096422b852c900b0f7c401c295100316bc2d885888fff057c0ce81968ffb148c1dd84b50a6d1fee1ba85a50ae11fe600b87f7881e1fd60eb8134856f008c15b437b889e0c1201ec03d06f51fce1ef853b0fe30f8c2d4437b86f610ac16547ef8f2e14143d347ed8512150a3f5c405087d0d8e217814286c30d841b183ac8fd30f6c09147e78016022a3f2c1b304991f8e25e851c8fc306ac0fd47df84a60a522a1c5250a851f761a783ac8fb7096c09147d98822009415c45958b4e16523e7c4210591016e084805a8adb1f3c2b647d788ea065a2b2c5650ad9179621181448b4317942d047d58a4a051c214842d0a851f4e21782c88fa310b40a247cf8bc616a23e6c0c3019200323e5c3f309911f261dc83668f8f1f0c1ef45cd885e051a2b3c5cd0acd167e2f1859e8b8317342e045918bae16423e2c42f028915862b085a08acb15942d483de8f87176c2d545a58abe169232fc61f0232197a3e0c3bd06491efe12e87b48f7b0414084808a8943128412b852a8f771124236444582be064a221c44307d211123dcc3f107e611f23dbc3e907d611f23dac15f02f91ece291826308d214da2eec485052115ee2ee857a8b6b01b4094817e8b0706ac2bbc15f04be0932242c5db0b05120e2ea85768123120c1f78484811f023c00380908b170a442b1c5630b1515762ae85b507cd17962e485e48f630d3c1b445db8bba176a2f3c5810bc3178c2b645758bce16c42ba43e38bc6178214cc25f02f10a5e1e283de84570a64115829687c3040c1e4826b02190e261f1838907c1) (ReplayFast.packedGroup 6 0x210607c82fa8307060c420498b8bc20f8c43d82410fad0d8e27480e306de0d8c1c1498986961e1a25cc4b9095223723ebc2770fad234e13788d2930f034c0db4855804a21524c2c4b907e9260e0be817913030074432497f896e0ef4480497d803a006c0ed416d84a205b246ec47911b925ee214847c92030984480853692f3077c01081dc80e7001c000807287a70f4c13b810c92ef098426183bb0a6d211600a88448b0f09dc2c3497587720c941d1836c92e7259400b81da851f099c1474971880a10040f044fd88ea01e40ca43ef87e60fbc27e496f869e25b615587c888db101c236496b87aa150a4b4c197032600dc40b496782b21d924b2c1db12be04ca4b1c7b7026523be205846c905714a441547dd869e0ee415583648ee309bc1e8475b8a4e23ba228c01b003a078204dc197032210a40a2409987721f7202bc05708a102563ad809b012a02643b8496184a20a52438c95f10e2076a43dc3d304ee17841f1887a92bf076c20781de91af06ac46b490183ba102c480416982d209324aec0410141256e136829492b30f5c08a4141835605024abc3b9063925561eb80e90229253e21684f89287055c3c7489591c609323fdc3a5072e0d9a3bfc41d12850f361e687fa879f0f3c3c288950ed50f3e4a7815302b21dfa199c3cf066521e613788788b7b17042de4953805a00c40c847ad81be1eb24a8c241039e05e24a7c75f029a1d824a6c15f04be252e387824c88ff10a423f494986aa136c255890291cb145c2a8476f81e60e0a3aec1f711bd07e60d581f8805f00bc472409b8eba1dbc04d87748e0b1a84382815b0e251d6e3ae875b012e1d9a4a3c7050dda053c35049458ba210f44a1c41f0a85250608c808e86b70d6c1d6491f879a09dc1db80d1123d24fe13a84d0927b00540bb493b8e1e160a49cc423032524de0cb8191085224d60188144925b0a244964933834e078a2e6c2870aed050607481fc827f05042e6813f00760e0a0fdc1ab1192160c29381fa926313cc2a143cb899e0f2a0fdc1ab0b060a0429481fa925f12f406581e0914b097c45281da925b11ec23c88d0918700d4016810083170a0408280db118609340c5831a92570a2423d8193125310b446f489785120fd4482847b0335051e14583d9112e051c46f492782fe14bc0f045a1879e1682492c26b07a1248e3e28382924303841628382923f15d4086487b879621ec086491d87260e8c192491b81e60c6c09145df84da177a3ebc53b0fae161a273c4e7123314a40b1824c9193097c09584bb03b9177e2ec85df0b1723242c5483f81b220fa48bc12b0976078205ec0d30179245614785e70219244e139810e9223041c0d68576920b0224482490f8252031c0f0490d82522072485c4c703bd24260f089078a720daa3eac25f048207340bb4147828e1f5401b831a920b021c0064903835e125a47ec43b11f924060ee81df004204ca41ac4e1106923fe0d6800c91fb12ec28e48d18aee06bc1fa44f187720aac468836489db13c427648fb832623c40cb416986020c0c0b448f9803e0bea47bc84f049923d600e885891e714e417b48f1806e051207ac0f5063523be0d7824c91db0fb41f484fc91d722940f148e9849a058c1fa48e782c20232248c49107e92396016831a91c7015c0b443d180fa0f4408748e18392093246fc3d90516150a46ec47b07e913b627683f491b7058c43445dd84ce177246cc47910d1235e141824c91ab080c11547cf803a1f3a469c0d1079a0432468c3a30639233e065836a919b06ac06d81fc91970aac1b541fb87ea139c09d81fa914b09040bf45d7839a05fa24ec49d07cd05ee0bd817f02be068a273c4dd09ce0fd2290c5210bad226e1e288a49113104c4254853850a226a26bc3d311110f2e1e984d6876f09c41e54257876e095a171c42105c50aa600982a88403101409a40298052080229cc02510a5135e13b853887970f2c26b48c987a617841f1810d03d614e21f0c4bd06d10dd61e480d106ea0f841c5823c8d771af435d83ac8ff71fec08648c7841208aa2bec3d90516150c10f80db0afa0c6a43cc10f10f202821cdc391073607b625e81ec918b20041ef48c381b60a0c0fc488d8326065c028888c9087097c44381dc86370a2c421431386260c6c1d642c1814e0b0218ac10702120c52460c42708f922fe0538816917b11ac036846c862b007400642e185c20c543ec45c7803a22f218bc025062d129e2e384a68573108c15c48bd881605d4099489985e601322d3c5150b4d206e00b831782e62262123c01f062e206a11bc247046e04240388075003a05e245dc015009902ae055870e8feb1fd409a882f83aa0da22c3c3d3021d0d8e01f83628af315e42c341ef807e10bc0f782cb105e0e0245cc10502450ae61ff843e8033102400c82ef057122de10f80e309d207f23e5c7cb08d922d620e847c8fe710943f948b388921f9a458c12902ed0ae618a82b8915f0f2413e48ad84d60a4a455c3d709d203a41c0444f8a52113c1d640e781ca039c00648a9895e13041fa48a785f60bd421082ca914b01f419e810f114715b41c448a18712027c2b5c56b0b65227e1d1839d070109f6087823d8ada0f720ccc27d051615620cac199047a065228fc3b30f8e147a44dc4f3113505062168140913b0ed4250489b81c607f229dc27707a6)) (q (ReplayFast.packedGroup 6 0x21cc36b87fb00261334153830f0d7a0b3c43842d180861d220dcc75311de1c4a05cc419008600643a4872907f202e4205840f0e961d3c22384890a0610dc1f385ba817314a429383f4816323bc38840438086148c29289dc815b149c29188730ff6131a021c043080a14a4293843907e9010e05880ad0172010c1a340b98082110c3f5851b128d02b605680b9080a16fc16c40b1816202d405882f1037102c6058820191de1a82058c6a905e221dc05881b9868e010c38840b1849208e4058404387520e5c47785cb0649006600c81b9059a010c24782d2816f0ea41cb831f0b8e0c72021c0b7008600840658200816f010c16680b708850b3e0b88710816f00640dc80b710aa0b4a05bc397074a0f82021c043003206e44f48736808700640dc86a905ae1cd200cc1b9002e006410088550086279439b40b1816202dc0be40438372006442a80170402010c168874880872794395401983720b3400c8711059e0b743ec401983720b5400c873700861c2a00cc019037200c4379815105c10b5600c803105aa0b840a886f685c306e41668397074a2794390848f0ff220ba16ac2d50e92010e00c8043006200b41668249047e10142df819b069604840d142d5803200b416a8713083a0b6638b832f0d850b56294852707ea10143a44019802e0b3402680b5059a005c02681b907520e5c1d282cf0a7221543ec848f00d607b4191844308aa1cd43a482d500310b3e3948735059e1d0a0dcc2cd07520e5c16c81b90d5208f41708711103602dc05783230fb2279a183c135081605f2170c23d13261cac3ec8713016e0b761d48397062e22ec19141b993da0b6416682dd08661c740ad815303721f4c37841b9857e14a41d4824b073e0e5c0128539082221544ef87d9091e05ac21785d50372109c183835d05c21bbc38086fd0fee116c37f85c30912129a38ec5010e521c7428189e30e5f07d43a7471d873e0e5c29483a904961044282c5d50ea10b6e28085050a061c740fa872e85b327b416d82cd05b21aa411e8743016e1c424f6c749132710144c9449d88161c52217c5290a4e10ba22cc57f093a11624f5c5270a4a10b427b41f58a4e148c0fa473f8e7a140c39f41f583ae07d24c9c5290a4e264a398c5290752092c1cf83970e62175439346f5861e0a9a170c6f50de21bcc17086fa91df14a4291817311dd27a63a482d70d510b4e354873505a61ca24f3c72905b21d0a4f2c73505a21ca2243c5290a4a109c24349e38a0a1c824f0c4270e2d277e294852708220fd24eec3e50aa100663a580190e85143628687ae93b70754411492d8a4a24b22a1c2810a8526060eb898091eb097c2bb8919090122ee0b885388b9705c447a441b8836172a3b1c1490ec50e561d1839506c90cfe45d8605067e181a45dc34306821a3a037c06f117527661dc836493af13a43e249d58356086443549d3842a08aa4dac961136a16224dbc21112f921a622e8868932f118c25f853689a309dc26848d9849e265a422c3c307b920460578844817b030c05e45a182ce23621acc2750b4106d60da835886eb13541ba42ad855a2044006492f84b214aa489c0e30b6d241e06584bd120e0894497440d818210323c5c76702961e2a3d2c07b136d1e5e03d891280df001c000806e885f10bc1fa47698f4a1da40ad879693a3098429b49cf847608c40ee49cd878e09b4402497d87122004115490d84be05e4486817c88a3114440e495b848206ac47d40c5800a06b40628964910f01c4094888712f920461a9881091c306bc47048d7820a235a00fc06d003e0c8242dc25312b510361ab885a856f1f6415a82b7081a07824e5c401080a07724e4c2510c59198e1d983b10cc5007e012801e92a3097c4a8478d84c222a429b47838f061e340a58768938f0ef418e435b835a09140d7835a938b1e3c45649c3879215940854811835a204243ac40b10e9216e0d6885a83ef07dc0ca48e9876a0ecc33348e189622062421c25f11d119ae1da83b10cd5102620482b48f1f0944129862e847b00cc00b804c821b0f2411e810c8a8713b42a1476583a62382011c1130201007e12f801f004623aa0f1c25f025610040bc8843048203ec0f147618eca1e243c7815b0ec11d964e1876b02a21d924e1c153029e1e624e0c0ff03c126fe06e837e937b00d401b81f8937723fc12649b987e20fa4263410f87be15b408749b784e622ba13ec3c904d609f2245c1df0916242e4af890a936b16bc1c447d787c617840af819f05021f5a4c2c00900020332254c4a91309037e06f813903fd13261ab849283eb103c26440bb83ea02ea4c8c00313210f3e07f83ce9367000c000808a892312441d649b185ee0d2a05dc0bb0927124c0db49af897a21aa4d6c3d71051262e140898a91c7113447149ab84a614b22eac42b0ba9071e2b7857b038d26a6131824c933f0ee4192899f0645269e205846a934b1ecc234853d09de236c40449a380b20c12005c00b001202324d0c4e11051267e155834a930713cc4144495892a0d5c0db449784c611a44c187b2838702fc0e1435986b2125a4cec00b000a01c24cdc5e107c61f5a4ccc1b103f9265e1088292932b0c4c1b24931891613e2142c2851261264e21083f49323000404649558506255202bc18d00ad1f2e20387ca8afb138c2be498f836209324c6c01d0401) (q (ReplayFast.packedGroup 6 0x25aa16ac40b11650b461ac857510150b3e10c88628523093c14842a984da203a153c28301b608644334171876a05c2152c15f033e065a14ac2170fc107d613d819d088907ce14f829d0f0a1dac0aa879883ab207c0ea8149128507c613a847700fe0cca0f7c00f0dc90606124818083cf0cbc36341d78f161e1a0eac789029a1e620dcc26b12c10606007817882e70674058417184a6203a0b5c59d0b59054e134829482a30ce41ef4143801e050a0a7c283119904de25e88ce81e3121445640b984b606ac10b81de816f16ac2ed8256816b083c11540b3833a1efa030c0610f3902c613d86d8815f063c04640ad87aa0eb2052c07d0b0d025e1eb89be80e7005447c40618f4e0dcc3bd404f889211340cb404389862752015c50b080e14bc3d740258f42055c3ca40118856209a007c00f00221d0a007c3e5004a003c42a802b097a148c29285508057003c42a802503ae1c8424782ef05da1aa40ad8748804b0b4c0078025091e0bb43a4800f004a123c17780b4804b003c42a8239048a21aa00cc2c306f90046008871080270cac19486cc8023003c19b82dd057a215411c85230a4a0914008829f135e154a008c00f082200941cb83a50fe9003e078800f132600440208043066e0bec3e9400f802203c44c9800f03021c4a007c01301e2264c008804100860064027872b0df2003c1fd8309054e163c0a7872300561d5c052875500e6105c03040738d960cb43aa40618e560fec19b803900c21d54223855d09121d6421587d080c30624243404f802200b60a986f68027004402080f11326010c19b82fb01e2264c0088043066e02dc00981730ea6054c3e986fa802703c44c980110e261c540a9840b085e1bb2008c0130022264c38580110026264c352887702d61c9c2028043066e02dc00c81730f9e1ce435c83fb061202e42c985c10a52149c22d873b083a0fd2008c043066e004c05686a50e6e005c09b804f0d72004405988988023004c0588739002e00b400886c4809f04dc00b8043066e02dc057817100e62262008c04300261c9c184852500220ff404b804f0b26159c030832d02d6258c39d413780261c2a07ec32d0d8902c60098043066e02dc0b9870a815b02c407e80ad0e96010c19b80b70a52149c205817313c20fd2056c043066e02dc056872d02e61c1a056c413008600641fc80ad086e16ec2c883fd07520e7c1cb83a503cd02b628080ad0a520ea4125839f072e1d2c3a7840b0a06141207ec0b100860cdc05b875302e61c4a058c0b10d521d24394803301fa1c44403874c81fb1d3402183090dee05442938529084e0fd42078043066e02dc1cb83a506ca03f43a7835f0d2103f616a872081631aa439480b1081e1d241d2839706ca010c184841307ee111c19b80b70032148c3a780fd054a1a4c2c785910aba16ec24d884a81fb0c2420983f7088e00641af86d701fa1c84283888908b216ea058c749002e010c23a8337016e08fc292842f026602c40b88707088a0c2434a84770d1102c600b813302d60fdc0218013003202c439886b705b60c3444485bd08b502c600b813302d60e7c1cb85290752092c2ea841307ee010c00c830908b617142bf85950b760ff442580b10d81010e07889ed0026010c39a40f180261cd2021c0430e9a029629485251181010e3a18043014a02d6354815b0e41010e09b80a5082602d41fb8019008616ec2c88711005603c40ea86a30d6202e4154869903721a6a0eac02b0b2202d41fb801902a61bc437f80b905521acc36881b982e2276a015c5270a4600aa021c0b507ee006402184368303054c37640438a020b3c3a880430dee054c3544137814a104c05a83f700260064393870b0d4a04dc0c085910b76054c21b86f30a02010c0fa873e8303006405c86b902e22604411873d03aa0aa436a413782b61c7a052c013014a1cd2078c39f074a07ba05ac013016a1ce4477870a816b264c0dc80b511de1d2a05ac0b5093a10ba05ac6ed02a603c4052c2e9016a08f2009c1370a5214940f988b503e61ca40f883090616004c05b852503021d4c35f80a50f6e1f3a052c0a505a107c600980b7057e00640f842d18a52092411f852508fa02442148190814b172435a86ed003a004c15f81530d4200b4052889883e70ca43a641f185e61a3a0b9c5290a46102c0b9847083cf1d2c2e386ba830314a429189a6826f004c3a140b980221bd2056c40f015900ae207887303ae1fec2664013802600ac16887210ea2056c0a886a90dee1c44216884703021d3419786c88087149c292842d03e213e2015c01300860afc00c8527073e0e5c29283a50e921ca43a8841505ae0d943a7851300561b5c05c83e909ee07cc27c402b857e149c1d28525073e16c437b802b05520d7c2c784830b2e106c1b8883309f61d340f3813708ee1a5a16bc50f03e90b5607e86d68027004c169c5230a4a0a741f28556859f1404281872e80270b44009874d0a521494390815112f61bda100c5290a4a061c23f40f184021ab205cc02110d9004e16880b907d2106400c872907f2004c05884370b7616e42c8859700521b7407886d705521d3c28c81f48163140428180ad0e9d004e05882d113c61ca41fc841900321d2c22388890b72004c3a784890ab9004e00c82d113c61d2c44485bb0b221ca41fc80b907d2149c11c8523048a) (ReplayFast.packedGroup 6 0xf2a1e6c2bf070505ae0b5829683db0d3c1dc81ec8797035c00643ab827623da1cfc33d07110e5e232845f07e902a62d9824f01510dbe3dc81b686cf001c40b436585660daa039c07310390d8e4de88e686bf2154192435d879215940dd42df85420b7a1adc5270fc90d6612f81a302f9017e02f829f0ee5006e0ce801a83e30cf40f8430b861614aa111c3e3079504c61128916825f22143e180ee8037088c00d4021825e04c40104347833a088400d403d88560b2c01e803906350cce27284db07e90cbe1aa8902865b098c27781bd1152119409588ea85ff119429b411581ba00fa073c3d701ce04520b5c16b05fd050614584f302810cae291834f096a26543fe4329851601da191c3c5066107661da81d909410c7e29d832d0b0d0c663e6800d05660d9a18bc4c30f650c5621581e4861f03a427989ac861b06ac10c885286171264296845509e1041e0cf81068613094c45642b98bc20ae2178c4d504de03441e642ef87ae223a03fc07f00fa19fa019c42b00650bb64828114821701f4451810a83e309d41c681f085c30ee425a839506ca255c16ec35108ba0fd213ac275067a11dc29042db84a2273216cc289033e111216bc24f13990b560f387de85a7200414b42cd876a0a5a164c3b50f8e095a160c34f1052275c1bf40218a7200841b542bb877a14da0c8c12911fd061626e81b303f900960128786820f0a040af81910272148c131818500c6041c4c7418584c6148c140815f0e1e1f940c242b98b02216a14cc3d505310a9608285cc8533038c4c14071877601c2072c3d701c90a5613c829480870984021428f877a265a11cc4010a19060611c818084e3118446d418b8a4a062a10dc23b12b5078e1ff81e283f7086c0fd4249801e1d92123c3d50fda059c0de424587121fc4268423f84c611a4445420d8a4626a2100c289049907ce1e781d483d7087c1b140fd843e03f20edc20504a6177429540f1876a094c10880f1094107663e1884483a3161c27e853a839b0ed41ee4197840a08aa07ec0e306dd01c625a87b0807f0f544d0403189862172014c33b0c09006e387807104f624440af85770b0600c401f801b05322544095801d111a11d4496802900d61ecc07e8197034f0ed433b41978cf21484138864a81fb0cf42f94029823a057c0388583006209ec00d8299003a03f200dc27b04b6006c018817503c2057c3ad840700e204440cb8029023222fa0cbc05102ea0784203852f02be112445e88c3137504460cb88b3032103f640e8007013500fe0908672806301c42c1827b02be096c3ad885f02ee102c01880fd022200fa0abc4690aa10446094840b04f6215c0fa8449083a234207ec0fd0f8a07d201fc27b00e215dc12d815f02ee073c42f81110a3a1da40798383007d044613d87f303ea10b44ad403f84f6096c0af8177025201c42bb803111fe160c04d80831222241403c81a7007e17e4300860b0c120834088403f824219cc19e827b04b601c42c1815f0062026c0bb812900f21da402081210ce600fc48889050c3609ec12d80710b0615dc42f815f0062026c0bb812911fe1da40418121009a01640e7801b0aaa0bbc1a4836b08d20c641ad85510a7e1fba01fc3c9067a21e4325403184b6057c13d875b003600a4461815880531ffc01b81f48037057c038825b04f6006c3ea894a803701c413d891102be096c00d888d00620a6409581cd03b2093418a803f02ae16fc16685d10a02144407687030e121c6c38c86db083212240f5802882af09ec0af80310532096c03881cd049a0c5401f815700d6254c0e883e5048e26c201fc039007e06420e8c15f00620a6412d827b00e2073412683150732055c1d5831d12a604ac00d82f901960aea0abc27b02be00c414c825b00e207341268109023a221a018c0710e1e160c13d815f00620fa423382c10322051408e8006816307cc058815712cd02c63af815b0f0100c613d80710e1e15dc0e8815f04b61d6c00d8911111a1124468892d0fce109420e80b1014e2074234851d006101c6090824504b6003c0ee81db0a46149447280f90e09001e003800100e107be0d5821903bd059e0b3886883cf179c40541c1814a15b414b40a18ad602820dfc3c301dd03961ab80e5070106f627784eb07e906ee1e4879682b3057c0ac418582be0a940cf815983221ed416a8176829b0124022800c8293169c28a88ec815f00dc05740fd8892109c1fa40ef87620f72014c02906e61362019c033059100b600d886e8027004c0168721001e055c37240a98ac60814147402d8e921c4405484430a22004c28b802d03de1c840a486f6805b003c122823903ba09241d4823f072e148c2118811126a0ae421f817f03fa100c0778325005a1d2c346868708ae1a2a054c6a9002607bc0aa8720806304842a8402d801e00b436f86eb037e1b3a016c1bb037a0704369401385a602a4009802d006102a607f80310026003c054403185ae00c416b8013001e1b9c0a586f881531a740a6869e806303fc355401380260804388401385ae1f4c00987450eaa0ca439b40138e221f4c00780130f0e1ccc3a381590d4e00c40f340138e221f4c00980a9001e0ca437481590d5d02a600783a9073e0e5c1d286a502b21b82009c031002603f439d4031806216340548185106d0b5e28d8442852f0cf414b427f84fe)))) (q (q (ReplayFast.packedGroup 6 0x156c2ac8141062a13ac277839303320e5c0b1878c806700641ed840d024603741eb825f1292051c01982250aae100425b80fd03220d242728511072e0bbc03b8451034503f600c83db028e155c200833d069a03f20e5c25f0b69065e1ea845f08ca24b40de87ec82ff032c4b7407180e2155a008c3db0246065c143801902be097c06e840d07ae0bb4094801100da22e43ad817f080611a40e584ef0aad072e143807702be006412f80dd081a0f5c176812902ee06241ed88df0aad065e008819700320f6c2ac84010aad065e1ed80190022048c0a383291172050427584ef0806156c29e8271057d0506145852501ba10940a0855a828f09d4091401187b6048c06e8019081a0f5c008834f019620a41bf842b032e0a1c1768077000600040f2814d055a04041b587fb03960a92008c2d707b600441a48147086600641ed812301ba10341eb82ed018e0a1c03b825f1172057c3ad855b0ab206640248101040625f20ccc0dd062a10941c983a30a7a13bc1cb84530f19051e16b83db0032051c039c12301ba10341eb88b904be13fc2ad855903320ca4039814109d613bc1cb8991103a068c29884c1080e210c0e788a4834726444e8839306fe0b1440a83588283037412f88df08260e0c4908427105a23d40a089d080e703ec0d181e909d613bc1cb890d0482058c421832d03c601ca0f4c0dd081a237c1c18921084e20b44c888151219051e16b83db024603740088019067e1df41c485590b660c340a385630be2235415b81e905461eaa177c50b044a08ec4e783fd057a210216bc3db003204dc112812301ba10341eb819705da243c25b8556832f0f6c1a48011086603f20c8c41305ad04de1128949024622e4292854509c20ca41df88df0322237423c83cf018e245a07bc53d032d027e26283e48023027c07b83db024600641dc834f020a0f5c1fb834f0196037441287c90bc6004417740f787b603dc04f8123069e00641ed810507ae13fc2ad89770776156422f83ad13460ca207bc3db026e048a038c94912ee01c41dd8397086e139416187e306920e0c07b82f8826f027c00c8033869e032c09b822501ba2094177803302010bf60f6801884eb0ca40c8c9910016138446f80dd08720e0c4908427011a2054416805106b105060e785d2813f0f6c091809f00320f6c0a082750ab20a1c0af810504be14941948201122202240438905032201b40bf84690ab509d600c8141013e0cf4200866b052e16b42b4830e82830f1400c82750cea19a407785b30ac608ac17f8203041605043254275813e0064200866b052e16cc2b182fc813f0f6c09182750cc60a5c1ed8559003216cc2b1832b07b60cf4194808909fe0a940438191050e2444482807902be031c2ad85b30ac616b42b4825f0456027c101805d124d0cae1ed84ff0032097c11582030656235c141836312a90cae33a820b0c9509d61ed81230cc60a5c2d68569067a006413a830f850e103411280dd00ee241403c80c712ba040213ac2970b66158c187863304ea19e2187c54505fb19dc3ef863285af10dc28e41bb8c3206ec31942bf877a1e320cbc271037900662f98659067a0f6c00c8122812f2374123401980320f6c2ac82d7069e18f41e283d7020a1494194830f00f20cac1dd83ad05fa025c41282bf134a0cc42d185610ac616b40cb82970766191a195c3db0032156a17fc3db0ab10b5e31e8669076203a614b80e58b66158c05a4019867a0f6c09183d7020a039407483af07660ec400c82630cd20cac3324019875e0f5c082866b11d20d3c3ee83f707ce006425440e981ca18f41e282970b5216cc2cf8563032e0b5c32584e90506255407488ab0b6e01e444f841306aa0afc16188b705fe0cd41cb83f5048211d422942d7852e0f1422d844905ae19f2224c2970b66158c0cb85ab0bb6095c224834f1156192a22dc5a90b3e0ca403c80dd09c2237c1c18475057e0cd2072c0e50be511662f388d880e30d3c1dd8263096a01c43fe87b31079115e1da865c889f0ec432a40e587b60394091444d80da0f821f3c4e507cd111e1d189c68453017445040e587b60394114834f062a0ca42ac422987b603941148558862b03741eb8825062a0dfa114c0e5088a0ca413180dd07ae041421284eb09de13cc0f2839706fe0e4c1ab85370926132c20782010ba6261411488c2888b0f6c2ad40e5888e0cf41ed834b01ca03f60d1879e81cb03741eb810502be0a1c03b820d01ca111448984c906fd03963e980fd03ca0fc427280e5036d111e1ed84470aad112616b866c888f138419488df1072111608983828877007440e42ff84c612cc17f443989c2109221bc2630872145c1cb853687c30f84033800c88670ce430341e98f2607a43d442a38bfa0a8c2ff42018a4a057c100442f87d20fb41f581b70919043e1e4810e884b0e0c211c8df10720c6a20ec07f0ee9101e27584ef072e1e34203891888370abc0134419836e0fc40a2441792261f4c07e441584da16a42c585b288270e4c43044078482175a201c46708c20fd21f0c3e100190d7e448835e880312dc3d940a181420e221fec50b0a26077a1fdc43908760fd2176c28705d90fe61c480a38ad6028a1fbc44f04e10f9e1a784a906660f9615889d887c3205437143cf87ae021c482835710fd0b3e07182ce82d705ac34143cb81c2) (q (ReplayFast.packedGroup 6 0xb62094c129001904e60cf87b4826f0bec21082f4826b158c184410b867a042a07ec1650019006619c801881ef160c0cf870e819b059404840b3848208d40ef40b1876e1842056c1fb049624ea04ec3410a3d02561f185e107a60744067892281230a04409408f81060214006407f84a21832031c06301cd01c612c812e80db0f141d98150809f0a740274029867a00a2033c33d08650176064836480ab000c337404f853e02c2024c26b1229011604088ae803309cc00c4037918a0a4a01ac26912c100961ea828509e603f200ec70f0401000e00185f280370d2c3cf401184720bda004c0950705001e13c835a80070f6c00880070092000c0048119033a057c12e801b03ea00dc40b80b301ce055c07b827e80370f6c00880070092000c1a3819d02be02b402483db0022001c0018009031e0d1c08c827b02be09741ea853d1366024403383cb07020e9c038821d03fd00261a3819d02be02b40b987ff04f6067412e8009043a04e442981b3036211340ac4009833a09ec3ff81730852057c004840306aa026c3e280e1009d00260ce87ff02e610a400d834704f6057c12e80b302f201b403383cb01361f1409a8009009e0e9c2174003802201241a3811904f606740af800704ba0f6c3878045043a038c1ad809d003a00d41cb855109e6037c001401d808a0124008817302721ffc12e819d0e1e057c13d835b02b20874071809d000e0f6c00e847d0aa21edc22f808e803b0cf41ed8349009200443ff825d033a1c3c0af827b008a0d6c0ac821d000e00740ba88310049007619e804505320044024819d0e1e097410081b1068e057c3ff827b06b6056402e821d01c605e400e80cd020201041fc404f87aa14f41c3404580220124022834702320d9c4d98090808b012400887ff008a0674387834704f6057c003825d07b6154410687b9036e26740ac4045802201240ce870f068e04640af825d0a8e0804022803506ce1c94073887d036d0116008854711d201240ce870f04ba08041ea829d068e057c13d80710232001c1ed87ff009e0d2419e853d00aa017403f83bf1052035c076837b06d60114150855502d601f43ba409d8276027201ac19d02be097401a40fd831e07fa056c4970aa101fe29280ac8093012403f40f98586107c1c1407f80220a7c08c807f0eed028e0ad8766813b13d40ff409586aa13e2022c34f01da02ec1b5844106f900d6059843b02f1006e29384030301004e3c380130eda052c3c8401382aa1d8a003c0110a960974009815f0036067413d8045000e26cc0488969102e1edc01c8035026a0e0c3f98178812306740af825d112602ca003c27b033a006c0af854b04ba1ffc00387b90f6e04440ac817900da04d2003c1730ffe10a413d819d02be153c2a5825d009e001c3dc87b7022208dc047c179003a050a009c0130093023c022c1190021004e00980110a9e152c07e8091012a02741388119044e07ac0228049027e0f841ab840d01ae028c28b8511036a0fea051c04103aa21943ee866b067a1074174837f07220e741e0835f07be0174051409d812a03f400980110a9e152c1ed88e9067a046409b83df0b5a15a404e851105d61dba04ec34903d604fc0248227023201042a7825d03aa1c3414d80f901e6051c0a0805d00fe02720a3c2f310aa0af41cd888e8283003c16182e5028e0de428e8865081e25240a04147801e051c285837706d60efc1d6816102c6112c0be4161860a0ccc0b080e6828f003c28e8413113e219420783110283073c42140958022152c04880fd0026153c0a082710232089c0f5813f0ec2145c28883fb0fba24840da866b07c201b404a833705ce0e0c067807f138600ce019867e828300442a5854f11d20cf408c8141026f0f1c1e4861e8027105c009404d874e01c2009c0110026051c12e819d04f6013409b82270232006c0af854b0e4a05bc01b84190f7a09320b7c19d03ea22043b0404d82be254c0268017127904de20b8173044e09ec0ce801b02be152c04d80e10202261409b83a10581051e008894107b60d2c07e814703d604fc0b78511067a05ec04a81d700da019c4c684050796103421f8383058e0f820b7c33d00220a6c2a5822701fa051c0f5801304ba0244138818901f203cc012870d002e08f402683830012139426d8333080610440988321092605ba0c4c13f0ec105ee07983270705051e19f879e809f09ec0af825d0166039c027846a82830f7c2d485e1037504de13d825d0ffe05cc09b87b90f6e20ac3f3413784f6057c04d87ff00120dba07ec29f0021039e0be840b02ed000e0af808b102e000c183817680e30e9424a824c806707c4342401f893e196a00cc081021d0046008801907b6007c018855a803f004400c83db05fa01c408a87e8802300442f7801f006501ce1eb80dd05d900ce1ed85590032155c25b852300661fa41eb82871222089406e890f05d9007e00f803307b6156c00c833d0a4a0a24488825f07b6048c45c8329032e01e44828129045205ea00fc0330032252441a84e111ba007c11288fc803f006401988351292237425d812b0512057c12f83db069604dc233801f02f605e4033818901ce048a018c3bb006100ce008860307b6048c45c8019006615642ad832900e61ecc26080f7028101ce1ed803300320d2403983db0032156409183291172) (ReplayFast.packedGroup 6 0x25a013c26f01a20bc41c5810c80130cf403e810e800f0344024400187b6005c0008123005e148c3ed801301da001c14f802d00121d8422180f9087a0fb426083ff09f2104c4e840098f8a009c09e83830012253c4988391035e2402016c3db002e000401785230fb6004c07680c70cde0f6c091829f00c100061ed80170246040400b83db0fb600bc01d829f00020384003809b053e25c40c285d1005900ee13d8523035607bc0aa895f095e0a7c3b0870f075500be1ed80070aa100b613d89b3011625940998165043624e402740278f8a078c0a240018002259411d81ad0075004e0d587ad004602aa003c01707b6021404b829f002e025c01380ed018e030400383db0fb60a2405183d503be00bc3e28761088621640d1894505ce0b8c162821b11fe0ffc00980fd0a7a0164033802d08260c92017c097002e001c01380c701da0a241ed87db0146077c1ea802f03a20e0a051c66f00c301843b088590f0501863e2802f070a23b4030402f805e23cc02740278202025c00383db002e1f6c144829f004e031401d81df01c207540a289710ec100ee00080eb12ca230c01d8598804f001c04b83db002e1f6c144802701371d84027802f0f8a23ca04bc3db002e048a003c3db002e001c042c5470245001e1ed801703561eb43ed8525004602ac4af81ef0fd2001c258808b053e237414485250e1e0eac0ca400782aa0c340d587ad0a4a008c05588510a7207bc00389b905960bdc017c3db069600a40518188804f25c421e838507e206cc48540078356096c4af82810916242c3f0818307e6001c0c383a10a85008e08480cc802f045c08c8287010a005c112857d0332009c043808901560784059802310ee147426f853d126a06940c94023802e089404281190046009e0cc857d044a0a1c18d80d901da02cc0d2809a802f0214013802f01fe04641ed891b010e07a4055826102fa0984043802f050e063c4b981a511fe06cc00b84c103c101ce0d2892a804f021408c81e9036203d404281e9023206c40d28287020a021c04480ab0292037404b807300ea009c46f8425104a11ec23c818d06aa0fd4124841a804f01cc01880970112021c055818b0a4a13ac277812d004e05ac18a82b508120e4c0a8416b89de0abc0e74149810a062c08c81e90362063c0d282610a4a0a1c08283db0292237c0c68249049a06cc09f834900ce075a0a4c119010a07a40d8808902d6062c0c78149034a0f6c0e480290035072617b853903e506c60c580230636034c06c831b04c20a1c0d281bd098212bc46e81b0825b0a1c08281d3039204b447b41e982321112011c087011202ac011418b8356036c10c87ad0636008c04380aa82fb06ac0c5411181962422042c3db023202142ab4073881a01ca042c119010a039e03383db034a0d243cf40858232021425b822504c20a1c09f897f057606940d68111010e022448280ab03c2005c01140a381461e82042c11905fd007629282891222097c0cf801d04be057c0cf806b00b605cc0be80e7010a0032041c49f0c990196336891f0c91016e0b280830606019402d4085810a04420f2c67111a6193a0eac1df039e23840ea41e3885a0e0a0e7c2890a7a13ac0e741df88f613bc13f413f87d20fac09f41d591ba09fa0e8c53d0436068a0e7c84f11f5066625d84ab0a1606620dec09b01fa09044bc40fd81fa026a0ddc33d0be906d60df8668836709040d788dd032506c60fb88de8347272c4a2419991ba237a0c7c18f125223c20c2c84d0bca0652004c00906fd05ce0cf815f04be22c204fc66f0c66027c1d980190321027e0b9811d013d05fe1688678813f0644319809f02fe23a4018866282ff1e94303409f8c6605cc0c883db013e05fc0cc81ed0aa105fe0b981910c66027c0188185032d027e31983d50a8e14941ed8199069e0ee4065817f06d2027c3e4802906960c043a08360833319ac3d285f282c309cc0ba88ae813f0d3c1ea809f037a058413f419784e601120c8c1530c31062614f8794830b0ec4168866c83030944239407f84d201fc407417b876218520bcc3390cc905ce0a986330cb218640b981e70fbe19da0bac3b10cd105ce0b980810cca0ecc13e4173901602042f0827d0b020ec401a8669062e18aa0b8c26b100505be40081b882db09441d8847282d700f442488de82a7054c0b4c1190cb1058e1d4816882a7045c0a941618902109c1be41538be6054c33a833d042a25f20a9c5f30c66054c2a281f10cf1054e0a98632829f097c1128105050606ac0a788c909cd054e0a98055078609a40b8867682a717cc3c781530b1216bc166867682b70ee418c4159905a0fa43dd40d581aa2662002c21f02010006002800101d5055e0c3875c81ef148c07b4155842e06ac4e5843d070a107c14a4151898227420a5c34509e1025e0a5845d08c6025c0de84af065d052e1de89d10b420afc260847b048d051e25f83e482870a3c1de852308f211ec29e88dd10120d4440c854105760db412183128283117423184ec827f118c15f413b82ba00d42bc816c825708ec088c241035e044204ac2230129041e131815f02f21ed41448525122204ac446847b08f224b41cc878c81570304063800c80c7138c144819f02be06140fe88dd046606c403140a7833e057c1448263020e029c05587b501ce0d6c1cb88dd0276))) (q (ReplayFast.packedGroup 6 0xfbc476803b074603cc248877f05ed006e1ed801a805700c4014803d05160f6400480390636021c04487cd00b212fc25688dd02ce20243bf802b055625b417b8353029900ae01883d9001200e418d8089010e1f3402c84bf095a23740b38809000200a4015811707b60d2c02182b3120a02f412080728087111c3e44039805200c429283d9020a00241dc854501b623b41f780d901a600ec1d18491085a0d4446e8117022606940ca4029801200c408b8039066e0134014403987b6000400481170062237c337828b0a4a041401c81a10b9e014418d80430016264402b82ab1042013c11981b7051e01c403387c101f60c0c05781fe80e314bc45988cb01f607fa027c04f049a01be4ec8535123901461ed88df0b9e0a2c292810501da014402788cb0035013e299852f009d00e600480390061019e48e87c880cb0fbc249889480b30ee41b4836b06a60acc17640158772041406c80d3017600ec415824d074605943e6883f05660dac11c846d133e0c7400a89b080a7237c132828b0a4a04142ad81590b9e013c028831b001615f40db405181b6261a027c24d02c6014c4cf404d855600e4026831b1322208440683210a5e0e52026c0d901e6229a01cc8df07b200e407680c901860bb2021c42306961e6c3d183730ef100ee1dc83ad0606056a01cc47b08f2050c404823306d6206415888dc805f00bc01d834f07ae03741bf8315007202343ee830300a21f2c4cf402f869e0f5c06e837f050e01dc18a8039010e00ba01dc34f07ae03741bf8829085604142918099060220243ee89d9062a0c4c4ac8231057500d608b85f28063045c08c85f3067a19e4315865904da26d2017c7cd12d9009e000863c804b12d4025814b05560d1409b846305c1002633481190cb2054c08b8027076200bc08c832901ba17cc00480010062099401a802505a608aa01ac28b0afa20d42708057009a2092018c545067a25f4012c203004a007a004c0010c42002412883c5052e20142d982670ac618d41158203004900be0b4866f037e16cc2b180b50cde06fc2d98563004e0004310896104ce18d42be89d30c7d00b61e68322804f009c01681190ca900b6013866d022e17c4313826d12c216242d7839e804f046432c8001022e0ec408c8027049e0f1415480e90bed009e31b86210c86002416d401f840a08443264009867a17b2000c0010322009c00f8009120e19aa013c01f00120ec42a28027008605d2013c001003e027c4838064803f007c0008190803f0024013801f000218cc22b8031005d009e0008633023a09cc44d85f2803f013c016803b12ee115402184c304c2000431982730206032c04f8371071e007c013815d006a094409d8581045e049449940278c46009c316404f805a00ec02180010c6609cc04f83c307ba04342d980d10ac6013c01a8644809f00b402186228077088401684c3022100b60008153013e0f0c016803b0c2a186c30680710c3900ee016866b001100b6000809f0786054c319802d007605ec03f86128077000404f8153005a18cc30a861b037e16a41f1893f0a8e187a016c0010c6600b400483b1089e189c018c1e7006900b608e80010c6617cc03d8160801300040cb86328003013c00489070001005e33d864f004e19c2000c009005a010c0d38009005a000400b8043030200bc316862913a62004422402d800209ac00b802d12c216042f0864b11a619ba016c001002e18b43118629041600b2000c009000204740188043088900c600b8001023a007e32d8645004e195a00bc009079200c400b8677039a16cc2b189c5042a19d200bc01f000300244838000801318ac027803b0cd2005c1d886590cf2047413b80090be5005e00b803b82da19a200bc0170a8a000400fc11d0cb1005e31580170c3219ac1e483dd0b66158c00f803b0be604740dc865c807719ac00f82590be604742398658803f007c027866b0126000401d809300b1007e033804f079219ac1ee85b30ac606e42d485e101260004112801f0cde1964469827b0c9606ac43d8678803f013c0498001003e0f2433583dd0b5201862f0806080cf024c0008059802e0f6c2a5812280770704318401f89d20b3a000c001003e00ec0658977098621d44e0403b8be6013c1e4801f04c201642d485e10002148c01d80618ee2192a02cc17507b900ee0d5821900b100be1da862e803f17cc00f80cb0076000400b806104b608844b981ab009e00bc327826f113500be1e480cb04420ed41ee85ab0bb6019c017892e80cf0ed4065825b044225cc0d5824104f6188c13788af00f20a7c49b40618196010422b8613079219741ee85ab0b5a176c2cd862504b20274497852d0ca6196c24c8455119601bc3288975086a0d0c16f401f809e0f2401d80010cd60f742d485e107c6007c33d865d0442018413d806703560c3443d867c80cf0f2433583dd0b5217843b8864e80c319bc268867d0a4a0794110825b035601660098972803f013c1e4866b07ba16ac2ed803b0002007c02c866b07920f742d485e10ee1016613d822104b60f2433583dd0b56176c2d48059125e126403081ab01720774007801280c3020c32440598c4606ac43d89730c621494009401f8c4a24bc00f8654809f005c30c403b851a025a017c499121100b61e188d301a215c402485a506ea2722000c0010442) (q (ReplayFast.packedGroup 6 0x17a2000c0070002002c0af80050006002414380110c950056003800100160d1c32c40138ac6231a008c25f029e235c06d8219054e27ac0fc4009800e0014000800b068e1fa2003c63d000a003400880130012000c005819d02be09ec14681190be6001c2d4839e800f002c00383e3133600f2008c00b00120034009821d033a04642f9800b067a0e2400885a8802717cc006865904da0cf41c485b30ac60a42008c98b0c31003e004800500a9002e0a98005000e002c01985eb001718cc00581f1001b001c33c400b8bf60b442fb8007800e14941ed800b0512003c000891104be057c009800d0a4a002c0078001051224440098007000a015400a8019002216cc2b1864b118e196200ac00f0002149400582891222004c003800500aa192c00a80170023004442240158b66158c2d485e111a6231c340400d801a04141ec875b0ab608940cc890f120a0bb406c80ed0262237400a81bc8033057c12f8289020a1d6c1ec8525122211a409f85a10396041c44b815705d9005e18b81b4802b055c0cd401384be08640118013035621443d68128801f003c31e400b800a054c005400f801a003c0028015002e15f42f9864b01520b3200bc0150a8a19da00ac675000a003c2f9833d136d003e0038658801b0014005c7e9000f00140048007068e18f42a3854b0012015433b81d90ce9001e2a381190c6619dc1da8007067a0d7430c40078be6001608e8659001a045c30c800f0cee0064012824f000a18cc1da880b002a15bc33085db068a0072002c0f10cea0f24127805b002e19a400d866f000e192c271800b008e0324107802b0009005e00483b5006a129400b866f03b6198441a84e10c962484071821f00c5006608b8619001a003c33b8679003e0ed41e4824f001200641ef8179066e0ed419d802f0cc2176400ec30b04ae19a2007c1170c32003400483db04c6003c1d981750cca01ac3d984690272008441d400f8012007400780218c6609ac2a2867508b2202a00ec679003a007e0bf8632803b093c0cf815f047e199403680198b5210543eb864a801f09ac1e4824f033e057c2a280a7047e007c0bc8036801b008400786650032003c332802104d6003433b83b50792007433a833907be16cc10a8134803b00240cf800f0cca0084135800d0cee0ed431e83c9015a192c19c83df0b66082409a400f804209ac0068677076a18f4004800f05aa18ca007c06b04a6097c0cf815f003a04e438781770cf2115400789ab0122177c325400d8c7a00240138665001a006600c8632801b00240cf800d01ee19e4325891f0cde02542d4806c804f097c0358469062e04e431981750089008608b8618801b14940cf8289001a2444083808f08ca04ac4a6401b8a4a0f541a7803f01ae0384014815a802f0f1401840138432004a006c06902e500263158039002e0034013801b001200042f9863d0cea076444e866f0bb20a6403040178036003401c85f3007619e2006c00d005a012401c85f5002e11bc03a86671106017a00bc00d001200b402480390376000432080270042006c2fa82550cf6005c14c896f0fba193c05f84990085005e2fa807d04aa19ec1e4801702160e2410e889b0142033c2d5822d008204042bd81270426070a024c547001900b601c8027003619e42f98675067a091403e80a50cde135c2f084d30b52192c071802c8087081c0d481c70ee1009e00680270a9619e2013c01b0086009c01dc3b50381009e006854f0ced00863308001001218f401c83db0be60d0c01081271311002631586690012006c1e4803b004e095433b812f0ce900ee006854b0036010c1d881c10cf10026021803b0012000431e82550c320f2433a84a301de16ac2bd889b024e084c0e24043807217ca01ec65f0162185a01dc54f001900e608e800c805b09dc03e833d07a20a5c26b8573071a133c2b0802c806b02dc0df403186760b22006c00907b60034091402f8bc20f8c18f401987660062015c0cf0091003600686588053042401d401187661992006c00d0002006c00883b30c720096014817907110046008801a801b0034000801b04d600441da862b0c7a19dc0b78389066e0cec330804b0556009409b82fb0cea10c410888d90b0a157c28484990296276423182dc8053093c0b8401187920f742d98563002200aa00ac27301020cec087400d801a1962003c205000d003600a80090052003200dc0090c310056004801b002900ae135800112c21882014c1750021006e0bd83c501ca0f7200ac0090002183a008c24f08e50036000863b0c4205b4307400b843e037c14080d50019002608c811701ce04640048117006200041ed800b022a00bc194400b80160cf401a400b802a00a408b8031001200041ed8053007a156c08b81a107b60004004803100a609941458525020a138c00d80110636002c4c888210926058c12688e3133d004615580ed01e600444654015800200a4018811700120f6c015803d04ca0a2c1ec8525002a0c6c04380890f9a0164285855a80570ee41ec88df0ab612e402e802b06d60da4158835111b900ae06180ed05d900a601a833d005200240188117000200ac0d0801b055600e418d800b132220840218141123a1f040a3830109d9010e2a2828b0a4a0414032853300dd00e6155803d0a8a0ee414583d90a4a041406d80d901a6) (ReplayFast.packedGroup 2 0x18619000a002432c80010bc216044e9400580060012000c9250001001600686750c32000400580070cf2001433b400d80121962000c0010be5000e08d80028017153400140098242000a003c5490005001615c80a48003000408f8672800719cc000c015001a003c00083b70026)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14638 : (runProg 6 (evenMask 217) (s14638,get4 s14638 0) p14638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  intro h14 h24 h44 h56 h64 h76 h78 h80 h84 h103 h108 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4173 u14 14) u56 56) u78 78) u120 120)
  have u81 := (R (R (R (R Z4174 u14 14) u56 56) u78 78) u120 120)
  have u33 := (R (R (R (R Z4175 u14 14) u56 56) u78 78) u120 120)
  have u97 := (R (R (R (R Z4176 u14 14) u56 56) u78 78) u120 120)
  have u20 := (R (R (R (R (R Z5084 u14 14) u56 56) u78 78) u84 84) u120 120)
  have u39 := (R (R (R (R (R Z5168 u14 14) u56 56) u78 78) u103 103) u120 120)
  have good : Claims4 f s14638 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z1411,(R u113 Z2550 113),(R (R Z4845 u56 56) u120 120)⟩,⟨(R u39 Z320 39),(R u93 Z1590 93),(R (R Z2836 u103 103) u120 120),(R (R Z5264 u56 56) u120 120)⟩,⟨(R (R u76 Z615 76) u108 108),(R u109 Z1905 109),Z3052,Z6444⟩,⟨Z1147,(R Z2238 u108 108),Z3614,(R Z7501 u24 24)⟩⟩,⟨⟨(R u65 Z69 65),(R u76 Z1451 76),(R u113 Z2604 113),(R (R Z5089 u14 14) u78 78)⟩,⟨(R (R Z378 u16 16) u24 24),Z1712,Z2959,(R Z5984 u24 24)⟩,⟨(R u80 (R u76 Z822 76) 80),Z1973,(R u45 (R u29 Z3121 29) 45),(R (R Z6508 u44 44) u108 108)⟩,⟨(R Z1251 u120 120),(R u109 Z2321 109),Z3684,(R Z7661 u24 24)⟩⟩,⟨⟨Z141,(R u93 Z1493 93),(R Z2678 u84 84),(R (R Z5125 u14 14) u78 78)⟩,⟨(R u76 Z488 76),(R Z1789 u33 33),Z2990,Z6096⟩,⟨(R (R Z984 u81 81) u84 84),Z2045,(R u128 Z3245 128),(R (R Z6602 u44 44) u108 108)⟩,⟨Z1327,Z2382,Z3813,Z1327⟩⟩,⟨⟨Z270,(R u93 Z1533 93),Z2770,(R (R (R (R Z5153 u14 14) u56 56) u78 78) u120 120)⟩,⟨(R u76 Z547 76),Z1845,Z3031,Z6366⟩,⟨(R u93 Z1076 93),Z2170,Z3335,(R Z6806 u24 24)⟩,⟨Z1357,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3880,Z1357⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u20 Z1418 20),(R u113 Z2554 113),(R (R Z4890 u56 56) u120 120)⟩,⟨Z343,(R u93 Z1594 93),(R u49 Z2895 49),(R (R Z5555 u56 56) u120 120)⟩,⟨(R u109 (R u93 Z664 93) 109),Z1936,(R (R Z3078 u44 44) u64 64),(R Z6458 u24 24)⟩,⟨Z1184,(R u45 Z2297 45),Z3618,(R Z7567 u24 24)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1461 u84 84),(R u113 Z2614 113),(R (R Z5096 u14 14) u78 78)⟩,⟨Z385,(R Z1736 u33 33),Z2975,(R (R Z6004 u44 44) u108 108)⟩,⟨Z926,(R u39 Z1983 39),(R u109 (R u93 Z3151 93) 109),(R (R Z6544 u44 44) u108 108)⟩,⟨(R u29 Z1255 29),(R u109 Z2325 109),Z3758,(R (R Z7705 u44 44) u108 108)⟩⟩,⟨⟨(R u76 Z182 76),(R u93 Z1497 93),(R u113 Z2708 113),(R (R Z5131 u14 14) u78 78)⟩,⟨(R u76 Z500 76),(R (R Z1814 u97 97) u103 103),Z2994,(R (R Z6144 u44 44) u108 108)⟩,⟨(R u20 Z991 20),(R (R Z2080 u103 103) u120 120),(R u128 Z3296 128),(R (R Z6632 u44 44) u108 108)⟩,⟨Z1335,(R u45 Z2386 45),Z3830,Z1335⟩⟩,⟨⟨Z285,(R u29 Z1555 29),Z2780,(R (R (R (R Z5174 u14 14) u56 56) u78 78) u120 120)⟩,⟨Z557,Z1851,Z3035,Z6388⟩,⟨(R Z1091 u81 81),(R Z2185 u108 108),Z3395,(R (R (R Z6822 u24 24) u44 44) u108 108)⟩,⟨Z1368,(R u113 Z2506 113),Z3886,Z1368⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1426,(R u113 Z2558 113),(R (R Z5061 u14 14) u78 78)⟩,⟨(R Z351 u103 103),(R (R Z1628 u24 24) u64 64),(R u113 Z2933 113),(R (R Z5798 u56 56) u120 120)⟩,⟨Z750,Z1946,(R u128 Z3083 128),(R (R (R Z6468 u24 24) u44 44) u108 108)⟩,⟨Z1195,(R u109 Z2313 109),Z3633,Z7580⟩⟩,⟨⟨(R u65 Z117 65),(R u93 Z1484 93),Z2628,(R (R Z5101 u14 14) u78 78)⟩,⟨Z392,Z1755,Z2982,Z6020⟩,⟨(R (R Z931 u81 81) u84 84),(R u39 Z1999 39),(R u128 Z3196 128),Z6564⟩,⟨(R u93 Z1292 93),(R u45 Z2330 45),Z3763,(R u93 Z1292 93)⟩⟩,⟨⟨(R u65 Z221 65),(R u29 Z1502 29),(R u113 Z2720 113),(R (R Z5138 u14 14) u78 78)⟩,⟨Z531,Z1821,Z3005,Z6184⟩,⟨(R u20 Z998 20),(R u109 Z2115 109),(R u128 (R Z3311 u120 120) 128),(R (R Z6648 u44 44) u108 108)⟩,⟨Z1343,(R u45 (R u39 Z2397 39) 45),Z3860,Z1343⟩⟩,⟨⟨(R Z295 u78 78),(R u29 Z1566 29),Z2785,(R (R Z5181 u14 14) u78 78)⟩,⟨(R u76 Z594 76),Z1863,Z3043,Z6412⟩,⟨Z1133,Z2189,Z3463,(R Z6974 u24 24)⟩,⟨Z1395,(R u113 Z2512 113),(R (R Z4761 u14 14) u78 78),Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u76 Z1442 76),(R u49 Z2589 49),(R (R (R (R Z5069 u14 14) u56 56) u78 78) u120 120)⟩,⟨Z360,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2946,Z5956⟩,⟨(R u80 (R u76 Z809 76) 80),Z1964,(R u128 Z3091 128),(R Z6482 u24 24)⟩,⟨Z1199,(R u109 Z2317 109),Z3649,(R Z7637 u24 24)⟩⟩,⟨⟨(R u65 Z127 65),(R u93 Z1488 93),Z2662,(R (R Z5118 u14 14) u78 78)⟩,⟨(R u80 Z399 80),(R Z1761 u97 97),Z2986,Z6068⟩,⟨Z979,(R u39 Z2032 39),(R Z3234 u64 64),Z6584⟩,⟨Z1307,(R u109 Z2360 109),Z3793,Z1307⟩⟩,⟨⟨(R u65 Z233 65),(R u29 Z1509 29),(R Z2755 u56 56),(R (R (R (R Z5144 u14 14) u56 56) u78 78) u120 120)⟩,⟨(R u76 Z543 76),Z1830,Z3023,Z6224⟩,⟨(R u20 Z1005 20),(R u109 Z2128 109),(R u128 (R Z3315 u120 120) 128),Z6668⟩,⟨Z1353,(R u109 Z2424 109),Z3873,Z1353⟩⟩,⟨⟨Z300,(R u93 Z1580 93),Z2828,(R (R (R (R Z5189 u14 14) u56 56) u78 78) u120 120)⟩,⟨(R u80 (R u76 Z602 76) 80),(R Z1869 u108 108),Z3047,Z6428⟩,⟨Z1143,Z2232,Z3531,(R Z7335 u24 24)⟩,⟨Z1407,(R u49 Z2525 49),(R (R Z4780 u56 56) u120 120),Z1407⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1413,(R u113 Z2551 113),(R (R Z4855 u56 56) u120 120)⟩,⟨Z329,(R u93 Z1591 93),(R (R Z2837 u103 103) u120 120),Z5282⟩,⟨(R u45 (R u29 Z634 29) 45),(R u109 Z1906 109),Z3054,(R Z6450 u24 24)⟩,⟨Z1175,(R Z2239 u108 108),Z3615,(R (R (R Z7505 u24 24) u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z70 65),Z1452,(R u113 Z2605 113),(R (R Z5090 u14 14) u78 78)⟩,⟨(R (R Z379 u16 16) u24 24),Z1723,Z2962,Z5992⟩,⟨(R u80 (R Z827 u78 78) 80),Z1974,(R u109 (R u93 Z3141 93) 109),Z6512⟩,⟨(R (R Z1252 u84 84) u120 120),(R u109 Z2322 109),Z3688,(R Z7665 u24 24)⟩⟩,⟨⟨(R u76 Z172 76),(R u93 Z1494 93),(R (R Z2679 u84 84) u120 120),(R (R Z5126 u14 14) u78 78)⟩,⟨(R u76 Z489 76),Z1799,Z2991,(R Z6124 u24 24)⟩,⟨(R (R Z985 u81 81) u84 84),Z2048,Z3263,(R (R Z6604 u44 44) u108 108)⟩,⟨Z1328,(R u45 Z2383 45),Z3814,Z1328⟩⟩,⟨⟨Z276,(R u93 Z1535 93),Z2777,(R (R Z5158 u14 14) u78 78)⟩,⟨(R u76 Z548 76),Z1847,Z3032,Z6368⟩,⟨(R u93 Z1077 93),Z2179,Z3339,Z6810⟩,⟨Z1358,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3881,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1420,(R u113 Z2555 113),(R (R Z4898 u56 56) u120 120)⟩,⟨(R Z348 u103 103),(R u93 Z1595 93),(R u113 Z2921 113),(R (R Z5621 u56 56) u120 120)⟩,⟨(R Z746 u16 16),Z1937,(R u128 Z3079 128),(R Z6460 u24 24)⟩,⟨Z1186,(R u45 Z2298 45),Z3619,(R Z7570 u24 24)⟩⟩,⟨⟨(R u1 Z104 1),(R u29 Z1468 29),(R u113 Z2615 113),(R (R (R (R Z5098 u14 14) u56 56) u78 78) u120 120)⟩,⟨(R u80 Z387 80),Z1749,Z2976,Z6008⟩,⟨Z927,(R u39 Z1984 39),(R Z3181 u64 64),Z6548⟩,⟨(R u93 Z1281 93),(R u109 Z2326 109),Z3759,(R (R Z7741 u44 44) u108 108)⟩⟩,⟨⟨(R u76 Z185 76),(R u93 Z1498 93),(R u113 Z2713 113),(R (R (R (R Z5134 u14 14) u56 56) u78 78) u120 120)⟩,⟨(R u76 Z501 76),(R (R Z1817 u97 97) u103 103),Z2996,Z6148⟩,⟨(R u20 Z992 20),(R (R Z2081 u103 103) u120 120),(R u128 Z3297 128),(R (R Z6636 u44 44) u108 108)⟩,⟨Z1337,(R u45 Z2394 45),Z3847,Z1337⟩⟩,⟨⟨Z289,(R u29 Z1556 29),(R Z2781 u120 120),(R (R Z5176 u14 14) u78 78)⟩,⟨Z564,Z1854,Z3037,Z6392⟩,⟨Z1095,(R Z2186 u108 108),Z3399,(R Z6823 u24 24)⟩,⟨Z1370,(R u113 Z2507 113),(R (R Z4751 u14 14) u78 78),Z1370⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u20 Z1428 20),(R u49 Z2576 49),(R (R Z5062 u14 14) u78 78)⟩,⟨Z353,(R (R Z1629 u16 16) u64 64),(R u113 Z2934 113),Z5800⟩,⟨(R u80 Z755 80),Z1956,(R u128 Z3085 128),(R Z6472 u24 24)⟩,⟨Z1196,(R u109 Z2314 109),Z3635,(R (R Z7605 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z118 65),(R u93 Z1485 93),(R u20 Z2644 20),(R (R (R (R Z5111 u14 14) u56 56) u78 78) u120 120)⟩,⟨(R u80 Z396 80),Z1756,Z2983,Z6052⟩,⟨(R (R Z932 u81 81) u84 84),(R u39 Z2001 39),(R u128 Z3197 128),Z6572⟩,⟨(R u93 Z1293 93),(R u45 Z2331 45),Z3764,(R u93 Z1293 93)⟩⟩,⟨⟨(R u65 Z226 65),(R u29 Z1504 29),Z2731,(R (R Z5139 u14 14) u78 78)⟩,⟨(R u76 Z539 76),Z1822,Z3006,Z6192⟩,⟨(R u20 Z999 20),(R u109 Z2116 109),(R u128 (R Z3312 u120 120) 128),Z6656⟩,⟨Z1344,(R u45 Z2398 45),Z3861,Z1344⟩⟩,⟨⟨Z296,(R u29 Z1567 29),(R Z2786 u120 120),(R (R (R (R Z5183 u14 14) u56 56) u78 78) u120 120)⟩,⟨(R u80 (R u76 Z596 76) 80),(R Z1865 u108 108),Z3044,Z6416⟩,⟨Z1134,Z2209,Z3464,(R Z6977 u24 24)⟩,⟨Z1396,(R u113 Z2515 113),(R (R (R (R Z4764 u14 14) u56 56) u78 78) u120 120),Z1396⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1443,(R u49 Z2591 49),(R (R Z5070 u14 14) u78 78)⟩,⟨Z366,(R u128 (R u80 Z1642 80) 128),Z2947,Z5964⟩,⟨(R u80 (R u76 Z810 76) 80),Z1967,(R u128 Z3096 128),(R Z6486 u24 24)⟩,⟨Z1200,(R u109 Z2318 109),Z3656,(R Z7652 u24 24)⟩⟩,⟨⟨(R u65 Z128 65),(R u93 Z1489 93),Z2668,(R (R Z5120 u14 14) u78 78)⟩,⟨(R u65 Z446 65),(R Z1762 u97 97),Z2987,(R (R Z6074 u44 44) u108 108)⟩,⟨Z980,(R u39 Z2035 39),(R Z3235 u64 64),Z6588⟩,⟨Z1321,(R u109 Z2361 109),Z3794,Z1321⟩⟩,⟨⟨Z244,(R u93 Z1527 93),(R Z2757 u56 56),(R (R Z5145 u14 14) u78 78)⟩,⟨(R u76 Z544 76),Z1834,Z3028,(R Z6246 u24 24)⟩,⟨(R u20 Z1009 20),(R Z2133 u97 97),(R u128 (R Z3316 u120 120) 128),(R Z6719 u24 24)⟩,⟨Z1354,Z2435,Z3874,Z1354⟩⟩,⟨⟨Z308,(R u93 Z1581 93),Z2831,(R (R Z5190 u14 14) u78 78)⟩,⟨(R u80 (R u76 Z603 76) 80),(R Z1870 u108 108),Z3048,Z6432⟩,⟨Z1144,Z2235,Z3564,(R (R (R Z7336 u24 24) u44 44) u108 108)⟩,⟨Z1408,(R u49 Z2528 49),(R (R Z4822 u56 56) u120 120),Z1408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1414,(R u113 Z2552 113),(R (R Z4864 u56 56) u120 120)⟩,⟨Z332,(R u93 Z1592 93),(R (R Z2838 u103 103) u120 120),(R (R Z5309 u56 56) u120 120)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z1920 u97 97) u103 103),Z3061,(R Z6452 u24 24)⟩,⟨Z1180,(R Z2240 u108 108),Z3616,(R Z7506 u24 24)⟩⟩,⟨⟨(R u65 Z71 65),(R u76 Z1455 76),(R u113 Z2612 113),(R (R Z5091 u14 14) u78 78)⟩,⟨Z380,(R Z1733 u33 33),Z2965,Z5996⟩,⟨Z883,Z1975,(R u109 (R u93 Z3147 93) 109),Z6524⟩,⟨(R (R Z1253 u84 84) u120 120),(R u109 Z2323 109),Z3719,(R (R (R Z7667 u24 24) u44 44) u108 108)⟩⟩,⟨⟨(R u76 Z176 76),(R u93 Z1495 93),(R (R Z2680 u84 84) u120 120),(R (R Z5127 u14 14) u78 78)⟩,⟨Z495,Z1800,Z2992,Z6136⟩,⟨(R (R Z986 u81 81) u84 84),Z2069,(R u128 Z3291 128),Z6608⟩,⟨Z1329,(R u45 (R u39 Z2384 39) 45),Z3816,Z1329⟩⟩,⟨⟨Z277,(R Z1552 u78 78),Z2778,(R (R (R (R Z5161 u14 14) u56 56) u78 78) u120 120)⟩,⟨Z551,Z1848,Z3033,(R (R Z6376 u44 44) u108 108)⟩,⟨(R u93 Z1082 93),(R Z2183 u108 108),Z3341,(R Z6818 u24 24)⟩,⟨Z1359,(R u128 (R u80 Z2481 80) 128),Z3884,Z1359⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u20 Z1422 20),(R u113 Z2556 113),(R (R Z5058 u14 14) u78 78)⟩,⟨(R Z349 u103 103),Z1606,(R u113 Z2927 113),(R (R Z5648 u56 56) u120 120)⟩,⟨(R Z747 u16 16),Z1940,Z3080,(R Z6462 u24 24)⟩,⟨Z1190,(R u45 Z2299 45),Z3620,(R (R (R Z7571 u24 24) u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z115 65),(R u29 Z1473 29),(R u113 Z2616 113),(R (R Z5099 u14 14) u78 78)⟩,⟨(R u80 Z388 80),Z1753,Z2978,Z6012⟩,⟨Z929,(R u39 Z1987 39),(R Z3182 u64 64),Z6552⟩,⟨(R u93 Z1286 93),(R u109 Z2328 109),Z3761,(R (R Z7797 u44 44) u108 108)⟩⟩,⟨⟨(R Z190 u84 84),(R u93 Z1499 93),(R u113 Z2714 113),(R (R Z5135 u14 14) u78 78)⟩,⟨(R Z510 u78 78),Z1818,Z2997,Z6156⟩,⟨(R u20 Z993 20),(R Z2082 u120 120),(R u128 Z3302 128),(R (R Z6640 u44 44) u108 108)⟩,⟨Z1341,(R u45 Z2395 45),Z3854,Z1341⟩⟩,⟨⟨Z292,(R u29 Z1557 29),(R Z2782 u120 120),(R (R Z5177 u14 14) u78 78)⟩,⟨(R u80 (R u76 Z592 76) 80),Z1856,Z3038,(R Z6404 u24 24)⟩,⟨(R Z1117 u24 24),Z2187,Z3460,Z6831⟩,⟨Z1383,(R u113 Z2508 113),(R (R Z4755 u14 14) u78 78),Z1383⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u20 Z1431 20),(R u49 Z2578 49),(R (R Z5066 u14 14) u78 78)⟩,⟨Z354,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u113 Z2939 113),(R (R Z5813 u56 56) u120 120)⟩,⟨Z776,Z1962,Z3087,(R Z6476 u24 24)⟩,⟨Z1197,(R u109 Z2315 109),Z3639,(R Z7635 u24 24)⟩⟩,⟨⟨(R u65 Z125 65),(R u93 Z1486 93),(R u20 Z2648 20),(R (R Z5115 u14 14) u78 78)⟩,⟨(R u80 Z397 80),(R Z1759 u97 97),Z2984,(R Z6056 u24 24)⟩,⟨(R (R Z933 u81 81) u84 84),(R u39 Z2002 39),(R u128 Z3199 128),(R (R Z6576 u44 44) u108 108)⟩,⟨(R u93 Z1299 93),(R u45 Z2332 45),Z3765,(R u93 Z1299 93)⟩⟩,⟨⟨(R u65 Z227 65),(R u29 Z1505 29),Z2734,(R (R Z5141 u14 14) u78 78)⟩,⟨(R u76 Z541 76),Z1824,Z3009,Z6200⟩,⟨(R u20 Z1003 20),(R u109 Z2121 109),(R u128 Z3313 128),Z6660⟩,⟨Z1347,(R u109 Z2420 109),Z3866,Z1347⟩⟩,⟨⟨(R Z297 u78 78),(R u29 Z1568 29),Z2787,(R (R (R (R Z5187 u14 14) u56 56) u78 78) u120 120)⟩,⟨(R u80 (R u76 Z597 76) 80),(R Z1866 u108 108),Z3045,Z6420⟩,⟨Z1140,(R Z2212 u44 44),Z3465,(R Z7110 u24 24)⟩,⟨Z1402,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4766 u14 14) u78 78),Z1402⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u76 Z1445 76),(R u113 Z2602 113),(R (R Z5071 u14 14) u78 78)⟩,⟨(R Z375 u16 16),(R u128 (R u80 Z1651 80) 128),Z2952,Z5976⟩,⟨(R u80 (R u76 Z820 76) 80),Z1971,(R Z3102 u108 108),Z6496⟩,⟨Z1229,(R u109 Z2319 109),Z3675,(R (R (R Z7653 u24 24) u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z129 65),(R u93 Z1490 93),(R (R Z2676 u84 84) u120 120),(R (R (R (R Z5123 u14 14) u56 56) u78 78) u120 120)⟩,⟨Z455,(R Z1763 u97 97),Z2988,(R (R Z6076 u44 44) u108 108)⟩,⟨Z981,(R u39 Z2039 39),(R u128 Z3242 128),Z6592⟩,⟨Z1322,(R u109 Z2363 109),Z3795,Z1322⟩⟩,⟨⟨Z247,(R u93 Z1528 93),Z2768,(R (R Z5146 u14 14) u78 78)⟩,⟨(R u76 Z545 76),Z1837,Z3029,(R (R Z6268 u44 44) u108 108)⟩,⟨(R u29 Z1044 29),Z2136,Z3318,(R Z6736 u24 24)⟩,⟨Z1355,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3875,Z1355⟩⟩,⟨⟨(R u39 Z309 39),(R u93 Z1582 93),(R (R Z2834 u103 103) u120 120),(R (R Z5192 u14 14) u78 78)⟩,⟨(R u76 Z605 76),Z1871,Z3049,Z6436⟩,⟨Z1145,(R Z2236 u108 108),Z3575,(R (R Z7370 u44 44) u108 108)⟩,⟨Z1409,(R u49 Z2530 49),Z4839,Z1409⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1417,(R u113 Z2553 113),(R (R Z4872 u56 56) u120 120)⟩,⟨Z340,(R u93 Z1593 93),(R Z2839 u103 103),(R (R Z5439 u56 56) u120 120)⟩,⟨(R u109 (R u93 Z663 93) 109),Z1924,Z3067,(R Z6456 u24 24)⟩,⟨Z1181,Z2241,Z3617,(R (R Z7539 u44 44) u108 108)⟩⟩,⟨⟨Z87,(R u76 Z1458 76),(R u113 Z2613 113),(R (R Z5095 u14 14) u78 78)⟩,⟨(R u80 Z381 80),(R Z1735 u33 33),Z2970,Z6000⟩,⟨(R u20 Z894 20),Z1976,(R u109 (R u93 Z3150 93) 109),Z6536⟩,⟨Z1254,(R u109 Z2324 109),Z3756,(R (R (R Z7671 u24 24) u44 44) u108 108)⟩⟩,⟨⟨(R u76 Z178 76),(R u93 Z1496 93),(R u49 Z2682 49),(R (R Z5129 u14 14) u78 78)⟩,⟨(R u76 Z499 76),Z1811,Z2993,Z6140⟩,⟨(R Z988 u81 81),(R (R Z2079 u103 103) u120 120),(R u128 Z3294 128),Z6616⟩,⟨Z1330,(R u45 Z2385 45),Z3823,Z1330⟩⟩,⟨⟨Z283,(R u29 Z1554 29),Z2779,(R (R Z5163 u14 14) u78 78)⟩,⟨Z556,Z1850,Z3034,Z6380⟩,⟨(R u93 Z1083 93),(R Z2184 u108 108),Z3375,(R Z6821 u24 24)⟩,⟨Z1360,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3885,Z1360⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u20 Z1424 20),(R u113 Z2557 113),(R (R Z5060 u14 14) u78 78)⟩,⟨(R Z350 u103 103),(R (R Z1627 u16 16) u24 24),(R u113 Z2928 113),(R (R Z5757 u56 56) u120 120)⟩,⟨(R Z748 u16 16),Z1943,Z3082,(R (R (R Z6466 u24 24) u44 44) u108 108)⟩,⟨Z1193,(R u45 Z2300 45),Z3632,(R Z7572 u24 24)⟩⟩,⟨⟨(R u65 Z116 65),(R u29 Z1483 29),(R u113 Z2617 113),(R (R Z5100 u14 14) u78 78)⟩,⟨Z391,Z1754,Z2979,Z6016⟩,⟨(R (R Z930 u81 81) u84 84),(R u39 Z1996 39),(R u128 Z3195 128),Z6560⟩,⟨(R u93 Z1287 93),Z2329,Z3762,(R (R Z7800 u44 44) u108 108)⟩⟩,⟨⟨(R u1 Z195 1),(R u29 Z1501 29),(R u113 Z2719 113),(R (R Z5136 u14 14) u78 78)⟩,⟨Z512,Z1819,Z2999,Z6180⟩,⟨(R u20 Z997 20),(R u109 Z2110 109),(R u128 Z3303 128),(R (R Z6644 u44 44) u108 108)⟩,⟨Z1342,(R u45 (R u39 Z2396 39) 45),Z3856,Z1342⟩⟩,⟨⟨(R Z294 u78 78),(R u29 Z1565 29),(R Z2784 u120 120),(R (R (R (R Z5179 u14 14) u56 56) u78 78) u120 120)⟩,⟨(R u76 Z593 76),Z1857,Z3042,Z6408⟩,⟨Z1127,(R Z2188 u108 108),Z3462,(R Z6889 u24 24)⟩,⟨Z1394,(R u113 Z2511 113),(R (R Z4757 u14 14) u78 78),Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1440,(R u49 Z2588 49),(R (R Z5067 u14 14) u78 78)⟩,⟨Z357,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2942,(R (R Z5849 u56 56) u120 120)⟩,⟨(R u80 (R u76 Z808 76) 80),Z1963,(R u128 Z3089 128),(R Z6480 u24 24)⟩,⟨Z1198,(R u109 Z2316 109),Z3642,(R (R (R Z7636 u24 24) u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z126 65),(R u93 Z1487 93),(R Z2649 u56 56),(R (R Z5116 u14 14) u78 78)⟩,⟨Z398,(R Z1760 u97 97),Z2985,Z6064⟩,⟨(R Z962 u17 17),Z2030,Z3209,Z6580⟩,⟨(R Z1304 u81 81),(R u45 Z2335 45),Z3767,(R Z1304 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),(R u29 Z1507 29),Z2754,(R (R Z5142 u14 14) u78 78)⟩,⟨(R u76 Z542 76),Z1828,Z3018,(R (R Z6208 u44 44) u108 108)⟩,⟨(R u20 Z1004 20),(R u109 Z2122 109),(R u128 (R Z3314 u120 120) 128),Z6664⟩,⟨Z1348,(R u109 Z2421 109),Z3868,Z1348⟩⟩,⟨⟨(R Z299 u78 78),(R u29 Z1569 29),(R u39 Z2807 39),(R (R (R (R Z5188 u14 14) u56 56) u78 78) u120 120)⟩,⟨(R u76 Z599 76),(R Z1868 u108 108),Z3046,(R (R Z6424 u44 44) u108 108)⟩,⟨Z1142,Z2229,Z3498,(R (R (R Z7111 u24 24) u44 44) u108 108)⟩,⟨Z1406,(R u49 Z2523 49),(R (R Z4767 u14 14) u78 78),Z1406⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u76 Z1449 76),(R u113 Z2603 113),(R (R Z5072 u14 14) u78 78)⟩,⟨(R (R Z377 u16 16) u24 24),(R u128 (R u80 Z1652 80) 128),Z2958,Z5980⟩,⟨(R u80 (R u76 Z821 76) 80),Z1972,(R u45 (R u29 Z3115 29) 45),Z6500⟩,⟨Z1230,(R u109 Z2320 109),Z3680,(R (R (R Z7660 u24 24) u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z130 65),(R u93 Z1492 93),(R (R Z2677 u84 84) u120 120),(R (R Z5124 u14 14) u78 78)⟩,⟨Z459,Z1765,Z2989,Z6084⟩,⟨(R (R Z983 u81 81) u84 84),Z2041,(R u128 Z3243 128),Z6596⟩,⟨Z1323,(R Z2381 u78 78),Z3811,Z1323⟩⟩,⟨⟨Z263,(R u93 Z1531 93),Z2769,(R (R Z5147 u14 14) u78 78)⟩,⟨(R u76 Z546 76),(R Z1844 u44 44),Z3030,Z6360⟩,⟨(R u93 Z1070 93),Z2156,Z3333,(R Z6794 u24 24)⟩,⟨Z1356,(R (R Z2459 u16 16) u64 64),Z3879,Z1356⟩⟩,⟨⟨(R u39 Z310 39),(R u93 Z1583 93),(R Z2835 u120 120),(R (R Z5231 u56 56) u120 120)⟩,⟨(R u80 (R u76 Z608 76) 80),(R u45 (R u39 Z1873 39) 45),Z3050,Z6440⟩,⟨Z1146,(R Z2237 u108 108),Z3589,(R Z7489 u24 24)⟩,⟨Z1410,(R u113 Z2549 113),Z4840,Z1410⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14638 ok14638)
