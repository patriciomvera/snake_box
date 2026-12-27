import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s11079 : Store4 := (node (node (node (node (node (lf 1106053) (lf 4899528773) (lf 3178861) (lf 91268860657676)) (node (lf 7748434236364146507923) (lf 135804116164807) (lf 123158188638304) (lf 7748434236364146507923)) (node (lf 1035923583015338118) (lf 7315726437) (lf 698139315498287116) (lf 1035923583015338118)) (node (lf 12416639157) (lf 132507057856721) (lf 1130511269750145062) (lf 12416639157))) (node (node (lf 10000343173) (lf 44535388872717) (lf 13087654060) (lf 8560118002699601379364)) (node (lf 30238650343447) (lf 1827037) (lf 12214403126) (lf 30238650343447)) (node (lf 3825508361) (lf 7449944167) (lf 1130531059349127182) (lf 3825508361)) (node (lf 2056383) (lf 16443416757) (lf 1130517868027969592) (lf 2056383))) (node (node (lf 10134610055) (lf 16040648847) (lf 95667712753688) (lf 10134610055)) (node (lf 828746454143238280) (lf 15101305037) (lf 1966152) (lf 828746454143238280)) (node (lf 1071952929991475342) (lf 16577781927) (lf 1130504671606538262) (lf 1071952929991475342)) (node (lf 4228309023) (lf 2089211) (lf 1130531063107223622) (lf 4228309023))) (node (node (lf 918820095354028164) (lf 16309215443) (lf 10603790366) (lf 918820095354028164)) (node (lf 319523) (lf 8657838161) (lf 1130504670667014152) (lf 319523)) (node (lf 9002857885867424645268) (lf 130307497500845) (lf 16846225512) (lf 9002857885867424645268)) (node (lf 565315) (lf 3424565) (lf 78074452492296) (lf 565315)))) (node (node (node (lf 1597573) (lf 4899528713) (lf 3162479) (lf 101165136543766)) (node (lf 117108257235091) (lf 999917328870719638) (lf 16107552840) (lf 117108257235091)) (node (lf 3825524773) (lf 7852564549) (lf 1130494775330652172) (lf 3825524773)) (node (lf 12953526453) (lf 132506990739664) (lf 1044926383417786406) (lf 12953526453))) (node (node (lf 13221601413) (lf 114912724033677) (lf 12886327459) (lf 8560181070686570725444)) (node (lf 118207768879251) (lf 1827027) (lf 14362869846) (lf 118207768879251)) (node (lf 11745468587) (lf 7986864231) (lf 1130504671472320532) (lf 11745468587)) (node (lf 1400987) (lf 16577880279) (lf 891820488761327684) (lf 1400987))) (node (node (lf 13355901063) (lf 1071978770662473870) (lf 10201137176) (lf 13355901063)) (node (lf 1286299) (lf 14832738461) (lf 9371954913417183887446) (lf 1286299)) (node (lf 12282405043) (lf 16175145191) (lf 1130538756467507222) (lf 12282405043)) (node (lf 12953575599) (lf 1148555360443547838) (lf 1130538759688732742) (lf 12953575599))) (node (node (lf 11745222795) (lf 7852433429) (lf 1425580) (lf 11745222795)) (node (lf 1466531) (lf 15101313232) (lf 1130512367248523272) (lf 1466531)) (node (lf 93696104730989123407855638) (lf 1067481769849749676) (lf 16510050422) (lf 93696104730989123407855638)) (node (lf 1613893) (lf 3195205) (lf 114358336749576) (lf 1613893)))) (node (node (node (lf 1597575) (lf 4899512329) (lf 3277175) (lf 127554355527716)) (node (lf 117108525703317) (lf 5839167513) (lf 15033811040) (lf 117108525703317)) (node (lf 319497) (lf 15638241445) (lf 1130512367516958732) (lf 319497)) (node (lf 1564861) (lf 16577880275) (lf 1071947981182058534) (lf 1564861))) (node (node (lf 4764852231) (lf 8707854109071898132620) (lf 1573027) (lf 4764852231)) (node (lf 7896026205551489900678) (lf 1728715) (lf 13690830920) (lf 7896026205551489900678)) (node (lf 130303739076749) (lf 16040927463) (lf 936833944576983060) (lf 130303739076749)) (node (lf 4094074909) (lf 16577650871) (lf 1044942876092203076) (lf 4094074909))) (node (node (lf 9195012228) (lf 6510223433) (lf 918828892453175324) (lf 9195012228)) (node (lf 1286173) (lf 1843423) (lf 1130481580922486792) (lf 1286173)) (node (lf 64324987297813) (lf 16040960235) (lf 12349300792) (lf 64324987297813)) (node (lf 17114325175) (lf 3285391) (lf 1130533262801600592) (lf 17114325175))) (node (node (lf 122893) (lf 1098999269653364884) (lf 112161729380424) (lf 122893)) (node (lf 125905692565637) (lf 1892581) (lf 1130531058946473992) (lf 125905692565637)) (node (lf 135801968320663) (lf 16175194343) (lf 891802896575283236) (lf 135801968320663)) (node (lf 1026932878448541828) (lf 3260743) (lf 7305793433487435923464) (lf 1026932878448541828)))) (node (node (node (lf 1089541) (lf 7047028745) (lf 3383707) (lf 127555697705016)) (node (lf 7822230220957885309074) (lf 6510256153) (lf 1144013269854912564) (lf 7822230220957885309074)) (node (lf 7046750217) (lf 16443547845) (lf 1130531059214909452) (lf 7046750217)) (node (lf 2056381) (lf 13724904574675183108148) (lf 882806692436803640) (lf 2056381))) (node (node (lf 9597689991) (lf 14027382927) (lf 14228676692) (lf 9597689991)) (node (lf 84122774184073) (lf 1663131) (lf 14227767368) (lf 84122774184073)) (node (lf 96218744414351) (lf 16577847527) (lf 1107970730417373204) (lf 96218744414351)) (node (lf 12685058221) (lf 16443580601) (lf 1107993270875504708) (lf 12685058221))) (node (node (lf 9597722763) (lf 131956429430988) (lf 117658213859356) (lf 9597722763)) (node (lf 1302559) (lf 17114587351) (lf 738675560167014408) (lf 1302559)) (node (lf 134702322458773) (lf 1639370194860933196) (lf 16845946950) (lf 134702322458773)) (node (lf 106115624304824) (lf 3375389) (lf 1130533264412213352) (lf 106115624304824))) (node (node (lf 106505) (lf 1761367) (lf 15033794656) (lf 106505)) (node (lf 1026919682161262724) (lf 1892547) (lf 1130537656016338952) (lf 1026919682161262724)) (node (lf 3825655833) (lf 17114718383) (lf 1107975678689460260) (lf 3825655833)) (node (lf 98531217821732469624815622) (lf 3162467) (lf 8560181037701221892104) (lf 98531217821732469624815622))))) (node (node (node (node (lf 1138821) (lf 57729259987013) (lf 3195245) (lf 114358605185036)) (node (lf 29139004497941) (lf 135804653068487) (lf 1573038) (lf 29139004497941)) (node (lf 1035927981061849222) (lf 7852597349) (lf 10403020812) (lf 1035927981061849222)) (node (lf 12953526455) (lf 1085498367919587536) (lf 1130512369261789222) (lf 12953526455))) (node (node (lf 11074084997) (lf 59928820162573) (lf 112161730093132) (lf 7305793448880598712356)) (node (lf 47830836387863) (lf 1810643) (lf 117659958689846) (lf 47830836387863)) (node (lf 466953) (lf 7986815079) (lf 1130485979774369812) (lf 466953)) (node (lf 1466539) (lf 1103514964915290292) (lf 1130531062167699512) (lf 1466539))) (node (node (lf 11208351879) (lf 1071978771065159878) (lf 954858788715397144) (lf 11208351879)) (node (lf 101165338624136) (lf 15101304989) (lf 17046683720) (lf 101165338624136)) (node (lf 1071961176664260750) (lf 15503777959) (lf 882790749182656534) (lf 1071961176664260750)) (node (lf 8523341879) (lf 2056435) (lf 1130533262130511942) (lf 8523341879))) (node (node (lf 918828892453707914) (lf 14430134419) (lf 117658348077086) (lf 918828892453707914)) (node (lf 1351843) (lf 123709958095056) (lf 882790748243132424) (lf 1351843)) (node (lf 1499191) (lf 1080994218402152652) (lf 15838961772) (lf 1499191)) (node (lf 581699) (lf 3359031) (lf 90169080578056) (lf 581699)))) (node (node (node (lf 1138823) (lf 5436416069) (lf 3285391) (lf 91270471270436)) (node (lf 117108525670547) (lf 1108007568553951382) (lf 1425480) (lf 117108525670547)) (node (lf 2617548809) (lf 15906709733) (lf 828747552983023628) (lf 2617548809)) (node (lf 12416622745) (lf 7986913395) (lf 1130531060959739942) (lf 12416622745))) (node (node (lf 11074183301) (lf 130305886822541) (lf 1597614) (lf 11074183301)) (node (lf 118209782161559) (lf 1827019) (lf 15033958496) (lf 118209782161559)) (node (lf 15772000427) (lf 7449927751) (lf 1130511268542185492) (lf 15772000427)) (node (lf 2056363) (lf 17114783959) (lf 1130512371275055172) (lf 2056363))) (node (node (lf 13356032135) (lf 1712209) (lf 117657945423896) (lf 13356032135)) (node (lf 1302683) (lf 6376054815) (lf 139652339056726) (lf 1302683)) (node (lf 12148170899) (lf 16175145189) (lf 11007123492) (lf 12148170899)) (node (lf 12953575583) (lf 1148555359906676926) (lf 138001997889606) (lf 12953575583))) (node (node (lf 11745222791) (lf 64327135043605) (lf 954862088592457780) (lf 11745222791)) (node (lf 10773348927598900822020) (lf 15101296848) (lf 936833943771676680) (lf 10773348927598900822020)) (node (lf 101717107859607) (lf 1957999) (lf 747687708499165220) (lf 101717107859607)) (node (lf 97926681079912863791333380) (lf 3293509) (lf 127552476479496) (lf 97926681079912863791333380)))) (node (node (node (lf 1335435) (lf 57729259970569) (lf 3449251) (lf 11006902308)) (node (lf 117108257235077) (lf 6510272585) (lf 1008911881727639604) (lf 117108257235077)) (node (lf 860199) (lf 16443613413) (lf 936833944040112140) (lf 860199)) (node (lf 1548467) (lf 16309182643) (lf 1130534359494672422) (lf 1548467))) (node (node (lf 2617434119) (lf 8707854107422429315212) (lf 1597632) (lf 2617434119)) (node (lf 1253401) (lf 2056403) (lf 1144026463994478664) (lf 1253401)) (node (lf 846771849111306380) (lf 16577798375) (lf 1130517865612050452) (lf 846771849111306380)) (node (lf 12953559221) (lf 16577896681) (lf 1130531062973005892) (lf 12953559221))) (node (node (lf 83572078723204) (lf 15101206733) (lf 963864888726962204) (lf 83572078723204)) (node (lf 10478164998020038606868) (lf 17114603743) (lf 698140414741495816) (lf 10478164998020038606868)) (node (lf 93089501971846011145191444) (lf 9224444023324234301610) (lf 16845832248) (lf 93089501971846011145191444)) (node (lf 12819226783) (lf 3318163) (lf 1130534362313244752) (lf 12819226783))) (node (node (lf 5435940877) (lf 1098995421161226388) (lf 954875282731991116) (lf 5435940877)) (node (lf 810742502000967812) (lf 1876163) (lf 1130533257969762312) (lf 810742502000967812)) (node (lf 9076653869361651925142) (lf 140203907735727) (lf 1130512369127571492) (lf 9076653869361651925142)) (node (lf 1026937276495052932) (lf 3293511) (lf 7674728314962298044424) (lf 1026937276495052932)))) (node (node (node (lf 4630618117) (lf 1679563) (lf 13087473688) (lf 12349079608)) (node (lf 7822230218758660702340) (lf 5704851481) (lf 117659824472116) (lf 7822230218758660702340)) (node (lf 466981) (lf 16443547813) (lf 1098963530625744908) (lf 466981)) (node (lf 1564851) (lf 16443662549) (lf 1130511270958104632) (lf 1564851))) (node (node (lf 10134560903) (lf 16040730767) (lf 14362894422) (lf 10134560903)) (node (lf 101715094462601) (lf 9224371956932425629850) (lf 1008923970718318664) (lf 101715094462601)) (node (lf 131403384938639) (lf 16040911047) (lf 10403102742) (lf 131403384938639)) (node (lf 12685058205) (lf 16510779576) (lf 1130538759554515012) (lf 12685058205))) (node (node (lf 5167620109) (lf 14430150867) (lf 95668115406878) (lf 5167620109)) (node (lf 10551960982613777399830) (lf 2089183) (lf 747682759421771784) (lf 10551960982613777399830)) (node (lf 9002857885867424759956) (lf 132507057873069) (lf 13959913552) (lf 9002857885867424759956)) (node (lf 12953567420) (lf 3359007) (lf 1130537662458789992) (lf 12953567420))) (node (node (lf 663565) (lf 7986667591) (lf 17047060606) (lf 663565)) (node (lf 100617059360903) (lf 1892515) (lf 1107970729612066824) (lf 100617059360903)) (node (lf 3825639449) (lf 132507192107241) (lf 90170356400164) (lf 3825639449)) (node (lf 15503909063) (lf 3178857) (lf 78074720927756) (lf 15503909063))))) (node (node (node (node (lf 1204357) (lf 5436416071) (lf 3309933) (lf 114358739402766)) (node (lf 46731190542357) (lf 135804116066455) (lf 112161863598152) (lf 46731190542357)) (node (lf 8486322024707295297670) (lf 7047258181) (lf 738675560435449868) (lf 8486322024707295297670)) (node (lf 12416639129) (lf 132507124990160) (lf 936839992360697894) (lf 12416639129))) (node (node (lf 13221568645) (lf 59928551661581) (lf 112163273670732) (lf 7305793449980110340134)) (node (lf 47832447000599) (lf 2056413) (lf 1572936) (lf 47832447000599)) (node (lf 860217) (lf 7047274567) (lf 10403086356) (lf 860217)) (node (lf 1466523) (lf 2023543) (lf 1130537659237564472) (lf 1466523))) (node (node (lf 13355835527) (lf 999913480043151502) (lf 11678187544) (lf 13355835527)) (node (lf 237595) (lf 14832804045) (lf 116561923440716) (lf 237595)) (node (lf 1071961176664227982) (lf 1908841) (lf 1130511268676403222) (lf 1071961176664227982)) (node (lf 8523341855) (lf 2056427) (lf 1130534361642156102) (lf 8523341855))) (node (node (lf 918828892453707908) (lf 7852433477) (lf 12886327468) (lf 918828892453707908)) (node (lf 1368227) (lf 123709958095056) (lf 1130511267736879112) (lf 1368227)) (node (lf 65424767508503) (lf 1080994218402152620) (lf 16846258284) (lf 65424767508503)) (node (lf 1614019) (lf 3424567) (lf 91268592222216) (lf 1614019)))) (node (node (node (lf 1204359) (lf 57729796874309) (lf 3309941) (lf 101166076067876)) (node (lf 117110136283283) (lf 1108003719927611542) (lf 139649654702152) (lf 117110136283283)) (node (lf 7046750245) (lf 16443580645) (lf 882790748511567884) (lf 7046750245)) (node (lf 12953526425) (lf 16577896691) (lf 1062940781927301158) (lf 12953526425))) (node (node (lf 13221798021) (lf 8707854109071898132676) (lf 13087703092) (lf 13221798021)) (node (lf 6715326495144419672198) (lf 2056415) (lf 1966272) (lf 6715326495144419672198)) (node (lf 11745452171) (lf 7986798663) (lf 891797948303196180) (lf 11745452171)) (node (lf 2056347) (lf 17114783927) (lf 936856485035114564) (lf 2056347))) (node (node (lf 204809) (lf 53331750395977) (lf 123155503644696) (lf 204809)) (node (lf 1269907) (lf 8523603999) (lf 698134917183275016) (lf 1269907)) (node (lf 8929043885775664726162) (lf 131957033582820) (lf 11141341222) (lf 8929043885775664726162)) (node (lf 17114341567) (lf 9408965512754617893054) (lf 1044949473161969744) (lf 17114341567))) (node (node (lf 11745353871) (lf 1098999269653364932) (lf 12081004596) (lf 11745353871)) (node (lf 99517413499013) (lf 942183) (lf 1130517864806744072) (lf 99517413499013)) (node (lf 135802102669479) (lf 201218077835366) (lf 828752501791981604) (lf 135802102669479)) (node (lf 97926681115941660810297348) (lf 3162439) (lf 7231952413996934955016) (lf 97926681115941660810297348)))) (node (node (node (lf 1335443) (lf 7047094345) (lf 3187075) (lf 101166210285606)) (node (lf 117110136316053) (lf 6510272537) (lf 963869282075738164) (lf 117110136316053)) (node (lf 3825524745) (lf 15906676933) (lf 1130517865075179532) (lf 3825524745)) (node (lf 1548459) (lf 9224480056519836713138) (lf 1107976778201088038) (lf 1548459))) (node (node (lf 4764917767) (lf 14027415695) (lf 112163272884296) (lf 4764917767)) (node (lf 1677893641) (lf 1728667) (lf 963886874261880904) (lf 1677893641)) (node (lf 1062952877763674276) (lf 15638257863) (lf 1130531059751780372) (lf 1062952877763674276)) (node (lf 12953559213) (lf 16577896633) (lf 1130533261996294212) (lf 12953559213))) (node (node (lf 10201669766) (lf 16175079633) (lf 11544002588) (lf 10201669766)) (node (lf 990895282651873428) (lf 15101321375) (lf 10402988040) (lf 990895282651873428)) (node (lf 101716973625493) (lf 1941613) (lf 13154607172) (lf 101716973625493)) (node (lf 17114325167) (lf 3350935) (lf 1130537660848177232) (lf 17114325167))) (node (node (lf 122889) (lf 9003002017000365523092) (lf 963882481986748492) (lf 122889)) (node (lf 1026919682631049378) (lf 1876131) (lf 1071941932593037320) (lf 1026919682631049378)) (node (lf 3825655861) (lf 16175194287) (lf 1044925283906158628) (lf 3825655861)) (node (lf 1630279) (lf 3277145) (lf 8560172030501967134728) (lf 1630279)))) (node (node (node (lf 4630683653) (lf 1925323) (lf 94568940011548) (lf 6789149506826970382372)) (node (lf 7822230220957885309060) (lf 6510157849) (lf 1008911881861857334) (lf 7822230220957885309060)) (node (lf 303113) (lf 15369543845) (lf 1130511268139532302) (lf 303113)) (node (lf 1564843) (lf 16443662517) (lf 1130512370469748792) (lf 1564843))) (node (node (lf 11208302727) (lf 13624729743) (lf 15033983072) (lf 11208302727)) (node (lf 101715094446217) (lf 6241755165) (lf 14362001480) (lf 101715094446217)) (node (lf 855780147877691534) (lf 16040911015) (lf 738675561106538518) (lf 855780147877691534)) (node (lf 12684992669) (lf 135256306679992) (lf 1130517868967493702) (lf 12684992669))) (node (node (lf 112711552966797) (lf 16309199059) (lf 819741998432305182) (lf 112711552966797)) (node (lf 999903581552459918) (lf 1826975) (lf 1130494775062216712) (lf 999903581552459918)) (node (lf 9002839869819446395028) (lf 130307900154029) (lf 16846028880) (lf 9002839869819446395028)) (node (lf 12953567416) (lf 3440927) (lf 1130538761970434152) (lf 12953567416))) (node (node (lf 663561) (lf 5839052823) (lf 12886327368) (lf 663561)) (node (lf 819750800901554310) (lf 1925283) (lf 85221279006728) (lf 819750800901554310)) (node (lf 106115288719541) (lf 132507192107217) (lf 828753601303609382) (lf 106115288719541)) (node (lf 1035945575395639430) (lf 3211625) (lf 81373255860236) (lf 1035945575395639430))))) (node (node (node (node (lf 1335429) (lf 7047028807) (lf 3342701) (lf 101165002326036)) (node (lf 46732801187861) (lf 1108007568553951430) (lf 116559910174792) (lf 46732801187861)) (node (lf 319525) (lf 7315693637) (lf 747682759690207244) (lf 319525)) (node (lf 106115288703129) (lf 132507124957392) (lf 1130517866820010022) (lf 106115288703129))) (node (node (lf 11074117765) (lf 130306155323589) (lf 1597612) (lf 7674737355146901635140)) (node (lf 47832447049751) (lf 1810587) (lf 14228652116) (lf 47832447049751)) (node (lf 860169) (lf 7047274535) (lf 828747553519894548) (lf 860169)) (node (lf 2056371) (lf 13798700558169410289718) (lf 1107986673805738040) (lf 2056371))) (node (node (lf 11208417415) (lf 1071978771065159822) (lf 954846689523990552) (lf 11208417415)) (node (lf 253979) (lf 14832803997) (lf 16107864148) (lf 253979)) (node (lf 3691421747) (lf 1621353597059760200) (lf 1130537656955863062) (lf 3691421747)) (node (lf 12953575607) (lf 70927023792239) (lf 1130537660177088582) (lf 12953575607))) (node (node (lf 1171471) (lf 5704818709) (lf 112161864384588) (lf 1171471)) (node (lf 1400995) (lf 15101313244) (lf 891797947497889800) (lf 1400995)) (node (lf 93694038668630720082395158) (lf 8855504637150434525356) (lf 15973179502) (lf 93694038668630720082395158)) (node (lf 1630403) (lf 3178821) (lf 101164197019656) (lf 1630403)))) (node (node (node (lf 1335431) (lf 7047028805) (lf 3162487) (lf 114360215797796)) (node (lf 99516339658901) (lf 1108007568553853078) (lf 14362722390) (lf 99516339658901)) (node (lf 466983) (lf 15638241477) (lf 891797947766325260) (lf 466983)) (node (lf 864792845495992472) (lf 16443662547) (lf 1130533259983028262) (lf 864792845495992472))) (node (node (lf 4764803079) (lf 8117504253868195217548) (lf 13087719478) (lf 4764803079)) (node (lf 7896026205551489900690) (lf 1826971) (lf 131955086164040) (lf 7896026205551489900690)) (node (lf 15772016811) (lf 6912794663) (lf 1130512368053829652) (lf 15772016811)) (node (lf 9224227824150015983770) (lf 16577781975) (lf 1130517868833275972) (lf 9224227824150015983770))) (node (node (lf 83572078723204) (lf 6510223437) (lf 16107372568) (lf 83572078723204)) (node (lf 1269899) (lf 15101321431) (lf 698136016694919176) (lf 1269899)) (node (lf 1482805) (lf 7449976939) (lf 16845684774) (lf 1482805)) (node (lf 12819292335) (lf 3187075) (lf 1130531063778312272) (lf 12819292335))) (node (node (lf 783713206178758790) (lf 990909030104334484) (lf 12215222326) (lf 783713206178758790)) (node (lf 125906229502117) (lf 106994141370981130044981282) (lf 1044920334828765192) (lf 125906229502117)) (node (lf 100617327796375) (lf 16175194347) (lf 882795697320525860) (lf 100617327796375)) (node (lf 97926681115943859833552900) (lf 3211591) (lf 7305739390291907379208) (lf 97926681115943859833552900)))) (node (node (node (lf 7158066364012550996100) (lf 5436416009) (lf 3219847) (lf 127554489745446)) (node (lf 117108525670533) (lf 6510256201) (lf 12080185396) (lf 117108525670533)) (node (lf 7046897703) (lf 15906676901) (lf 1044920335097200652) (lf 7046897703)) (node (lf 1548443) (lf 2007157) (lf 91269868027942) (lf 1548443))) (node (node (lf 4765048839) (lf 16040730823) (lf 1597512) (lf 4765048839)) (node (lf 10330428896601853558792) (lf 2056395) (lf 131955623100488) (lf 10330428896601853558792)) (node (lf 1062952877763674252) (lf 15638257831) (lf 1130537656821645332) (lf 1062952877763674252)) (node (lf 12953559197) (lf 16577798329) (lf 1130537660042870852) (lf 12953559197))) (node (node (lf 10201669764) (lf 132506252353741) (lf 10469572636) (lf 10201669764)) (node (lf 990895282651873420) (lf 1827031) (lf 16845438984) (lf 990895282651873420)) (node (lf 134702591025317) (lf 200118431989860) (lf 13288824902) (lf 134702591025317)) (node (lf 106115624304824) (lf 3424537) (lf 1130538760359821392) (lf 106115624304824))) (node (node (lf 663567) (lf 1098999269653250196) (lf 14362706006) (lf 663567)) (node (lf 1026915284114751620) (lf 1925351) (lf 1130534357481406472) (lf 1026915284114751620)) (node (lf 31339772813337) (lf 16040943791) (lf 1062939682415673380) (lf 31339772813337)) (node (lf 12027736542807803314182) (lf 3318163) (lf 7674737322161552801800) (lf 12027736542807803314182)))) (node (node (node (lf 9463472261) (lf 59928820162629) (lf 11678351523) (lf 8560036937906308562980)) (node (lf 1237015) (lf 1549285556453179416) (lf 963870381587365942) (lf 1237015)) (node (lf 860197) (lf 1892455) (lf 1044920335231418382) (lf 860197)) (node (lf 1564827) (lf 16443547861) (lf 936849887965347896) (lf 1564827))) (node (node (lf 13355786375) (lf 14966907023) (lf 11543969816) (lf 13355786375)) (node (lf 101165338640532) (lf 15101305045) (lf 15033172040) (lf 101165338640532)) (node (lf 1071961176664260774) (lf 16577781959) (lf 1130494776001740822) (lf 1071961176664260774)) (node (lf 864795044384964764) (lf 16510681272) (lf 1044943975603830854) (lf 864795044384964764))) (node (node (lf 774704907278172292) (lf 14295916691) (lf 963857187447832606) (lf 774704907278172292)) (node (lf 303139) (lf 1843297) (lf 828747552714588168) (lf 303139)) (node (lf 9002857884217955877012) (lf 132507057823917) (lf 15570526312) (lf 9002857884217955877012)) (node (lf 12953551032) (lf 3326245) (lf 76974940848136) (lf 12953551032))) (node (node (lf 10134659219) (lf 7986667543) (lf 112163072360524) (lf 10134659219)) (node (lf 1035927981531652258) (lf 8929278100447367282850) (lf 1130481581190922252) (lf 1035927981531652258)) (node (lf 101717107974297) (lf 132507192074449) (lf 882796796832153638) (lf 101717107974297)) (node (lf 44535120453701) (lf 3309929) (lf 90169349013516) (lf 44535120453701))))))
set_option maxRecDepth 524288 in
private def p11079 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x40615882d906a613641d5812702020cdc2ba435385b20ac41d5811d023e040419b84ee85b3140c15382b9044600941198197035204dc158802506a60b642b74353804a047c0838467044a16c431b857e85630a9c15c80cf019a103411982230046065c0d4813705621334088850702020cdc093851685630ac416cc22508cd0ac627181110afe040419b81270b61088e1118197035204dc066819f019e0ac416c813e8553033c065806e8447065c0d481370446067c1a9813d056108c606680cf0849088e1548197035204dc1a982b9054e08ec11882230a0e041c0898505093e145a111c0cd019e108420f8223081a1614083860e884b03dc07182f3002d108606680cf0846109400b441f883e088c10f850c883f144c11285ac87570eac083811d09b50eae2b5811109b10dce1b9811f022615aa1b9c575020e1622154c197035204dc1a980cd019e1634154801701c60dca154c197035204dc1a9858d05520dce083857686a7033406782d981ca109c00b42b1819a033c210841f002d0aa617980f6853f09ec14f82a881eb055c07a412d825a050a155c2b105560a2a0a2c3ab05b20f220a0c145033a05020eac37303a90246048826e83ab07541a94341868203fa223c1c903b306240ec435f86be0d6c17f42e984aa0ba218ac315088d074e0e983dc8ca30c5c07c464f836a191a326c25b0511192e0c6805685870b0c16882e68c93062402b41c7838e060c0ec40c581060312323c1c903b506f615f82e682fb071c0be81bc8c5f0104317430984d60c2209dc043027519161bf834c8c870c6c07a463d861e0d32075c31d01d518ae015862a82b300ac18d815901f103ae0168446805300a4075423f847a08fa315c3110c43055407c461f863603e230ec2a10515127e18880f685d7096c17541ed84ce07b206ac33706220e3c08080f901aa03da22fc31d01f10c6618e80f6853f0a7c1f8413b82760c620f1c03503c5117609782fe86030ff41a3408d86020d1a040c08d0101083600d820c86130c240f640a5814a117c050849e814b0294051845c8ae70c3c0f84571807a01421fbc3f70c42044c30e428f864a0a3a1e8c03f07a110660128050882715c42b982ba88230c2c1bd834c829b0cec0a6420d844208321fbc125021e187a18cc33d020108a61a1814c83df0f1431540eb83ca08a200fc01f009d034e0f28318818b031406940df81be03aa06dc1e103dd031e06380da8327083c0c943f387ee0fca1f0c41307c10f8e20c83e28817102c208425d87860972318c1c90c6118e6023863887970cdc31e4081819a02021cac3c307290f261e083c886a70f041e540ff81ca03fa07cc0e301f103d607180f481ef038c07b41fd878a0d4a0a6c1e703f903a6074814c83e307940f84093808e024a1e7c047079d0416025810487ab07941ea4229845207c220bc03b0176014a115c3750705064e00e819283f30c5411540d5839e03520b8c03d0205024e07281710125040e072810283270784182819283c7078c0fc41ed83c207b20fbc32503ed0a0e034801683f309f40fc41038682040a140c283050108fe11f82ba882b0b141384403882e100a1ccc30904d60e621b3c307044a1052164c30b06a20dec1b3427781ca0b2205cc0b900a509ce13982a304ed0fa61d8828c865f0fa420b8037065d08ae0f2822a882b0d3c1ac40d7869e035a17dc2f905f6005a115c029045607c2140c28105750fae195836c87a70f4c1f5440f882a103a197c3ef065d040e0b68102879f0cdc31c438f81ca040a154c1e3065a09ec0fc428f879e0f9a146c28d05520a3a1c6c25b05150c661c6831905fd064e13381ec82c3001400080ac82bb05840c9815c85cb0b3c17242c980960b2216dc255071d02c60ea82da815f02c400680ae81e7038c01380f287cb0ab4122405980b201ba175c2d705750ba617582a105d1074e20983e480db074c03643ed80b2018212ec25d0729075e0e481d6879f0f3c1f681f68c83003c17f432f865e07de0f181f68c7f039419e82fe8c2300e412241f383ca00940f9439185fe0f0c1c882ba83d707840f545fb8bf6185c08386108bf7047c089860a83bf0f0c0ef420d83c20c1410681ea871f0b4417241df871e0aea032c06500f601c430240658bf601dc301406380c6000c032409d818e070405080da81330264002809c83bb038c011831b02ae03e202bc1df0322077202ac057000201521ebc41307ad18f6188834c82030394080463981ca18e231dc0e50686040231cc16b020518de072833702010fd61d083bc87a3079c19a81fc853f0f441fa829e879b0f041e640fd81ca03f2223c1e503e510360f280e3005a005a204c2c505750f7e20a840887a70f4c20643d5863a00b40f8437987ee0faa16ec267088d03761ea83de812f08e411b814281270d04081407f80fe02b2045c0970116005a044c0890126005a036c2dd019601b406e42db87820b6c1bc83ca820b03941a1810485df105c1f442c98686040a02ec2c900b9035e17780d707cd18d61f4841707f918ce094813e8c6306d40eb4187830e06f20ddc0e701d206ba0a4c195027d03560a48129037206ba047c1bb011e03521fcc3cf07f20bba317c07f002d18b612d827087b710641ed41bd8366075a06bc41507f10176064805d037a035a06ac0c901a918ae1a981a90575) (ReplayFast.packedGroup 6 0x12406d8043009608da024c3b70083010408180350032000418580f90066135406e81230222169c2ca80cf066e060407f40418066040c01a84d50032011c06d80cf0032012415c82af0082092206ec0dd033e0abc19883cd02060c2c01a8019000203e401984d5066e036c0ab862b066205440d4819f027e0cd415382b504e20c540af8223078e123206ec103006a0064000849f061603e400880e3034a0ad4098815701b903fe0d4819f0086050c07f41318616040c01a8019000203e4008803309aa038c0d4819f034a0ad40b980db008603fc0a1835105fe0e741ca40db8222036a06ec39505fe0d6c06e4035804e00d2081c03307560cdc08184d90236137c1e780330236137c27e84d3055e067c15382b5076e0a2c27d83c904fe03741c0837b09d60b8c27a82e1078e1322081c03307560cdc15782b5023a08cc1e7853d076e0a2c2bc827f01ba15ec15782a70702183c171821705c212ea080c3d30731033601984d4806b0c5c09880f6806700d42a6803d0066006411881fe806b00cc087855080670abc15a8055016602f405d81ef0066039408182fb0516040411480cd0a76155c29285550ad200d411d4101866e06141c7403380aa02ec15782b50066040415883d0806704040f78055076e02ec05e80b3083214ec2a685570a4a15542b48033040208ea0f7c039007a00fc08082af057207ba118c131046107be067824880cf019c122419782aa09c20bfc3470c6a08320afc1110b2d05460888590823f012c31d41018abe044c2a640df8222049c2c440db824615f2067c00f00220cc40f740cd819e083c06640cf8b52081c2d840cd840216fa00cc019019a038c0728372819b037c066802304820402066c101019e033400b82f301be044c08f812500a6036c2a5854d0aa203e40bf838e8203157c00cc10100320ae40d482af033e0c2c1c0834d06620cdc19a813f05520922080c019032e04040a8824702be1732123c0df032e0544080833d00320e3c1238317004603e409281810b3d091e123815180f60542120c11f0a95057e09d82b9055e057a0a8c1970202006415c82af0276054428b815f82be09120a8c197020204ec06f80e50572033415780cf02a2008c00b81e70489054608f85048203054406f819701ca033406782410b9a04040f380170046091e08f860e8483037c0cb80e50572033415780cf0482008c123424182a20902123c01703ce090a120c07b0a0a047c28b41518572037c0cb82af066e0e3c121819f034a0f4402a8185015605420ffc54b023615420cbc0df0352065c0cf82a70ab607fc120813f02020dcc1e882e503b60ae4153842908fa120417d824d045e11fa120c24705ee09042ab42478352065c0ff813300320ae415782c905ea0bf412382d906e50b2606f82c905f7033406781e5004a005a164c1a9032e07fc099801905720abc153822f06e60b2412342f783ea07fc080837300320d440cb81a903fe04cc18582d883ff156c06780cd081a0ae4153822f01c6037c011801705ee140c06780cd01c6008c00b840d0aaa08840ff843485ef079c2ab40cb8352067c06780cb00de090409f4231804608c216cc37b06c9057e185835106f60d0c15c82a70c7a08bc1b14151876205ca06fc15f02a2037a158c3b70515037e06f84cc83df0c2c0d282b506a20bfc1dc83b7072907a61bd836282bf057c2af81ef03d20ae415782b1066a0922158c0f5003107be0cb81a903de04cc00c838103d2067c1e5813f055108ee133829e846f0ae4157824884670474091856c83df0064185838106ca0bdc1a641e980320d441be81e903de0c2c1b24223841208442d441ef82be157a0f4c15f0abe0cc400c837d032e06a409983170699057e09384d482a301f403c851282030ae4157824281eb0e0406ec30b0699036e06680cf05f501c61e384b28033158c1118197035204dc00c80db00e20ad41538025004209bc15c823301ba0404112847108e6099c07a820b0a5a08dc2984101804a1552038c0db0032088c0cb81a9026e037406f80710476133a07ac2b9054e07a4100823308e1037e03d84ea81bb0ae415384cd004a008c01082330a0a047c28b80dd083e140428682a7056a09bc133847281bb140428682a7056a0dfc11b850f04de080413384b681b701e42814087823a15d200cc223000e00240cb81a9026e0ae4157819f054e0ad40f78101027e006408e81270246036c0d282b50a0a145c2858311066e040c04340db80f20062043c2ff01ea0e5200cc1a9033e040409f82a7055e0ae415a81ef0446001c00481a50032021c0f482b1023e046c27784df066e0c3c08182ff07720e52043c019099a04042b3834f09c60d9c20083df07d60b6200cc223054e0ae40128233032e06a409b819f020204fc2b380c9055e0ad400c82b10a1a047c08d85b10b3205c41e785b90a860a2c13f845300b611d200cc1a9033e04041118023054e0ae4012823300420d3c09f8019032e04dc15782b5010e14141b3840107be01ec1b6860f0656025c2094087832e0a9c0d282b5023e046c04382250a2e140428583b90a3609c40af826b02a211aa043c307069e032422883590802101420383df06f203741b680db01be0c7c1948087071e149c0b6853885b306a40cf84cd09ce01ec04b84ea85630ac4016802509b10ac627180230add)) (q (ReplayFast.packedGroup 6 0x13c42d181dd028e176c13a853504d61312018c325060a05fa017c005007a07d41e280310b660c44049802f0b69024e04980b583ea00140f6409381260d5401885b30622038c1e183c506620bfc00480f901ee04ec2c08049000a00f40d582a5022213940e1808f01d9024e002807b83ea0adc1f2403180660c9403d851d00620fcc1ff8033024a049c2cd84e503ba093c1a3407b800a07d403d84e50232160409d81ec806300c40fb406f82760912020c33103d900e631f81ec806f00142ae401b803607aa017c36306f607b2002c13d00660f0c00280390b6613c40178037063605640b485350746010405a826702ae030414f85a30bba0454049858a806f04f401c85b300660a94159826d006e176a01cc0050072049c2724039827a00141e1806f0072041618d81590137055c0b483a2803b007407f403985660a941368005006600dc09384f8806f099425c4005827a00140ac81dd0ac200e401b81250a5100e609e800503ba026c2b04037806604f42b08325060a064c00ec2ef0601001609e856105660a94136802300660c9412780370b6e00140f18547082e00dc01c400580660fbc177801d0a6e001401cc1250b4900de1278325006600dc0c381e2806f00e415982a504da00dc2a781170aa500de0118033020a059429f8037000a148c147819282cb008c20b4105882e151201cc24f064a0acc152826d006605c401c81e307e2102c0cb826504d216ec295838b049a058c0b281050b360bc40a3419784fa0ab40fa82b3050e00cc25a4039855a07d415982a504da093c0b88287004600cc0cb84170a9200e42a24197849e05c409e83bc82e30c9401981710126065c0f181250a81065e1928033030f0fcc1ff8346813704942cd40058046055405e80050135051e0158620827b0c4407780330356068409e8349062200cc1e283c301c610dc17f413d879604fc245403984ca09ec25a4033807200cc2ac820909ad03be1988644807b0adc152822f006a08b201cc033004600e406f81fd007a095c2e0403d806600e40fe802301be00f41018560807b095c2d9403980aa051c01c82ad002200cc1e282b70786038c077803d0b820c4409e82fe807b051c019803d0b06045c0c340ef840e03ba0c3c033054a0acc12b825f01d607740cb40ef828e00e41568033056e03bc2b0813d86620922077c1a10356051c01c803d027a00441e283c301c60bfc077818708c900ce10981530065037611980dc8427086411982130b660376071831d0372162c07583d503fa037410a85da81bb055c06e421585660e5c20a815501bb04542d140338426139411984f1042a13b4014c0dd063a06ac0cc8033005204da146c11309b9084e138821304fd0a0e2d081170b0d09fe0a984d684e31584119c0e3062208ca0dcc3c50786079c0dc4233878a0f0c0f3823283d708940f5426384c6139410485aa84c7080410884e884bf081c2ce425d875e0a1a12bc207041e16aa129c3c50786038c0f2831d05fd093e18283030b6d093613d832d074d08c60d18230817307341e4403b84361022010c27304b6008413682a10c99008601d80210171091e08d860e8213042430686150216179a0fcc5ed040217ba0f7c251049e12ba0e8c1a50491036e15f80da83170ddc0e840ab81560fa20aec18b02b906e61a182fe8257024c143407580ea178403e860482430bfc095812081db06e409a80ed026d07b615682b70485020612f808080df01bc09181270b4506c618b8368829707e403c40818296020203ac07500ee17a2054c0a9017d054e01f81478046014203dc023034901e603d860300f217a203dc07b00fa177a096c39b03d902de0c180568143051c041812d0142042c05b412d828e06c4041809d03de054a050c1c5014204b404e4091858e02420e1c023009d031e0da81c6816f070c16680a1016e031a120c3a904c20a1a0bbc33f072103f60a3817701f908ee1d883ba81d30e4c13180e8810b02640428606846f06d40ed4233866a0bfa118c16f027908a61cd825c844f02ac16b838c83ff0c341d140a78382029a0fec02d08bd07be1f083dc801b12740ba8492800b0014006804e83db0e7c17f41d38026001c030410d821a18620bcc2cd038a031a0b9c1790c11059e07380e5027d03ee0c280fa825b074c0b340fb828204b407d8016816f0f741eb80b682d30acc152826e80b3016400083ec821b043430a412186be05cc17f406f89c2049427840038072013c001806e8213042409081150c1504262f281090bc5041601e838e81fb02840b4409d859a0272023c341020a03f4023828c82bb0e8404a815c83a304bc0b941bb88060d5a0d2c03900a10616035828281db03b41f64181834606540d481508203040407f4173843a07f20afc13f0086050a0a8c1bb08ba06ba021c043071d029e05382cb018d04c604a827282070dbc1b882fe80830844020408d86420232048c25b012103160d880c4803b00740f640cb85a2032a07fc01d0611037e18880f881bb00b418c40db85aa0b9a067c2d303a20f22066c2c104ae0b8a065c2c104a60b8a051c2cb0146031a043c2c504360baa022c045019501260088640808302d416e4033844e0f5200cc033019a012401a801901be010c0204049824e021a020c0cd0066049c03a851e806701041998411020600d400c803309aa) (ReplayFast.packedGroup 6 0x3c00485fb02120ee42b98272801f02040c78108800f01b41ba825b05ae0054007800701ca059c02781410322067c0d080870026014404880ad071a0a2411e8281058e01f2048c2f5000e003c02881f1012201f60e980788027021c07380e304b60b5c11a82bb058e074c099807d0025005e01e80a9002d023e16380390c59023613b812a81170e841dd404f839e013a008c1b3002101be0cd8230807f067401f400583320012027c167009d012e025806e8113070407e403f835600fa02fc1cd0289004e07180070026017c2ff80e50c02003c08580510bbd01f620e805b084501ee16981d480a701ec0728007001e041c08d811d0bca18540c6805280f7038c0728007001e182c08885e30c96014a03bc019035d01860bd80a08017183408386148003002c0008060803b00741ea815c80e70b4c05c4071875a033a004c0090c5d01be004812080cf0024096404f801203ea025c009020501260048184808300240a8403f8012060201ec009011100e6004808a806f002417f40178012005a01ac0350bd6044430b4035824e044c2f24033839218ca018c1cb046d00be0e280a2805b0fdc08d810c800b06ac0028134803b0e84098401183960762004c43700120044028801d042208240f281e7005a088c13180110012044408e862501aa188a016c20904320844314401d803a10f421981e703ca0a4c14e843b083602ac0c6842f03f205d421680290855007601682010412079410385f505e60be41a68255003900b600e825503ca079c17c82f3005a17c4107834d0bf100b60f281e705f20bcc10c8211069a18a200ec01d03ce079401685f1040a17ca016c20b040217da00ec211003900a60d98446804f06cc0ed401d83ce079410b82090c4d006e0db8646800b006c2ae80290009006e002825300360cfc125801c8037006c013802d068a00141fa81fc804f001418e81f3004d00b60138271000a07f401680eb0036092c15b82ad0062025401740318332069c1d0815a8037001407583d5004e0c7415981dd003500be3088052804f001401780270062037400282530b820cdc08885828063049c013c005005e0c7407184e90466009a017c1f504960f1400281e507860c7401c800504a600bc03e81f504960104278402f824e0a32013c4f103720a3200ec33903d9006e0a38414800b001403e801a800b006c125803d000a00cc071801d062208cc2d580270b86087c0f683c507860cc421a82fe804f001411985ab0622006c125803d00660f141e183c101c600d401885110b8a08842e5843505fe0ccc03885c8803b00142ac801d005e00dc2b281e7078a0f0c071831703720bfc19d8026806f038c01b85b5062e06e40898580806f00cc190801b060a0d1c1fe82ef041a038c2b28035062e06e4037402f803a079c00d824b007a00cc1e281ab0786068407185d90b6600d418b851903720bfc110833b027e121200ec1530039009e0898592803b007400d84f109ee0a3409d807709a1007600d815309ca087c1b58355049600f40198383095d006e002801b005e007401b80270b8100de188823309d203bc01b85c4803b00bc00d801d000a00cc1e283c3054a0acc07180490b5617040f083070622012c315803f0a5e09d42e380ff04d60f9c027843905fd013e18f833106660cdc2e285c90b060d3c1c580e107f1012e00281230b390126119802f0ac100fe1e18104806f008c1b582b7055a0742017c02f024e09fa017c0050ab100760028033003a16ac2e18317006e170401f84e9004603e40a781250b3a07740aa85c7005e14ba01fc037024e170201bc317070200dc27481110796160a01bc03303560684011857101de04fc244401d81c608cc00e85d9062e06e42c58111004f054c278401d8356068400e81130a9d007604b811e8037001407185bd0466173c00d85d1062e06e408985868037006c00285bd0466173c01b85d50b5e0c14019801d0b0e09dc025816302da175c1c58323004e174c1a383fb081e0e9c13c814c804f0c14027401d800a16f401b85d5004e16bc02480f1007e0072027c34f011a06ec1fe403f8466173c08c84ed007e02f4027401d8466173c19383050066007429940498466173c19380e1060a07840f38033078a0adc1e181ad055a0a940718177028e0bfc2eb853306760e2c07f80d70ba500de00285bd0466173c1e180e3063605640dc809b0505009e01e8033004e145401b85d10b5e08942584037878a06c2013c0050b7a08cc2e785af0066009c07980f7029e0c6c2ea801b02aa00bc299401b800a16f4119801b0b9d00be18280ff02020bbc1768300803704942d04005806e00bc002803d00660f141e180e3016a006c188833100920bfc004849f01f200c40d58199026e019c10f843480cf0024152807b0276163c08884f3003e023c1f64031878a07a200dc02f0036087c11080310bb200d428c4031816a00bc00d82210125006e00d8005007a00cc257401b816a001400d8067006a1464018807309fd024e00281f5056e0ab41228073827601bc0138113024e069426e406f82261422033c005071100c60fa82b7055a019a00dc0b5005e00140fa8033056e0ab4039806f006217642c58307065e006a018c02f006600c2039c02f00e602d401983170062024c290813b0b15024e0178005007a0a941598111021e))) (q (q (ReplayFast.packedGroup 5 0x40da800306960d241db83b9001a005c0cd81da800700840c68055036a071c00f40018042015c0008021031a06d40ed819f03420b7c12c80870005000600082d700420634011800304b6002c002855b007500161e1800f0009008e1288488800300840c68023000200c40104003805a113a000c2df04b20004001805900f1007e0238034800301d40328001003d00b614c829d0971008e0108649005a00843258023000e00cc01bc29d091500ce00384448047008401682d7018e03240da8037025207241ba80230066057c13b825c806f0084325803705320a74243403788860a5c220402d80ba0084325844f05be09640f78055009a17a2012c1df03fd008e15980e9035d008625684a5003a001c241401d852e129a00cc2a30c39003e1b0835d001d005e1308394802b11dc00a84a9091e06d40c681d6802b12a4225801708c6006422c848f0162132c00a84768033006c24740178396076c0da8476802b18c40148183093601842514013859e0e32006c00d0095003e01b800d80a610c2004c2cf0199001e1ba800b05ae001c004825b0282003413b808d0c9900360a083b1039e0e340a1863900de06540d481ab0031002e12d82d703f60972004c06b00d2001c004803d05ae002c1d8800f001a005c01e80c30046009405f8285005a0ecc010400d876a0edc13984190069002e0358069000e002401e802b06ea096c16b838d050e089c0468239008a004c00a800b01760e1c1c283b9029609ca005c01d007207240618153007e002c00682e1048d00fe30d811b0c2500e6009815f0346065400cc12f04520104033834b0779004e0d081ab02bd0026003825b05ae00241d8838d050e07ec01c816b00260f14033823a802700e409c82d700120ec41c6816f02d6096c143823903f6073c0358069000e004c02b8019045600fc03b401984520d2c0218037035e00640c540438696012c04581be807f08ac1de83f506260e6c02581be8073096c00483b100aa0b5c14381fb000e073c1ba813f034604bc0338395007e0d2c01a400986ea0b5c0078009034206ac09f400985ae003c003825b001208e402a824104ba00d407a834b031600da015c2bf05b500261ba82d7001e0054015800903920524323402b80d601b412d82d707aa00e41c6802b051100e60b0807f04e60e8430f402b83f6001c1d48285007209cc01580490102037c328822a80730e7c1d0804b0c85005616b821b010e0114121401384b60b5c06482c7011e00e4175823f04de0874143825d01a5002603682d7001e01540048161071a17ec1db810880130b5c004800f84b609dc12e80428013001c024806900aa) (ReplayFast.packedGroup 4 0xa42454003802e000c24b800b07b20f6c003800f0011001e00380090006125a004c01108c1001e00183d907b60364006805f000e0024250400782fa0ec402f800b00060f641ed849902f2027c0098006801b192c24a81b30312071c052800c801f029c017800e802f192c224400380061302007c4a100e2130a003c2cf03060ec414582ab00320ad40074003802a115c00b80070972192c224814f030605ec001400787b20f8c1ed800b0c961284224800701b6006c2308009813a130a003c64b0892005422b8083029e002c25c8099052212f400484b10c96112400a845700be130c04e805b000e118200dc0db00e601ec1d2808908b5005e015800a802b0b0c005400f877600941df400d82fa12840578172800f00c403185fc800b001c00281c9046e0032001c0b301a20212000c0010005003600084788017000425f400780021242002c4ab0003001400084ac800b0004252800500390006325800b000100160028007001a002c0028007800e0052005c64b00150016007800508d1003e149848a801b0a4c252400b852a0a4c2244003889a0ba42274001802a002c0368003000210fa001c003001602c4010800b0002006c05b81c9004e11ec22a846d00c211ba005c03708890016000801480070a7423040018042193c01080570042)) (q (ReplayFast.packedGroup 1 0x340028003098d00160de8004801b0b44002400b831a0026256800785d20012001c29b094a001c24b80170006005422b800b018a0af406584b0800f) (ReplayFast.packedGroup 0 0x12015c00580070002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11079 : (runProg 5 (evenMask 217) (s11079,get4 s11079 0) p11079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  intro h8 h16 h20 h24 h44 h62 h72 h80 h84 h100 h103 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u23 := (R u24 (R u20 (R u8 Z1207 8) 20) 24)
  have u22 := (R u24 (R u20 (R u8 Z1213 8) 20) 24)
  have u32 := (R u24 (R u20 (R u8 Z1218 8) 20) 24)
  have u56 := (R u24 (R u20 (R u8 Z1220 8) 20) 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s11079 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u44 Z1820 44),Z3810,(R (R Z6933 u16 16) u80 80)⟩,⟨Z455,Z2229,(R (R Z5537 u23 23) u32 32),Z455⟩,⟨(R Z985 u84 84),(R u49 Z2523 49),Z6034,(R Z985 u84 84)⟩,⟨(R u124 Z1443 124),Z2878,Z6412,(R u124 Z1443 124)⟩⟩,⟨⟨(R u65 Z63 65),Z1937,(R (R Z4316 u22 22) u23 23),Z7516⟩,⟨Z518,(R u109 Z2313 109),(R (R (R Z5670 u62 62) u100 100) u126 126),Z518⟩,⟨(R u20 Z1003 20),(R u49 Z2576 49),Z6148,(R u20 Z1003 20)⟩,⟨(R u93 Z1492 93),(R u124 Z2988 124),Z6504,(R u93 Z1492 93)⟩⟩,⟨⟨(R u65 Z125 65),(R u103 Z2022 103),(R (R Z4969 u23 23) u100 100),(R u65 Z125 65)⟩,⟨(R Z615 u108 108),(R u109 Z2357 109),(R (R (R (R Z5784 u56 56) u62 62) u100 100) u126 126),(R Z615 u108 108)⟩,⟨(R Z1197 u88 88),(R u113 Z2616 113),Z6252,(R Z1197 u88 88)⟩,⟨(R u29 Z1565 29),(R u109 (R u93 Z3147 93) 109),Z6580,(R u29 Z1565 29)⟩⟩,⟨⟨(R Z295 u72 72),(R u109 Z2121 109),(R (R (R Z5275 u62 62) u100 100) u126 126),(R Z295 u72 72)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u44 Z2452 44),Z5988,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1359,Z2779,(R (R Z6328 u16 16) u80 80),Z1359⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3566,(R (R Z6733 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u44 Z1827 44),Z3818,(R (R Z7296 u16 16) u80 80)⟩,⟨Z489,(R Z2237 u108 108),(R (R (R Z5547 u23 23) u56 56) u100 100),Z489⟩,⟨(R u20 Z991 20),(R u49 Z2530 49),Z6052,(R u20 Z991 20)⟩,⟨(R u124 Z1452 124),(R (R Z2892 u88 88) u128 128),Z6426,(R u124 Z1452 124)⟩⟩,⟨⟨(R u65 Z68 65),Z1963,(R (R Z4378 u23 23) u32 32),Z7735⟩,⟨Z542,(R u109 Z2318 109),(R (R (R Z5741 u32 32) u62 62) u126 126),Z542⟩,⟨(R u93 Z1070 93),(R u49 Z2586 49),Z6192,(R u93 Z1070 93)⟩,⟨(R u93 Z1496 93),(R u124 Z3028 124),Z6534,(R u93 Z1496 93)⟩⟩,⟨⟨(R u65 Z129 65),(R u103 Z2029 103),(R (R (R Z5019 u62 62) u100 100) u126 126),(R u65 Z129 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R u109 Z2364 109),Z5856,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1281 93),(R u124 Z2659 124),Z6288,(R u93 Z1281 93)⟩,⟨(R u93 Z1581 93),(R Z3260 u128 128),Z6596,(R u93 Z1581 93)⟩⟩,⟨⟨(R u103 Z342 103),(R u44 Z2152 44),(R (R (R (R Z5429 u22 22) u23 23) u62 62) u126 126),(R u103 Z342 103)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z2486 u80 80) u108 108) u128 128),Z5996,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1383,(R Z2785 u126 126),(R (R Z6342 u16 16) u80 80),Z1383⟩,⟨Z1712,Z3633,(R (R Z6785 u16 16) u80 80),Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u44 Z1833 44),Z3855,(R (R Z7405 u16 16) u80 80)⟩,⟨Z498,(R u44 Z2246 44),(R (R (R Z5579 u23 23) u62 62) u126 126),Z498⟩,⟨(R u24 (R u20 Z995 20) 24),(R u113 Z2552 113),Z6068,(R u24 (R u20 Z995 20) 24)⟩,⟨(R u93 Z1484 93),(R u113 Z2933 113),Z6434,(R u93 Z1484 93)⟩⟩,⟨⟨(R u1 Z101 1),Z1974,(R (R (R Z4546 u32 32) u62 62) u126 126),(R u1 Z101 1)⟩,⟨Z563,(R u109 Z2322 109),(R (R (R Z5759 u62 62) u100 100) u126 126),Z563⟩,⟨Z1140,(R u113 Z2602 113),Z6202,Z1140⟩,⟨(R u29 Z1506 29),(R u124 Z3035 124),Z6546,(R u29 Z1506 29)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R u8 Z2048 8),(R Z5093 u22 22),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z671,(R u109 (R u103 Z2410 103) 109),Z5960,Z671⟩,⟨Z1327,(R u113 Z2708 113),(R (R Z6306 u16 16) u80 80),Z1327⟩,⟨(R u93 Z1592 93),Z3324,Z6612,(R u93 Z1592 93)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z2185 u108 108),(R (R Z5464 u22 22) u100 100),(R u24 (R u8 Z356 8) 24)⟩,⟨Z928,(R u113 Z2506 113),Z6008,Z928⟩,⟨Z1406,(R u103 Z2819 103),Z6366,Z1406⟩,⟨(R Z1761 u100 100),Z3647,Z6839,(R Z1761 u100 100)⟩⟩⟩,⟨⟨⟨Z35,(R u44 Z1838 44),Z3881,(R (R Z7438 u16 16) u80 80)⟩,⟨Z508,(R u44 Z2255 44),(R Z5616 u100 100),Z508⟩,⟨(R u20 Z999 20),(R u113 Z2556 113),Z6080,(R u20 Z999 20)⟩,⟨(R u93 Z1488 93),(R Z2970 u60 60),Z6494,(R u93 Z1488 93)⟩⟩,⟨⟨(R u65 Z115 65),(R u103 Z2010 103),(R (R Z4668 u62 62) u126 126),(R u65 Z115 65)⟩,⟨Z593,(R u109 Z2326 109),(R (R (R Z5772 u62 62) u100 100) u126 126),Z593⟩,⟨Z1186,(R u113 Z2612 113),Z6226,Z1186⟩,⟨(R u93 Z1531 93),(R u124 Z3093 124),Z6562,(R u93 Z1531 93)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z2082 u72 72) u100 100),(R (R Z5181 u62 62) u126 126),(R u65 Z221 65)⟩,⟨Z724,(R u109 Z2420 109),Z5974,Z724⟩,⟨Z1353,(R (R Z2757 u22 22) u56 56),(R (R Z6316 u16 16) u80 80),Z1353⟩,⟨(R (R Z1655 u80 80) u128 128),Z3451,Z6656,(R (R Z1655 u80 80) u128 128)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z2189,(R (R (R Z5501 u22 22) u62 62) u126 126),(R u24 (R u8 Z365 8) 24)⟩,⟨(R Z933 u84 84),(R u113 Z2513 113),Z6020,(R Z933 u84 84)⟩,⟨(R u20 Z1421 20),(R u103 Z2833 103),Z6394,(R u20 Z1421 20)⟩,⟨Z1789,Z3765,Z6850,Z1789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1821,Z3811,(R (R Z6938 u16 16) u80 80)⟩,⟨Z471,Z2232,(R (R (R (R Z5540 u23 23) u32 32) u62 62) u126 126),Z471⟩,⟨(R Z986 u84 84),(R u49 Z2524 49),(R (R Z6042 u16 16) u80 80),(R Z986 u84 84)⟩,⟨(R u124 Z1446 124),(R Z2889 u88 88),Z6416,(R u124 Z1446 124)⟩⟩,⟨⟨(R u65 Z64 65),Z1940,(R Z4334 u22 22),Z7522⟩,⟨Z519,(R u109 Z2314 109),(R (R Z5696 u62 62) u126 126),Z519⟩,⟨(R u24 (R u20 Z1006 20) 24),(R u49 Z2577 49),Z6172,(R u24 (R u20 Z1006 20) 24)⟩,⟨(R u93 Z1493 93),(R Z2997 u126 126),Z6512,(R u93 Z1493 93)⟩⟩,⟨⟨(R u65 Z126 65),(R u103 Z2024 103),(R Z4972 u23 23),(R u65 Z126 65)⟩,⟨(R (R Z617 u80 80) u108 108),(R u109 Z2359 109),(R (R (R Z5788 u62 62) u100 100) u126 126),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1198 u88 88),(R u113 Z2617 113),Z6254,(R Z1198 u88 88)⟩,⟨(R u29 Z1566 29),(R u109 (R u93 Z3150 93) 109),Z6584,(R u29 Z1566 29)⟩⟩,⟨⟨(R Z297 u72 72),(R u109 Z2122 109),(R (R Z5301 u62 62) u126 126),(R Z297 u72 72)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z2482 u108 108) u128 128),Z5990,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1360,(R Z2781 u126 126),(R (R Z6330 u16 16) u80 80),Z1360⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3572,(R (R Z6779 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u44 Z1829 44),Z3823,(R (R Z7398 u16 16) u80 80)⟩,⟨Z492,(R Z2238 u108 108),(R (R (R (R Z5549 u23 23) u62 62) u100 100) u126 126),Z492⟩,⟨(R u20 Z992 20),(R u113 Z2549 113),Z6058,(R u20 Z992 20)⟩,⟨(R u124 Z1455 124),(R u49 Z2895 49),Z6428,(R u124 Z1455 124)⟩⟩,⟨⟨(R u65 Z69 65),Z1969,(R (R (R Z4416 u23 23) u62 62) u126 126),(R u65 Z69 65)⟩,⟨Z548,(R u109 Z2319 109),(R (R (R Z5745 u32 32) u62 62) u126 126),Z548⟩,⟨(R u93 Z1077 93),(R u49 Z2587 49),Z6196,(R u93 Z1077 93)⟩,⟨(R u93 Z1497 93),(R u124 Z3031 124),Z6536,(R u93 Z1497 93)⟩⟩,⟨⟨(R u65 Z130 65),Z2030,(R (R Z5045 u62 62) u126 126),(R u65 Z130 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u45 Z2395 45),(R (R Z5862 u62 62) u126 126),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1286 93),(R u124 Z2665 124),(R (R Z6294 u16 16) u80 80),(R u93 Z1286 93)⟩,⟨(R u93 Z1582 93),(R Z3261 u128 128),(R Z6600 u128 128),(R u93 Z1582 93)⟩⟩,⟨⟨(R u103 Z345 103),Z2156,(R Z5436 u22 22),(R u103 Z345 103)⟩,⟨(R Z908 u22 22),(R (R (R Z2487 u80 80) u108 108) u128 128),Z5998,(R Z908 u22 22)⟩,⟨Z1394,Z2787,Z6350,Z1394⟩,⟨Z1735,Z3639,(R (R Z6787 u16 16) u80 80),Z1735⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1834,Z3861,(R (R (R Z7410 u16 16) u80 80) u128 128)⟩,⟨Z500,(R u44 Z2247 44),(R Z5603 u32 32),Z500⟩,⟨(R u24 (R u20 Z996 20) 24),(R u113 Z2553 113),Z6070,(R u24 (R u20 Z996 20) 24)⟩,⟨(R u93 Z1485 93),(R u113 Z2939 113),Z6436,(R u93 Z1485 93)⟩⟩,⟨⟨(R u1 Z102 1),Z1975,(R (R (R Z4548 u32 32) u62 62) u126 126),(R u1 Z102 1)⟩,⟨Z565,(R u109 Z2323 109),(R Z5760 u100 100),Z565⟩,⟨(R Z1142 u88 88),(R u113 Z2603 113),Z6204,(R Z1142 u88 88)⟩,⟨(R u93 Z1527 93),(R u124 Z3080 124),Z6548,(R u93 Z1527 93)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R u103 Z2058 103),(R Z5096 u22 22),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z694 u16 16),(R u109 Z2411 109),Z5966,(R Z694 u16 16)⟩,⟨Z1328,Z2731,(R (R Z6308 u16 16) u80 80),Z1328⟩,⟨(R u93 Z1593 93),Z3326,Z6616,(R u93 Z1593 93)⟩⟩,⟨⟨(R u8 Z357 8),(R Z2186 u108 108),(R Z5474 u22 22),(R u8 Z357 8)⟩,⟨(R Z930 u84 84),(R u113 Z2509 113),Z6012,(R Z930 u84 84)⟩,⟨Z1409,Z2822,Z6368,Z1409⟩,⟨(R Z1762 u100 100),Z3649,Z6840,(R Z1762 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u109 (R u103 Z1899 103) 109),(R (R Z4116 u62 62) u126 126),(R (R (R Z7443 u16 16) u80 80) u128 128)⟩,⟨Z509,(R u44 Z2257 44),(R (R Z5641 u62 62) u126 126),Z509⟩,⟨(R u24 (R u20 Z1000 20) 24),(R u113 Z2557 113),Z6090,(R u24 (R u20 Z1000 20) 24)⟩,⟨(R u93 Z1489 93),(R u124 Z2975 124),Z6496,(R u93 Z1489 93)⟩⟩,⟨⟨(R u65 Z116 65),(R u103 Z2013 103),(R (R Z4688 u62 62) u126 126),(R u65 Z116 65)⟩,⟨Z599,(R u109 Z2328 109),(R Z5774 u100 100),Z599⟩,⟨Z1193,(R u113 Z2613 113),(R (R Z6234 u16 16) u80 80),Z1193⟩,⟨(R u93 Z1532 93),(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6564,(R u93 Z1532 93)⟩⟩,⟨⟨(R u8 Z262 8),(R u109 Z2110 109),(R (R Z5225 u23 23) u100 100),(R u8 Z262 8)⟩,⟨(R Z747 u16 16),(R u109 (R u103 Z2422 103) 109),Z5978,(R Z747 u16 16)⟩,⟨Z1356,Z2764,(R (R Z6318 u16 16) u80 80),Z1356⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z3460,Z6664,(R (R (R Z1656 u80 80) u88 88) u128 128)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R u44 Z2197 44),(R (R (R Z5508 u22 22) u62 62) u126 126),(R u24 (R u8 Z369 8) 24)⟩,⟨Z979,(R u113 Z2514 113),Z6022,Z979⟩,⟨(R u20 Z1427 20),Z2867,(R Z6398 u128 128),(R u20 Z1427 20)⟩,⟨(R u103 Z1808 103),Z3793,(R (R Z6886 u16 16) u80 80),(R u103 Z1808 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u44 Z1823 44),Z3816,(R (R Z7074 u16 16) u80 80)⟩,⟨Z472,Z2235,(R (R Z5542 u23 23) u100 100),Z472⟩,⟨Z988,(R u49 Z2525 49),Z6046,Z988⟩,⟨(R u124 Z1449 124),(R (R Z2890 u88 88) u128 128),Z6418,(R u124 Z1449 124)⟩⟩,⟨⟨(R u65 Z65 65),Z1943,(R Z4336 u22 22),Z7588⟩,⟨Z522,(R u109 Z2316 109),(R (R (R (R Z5715 u32 32) u62 62) u100 100) u126 126),Z522⟩,⟨(R u24 (R u20 Z1007 20) 24),(R u49 Z2578 49),(R (R Z6174 u16 16) u80 80),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R u93 Z1494 93),Z2999,Z6524,(R u93 Z1494 93)⟩⟩,⟨⟨(R u65 Z127 65),(R u103 Z2025 103),(R (R (R Z4977 u23 23) u62 62) u126 126),(R u65 Z127 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u109 Z2360 109),(R (R Z5800 u62 62) u126 126),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1199 u88 88),Z2628,Z6256,(R Z1199 u88 88)⟩,⟨(R u29 Z1569 29),(R u109 (R u93 Z3151 93) 109),Z6588,(R u29 Z1569 29)⟩⟩,⟨⟨(R Z299 u72 72),(R u44 Z2150 44),(R (R (R Z5420 u22 22) u23 23) u32 32),(R Z299 u72 72)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z2483 u80 80) u108 108),Z5992,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1370,(R Z2782 u126 126),(R (R Z6332 u16 16) u80 80),Z1370⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3575,(R (R Z6780 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1830,Z3848,(R (R Z7400 u16 16) u80 80)⟩,⟨Z495,(R Z2239 u108 108),(R (R Z5550 u23 23) u100 100),Z495⟩,⟨(R u20 Z993 20),(R u113 Z2550 113),Z6062,(R u20 Z993 20)⟩,⟨(R u124 Z1458 124),(R u113 Z2921 113),Z6430,(R u124 Z1458 124)⟩⟩,⟨⟨(R u65 Z71 65),Z1971,(R (R Z4464 u62 62) u126 126),(R u65 Z71 65)⟩,⟨Z559,(R u109 Z2320 109),(R (R (R (R Z5748 u32 32) u56 56) u62 62) u126 126),Z559⟩,⟨(R u93 Z1082 93),(R u49 Z2589 49),Z6198,(R u93 Z1082 93)⟩,⟨(R u93 Z1498 93),(R u124 Z3032 124),Z6538,(R u93 Z1498 93)⟩⟩,⟨⟨(R u20 (R u8 Z158 8) 20),Z2041,(R (R Z5049 u62 62) u126 126),(R u20 (R u8 Z158 8) 20)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u45 Z2398 45),Z5954,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1304,(R (R Z2677 u84 84) u100 100),(R (R Z6298 u16 16) u80 80),Z1304⟩,⟨(R u93 Z1583 93),Z3263,Z6606,(R u93 Z1583 93)⟩⟩,⟨⟨(R u103 Z346 103),(R Z2183 u108 108),(R (R (R Z5441 u22 22) u62 62) u126 126),(R u103 Z346 103)⟩,⟨Z926,(R u49 Z2496 49),Z6000,Z926⟩,⟨Z1395,(R (R (R Z2810 u23 23) u39 39) u56 56),Z6358,Z1395⟩,⟨Z1736,Z3642,Z6829,Z1736⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u44 Z1835 44),Z3866,(R (R Z7412 u16 16) u80 80)⟩,⟨Z501,(R u44 Z2249 44),(R Z5611 u100 100),Z501⟩,⟨(R u20 Z997 20),(R u113 Z2554 113),Z6072,(R u20 Z997 20)⟩,⟨(R u93 Z1486 93),Z2942,Z6442,(R u93 Z1486 93)⟩⟩,⟨⟨(R u1 Z103 1),(R u103 Z2007 103),(R Z4556 u100 100),(R u1 Z103 1)⟩,⟨(R u44 Z580 44),(R u109 Z2324 109),(R Z5768 u100 100),(R u44 Z580 44)⟩,⟨(R Z1143 u88 88),(R u113 Z2604 113),Z6212,(R Z1143 u88 88)⟩,⟨(R u93 Z1528 93),(R u124 Z3082 124),Z6552,(R u93 Z1528 93)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),(R u103 Z2064 103),(R (R (R Z5100 u22 22) u62 62) u126 126),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨(R Z720 u80 80),(R u109 Z2412 109),(R (R Z5970 u16 16) u80 80),(R Z720 u80 80)⟩,⟨Z1347,Z2734,(R (R Z6310 u16 16) u80 80),Z1347⟩,⟨(R u93 Z1594 93),Z3328,Z6620,(R u93 Z1594 93)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z2187,(R Z5475 u22 22),(R u24 (R u8 Z359 8) 24)⟩,⟨(R Z931 u84 84),(R u113 Z2510 113),Z6014,(R Z931 u84 84)⟩,⟨(R u20 Z1415 20),(R u103 Z2823 103),Z6378,(R u20 Z1415 20)⟩,⟨Z1765,Z3729,Z6842,Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 (R u103 Z1911 103) 109),(R Z4130 u22 22),Z7490⟩,⟨Z511,(R u44 Z2260 44),(R Z5658 u32 32),Z511⟩,⟨(R u24 (R u20 Z1001 20) 24),(R u113 Z2558 113),Z6132,(R u24 (R u20 Z1001 20) 24)⟩,⟨(R u93 Z1490 93),(R u124 Z2976 124),Z6500,(R u93 Z1490 93)⟩⟩,⟨⟨(R u65 Z117 65),(R u103 Z2016 103),(R (R Z4704 u62 62) u126 126),(R u65 Z117 65)⟩,⟨Z605,(R u45 Z2338 45),(R (R (R Z5777 u62 62) u100 100) u126 126),Z605⟩,⟨(R Z1195 u88 88),(R u113 Z2614 113),Z6238,(R Z1195 u88 88)⟩,⟨(R u93 Z1534 93),(R u124 (R Z3102 u108 108) 124),Z6572,(R u93 Z1534 93)⟩⟩,⟨⟨Z293,(R u109 Z2115 109),(R Z5248 u100 100),Z293⟩,⟨(R Z774 u80 80),(R u109 (R u103 Z2423 103) 109),Z5980,(R Z774 u80 80)⟩,⟨Z1357,Z2770,(R (R Z6320 u16 16) u80 80),Z1357⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z3463,Z6668,(R (R (R Z1657 u80 80) u88 88) u128 128)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R u44 Z2198 44),(R (R (R Z5532 u23 23) u32 32) u100 100),(R u24 (R u8 Z372 8) 24)⟩,⟨(R Z983 u84 84),(R u113 Z2517 113),(R Z6026 u128 128),(R Z983 u84 84)⟩,⟨Z1440,Z2869,Z6406,Z1440⟩,⟨(R Z1815 u100 100),Z3794,(R (R Z6902 u16 16) u80 80),(R Z1815 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u44 Z1826 44),Z3817,(R (R Z7191 u16 16) u80 80)⟩,⟨Z478,(R Z2236 u108 108),(R (R Z5544 u23 23) u100 100),Z478⟩,⟨(R u24 (R u20 Z990 20) 24),(R u49 Z2528 49),Z6050,(R u24 (R u20 Z990 20) 24)⟩,⟨Z1451,(R (R Z2891 u88 88) u128 128),Z6420,Z1451⟩⟩,⟨⟨(R u65 Z67 65),Z1962,(R (R (R Z4364 u22 22) u62 62) u126 126),Z7733⟩,⟨Z531,(R u109 Z2317 109),(R (R (R Z5736 u32 32) u62 62) u126 126),Z531⟩,⟨(R u24 (R u20 Z1008 20) 24),(R u49 Z2579 49),Z6190,(R u24 (R u20 Z1008 20) 24)⟩,⟨(R u93 Z1495 93),(R Z3023 u60 60),Z6526,(R u93 Z1495 93)⟩⟩,⟨⟨(R u65 Z128 65),(R u103 Z2027 103),(R Z5014 u100 100),(R u65 Z128 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u109 Z2362 109),(R (R (R Z5848 u56 56) u62 62) u126 126),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1255 29),(R (R Z2649 u56 56) u60 60),Z6284,(R u29 Z1255 29)⟩,⟨(R u93 Z1580 93),Z3216,Z6592,(R u93 Z1580 93)⟩⟩,⟨⟨Z300,(R u44 Z2151 44),(R (R Z5422 u22 22) u23 23),Z300⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z2484 u80 80) u108 108) u128 128),Z5994,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1381,Z2783,(R (R Z6334 u16 16) u80 80),Z1381⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3632,(R (R Z6782 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u44 Z1832 44),Z3850,(R (R Z7403 u16 16) u80 80)⟩,⟨Z497,(R Z2240 u108 108),(R (R (R Z5575 u23 23) u62 62) u126 126),Z497⟩,⟨(R u24 (R u20 Z994 20) 24),(R u113 Z2551 113),Z6066,(R u24 (R u20 Z994 20) 24)⟩,⟨(R Z1460 u84 84),(R u113 Z2927 113),Z6432,(R Z1460 u84 84)⟩⟩,⟨⟨(R u1 Z92 1),Z1972,(R (R Z4508 u62 62) u126 126),(R u1 Z92 1)⟩,⟨Z561,(R u109 Z2321 109),(R (R Z5757 u56 56) u100 100),Z561⟩,⟨(R u93 Z1083 93),(R u49 Z2591 49),Z6200,(R u93 Z1083 93)⟩,⟨(R u93 Z1499 93),(R u124 Z3033 124),Z6540,(R u93 Z1499 93)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R u8 Z2045 8),(R (R (R Z5052 u56 56) u62 62) u126 126),(R (R Z188 u72 72) u84 84)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u109 Z2409 109),Z5958,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1307,(R u49 Z2682 49),(R (R Z6300 u16 16) u80 80),Z1307⟩,⟨(R u93 Z1590 93),Z3318,Z6608,(R u93 Z1590 93)⟩⟩,⟨⟨(R Z347 u72 72),(R Z2184 u108 108),(R (R (R Z5452 u22 22) u62 62) u126 126),(R Z347 u72 72)⟩,⟨Z927,(R u49 Z2505 49),Z6006,Z927⟩,⟨Z1400,(R u103 Z2816 103),Z6362,Z1400⟩,⟨Z1737,Z3644,Z6830,Z1737⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u44 Z1836 44),Z3868,(R (R Z7417 u16 16) u80 80)⟩,⟨Z503,(R u44 Z2253 44),(R (R (R Z5615 u62 62) u100 100) u126 126),Z503⟩,⟨(R u20 Z998 20),(R u113 Z2555 113),Z6078,(R u20 Z998 20)⟩,⟨(R u93 Z1487 93),Z2946,(R Z6446 u128 128),(R u93 Z1487 93)⟩⟩,⟨⟨(R u1 Z104 1),(R u103 Z2009 103),(R (R (R Z4584 u62 62) u100 100) u126 126),(R u1 Z104 1)⟩,⟨(R Z586 u16 16),(R u109 Z2325 109),(R (R Z5770 u56 56) u100 100),(R Z586 u16 16)⟩,⟨(R Z1145 u88 88),(R u113 Z2605 113),Z6224,(R Z1145 u88 88)⟩,⟨(R u93 Z1529 93),(R u124 Z3087 124),Z6560,(R u93 Z1529 93)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z2070,(R (R (R Z5155 u62 62) u100 100) u126 126),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨(R Z721 u80 80),(R u109 (R u103 Z2419 103) 109),(R (R Z5972 u16 16) u80 80),(R Z721 u80 80)⟩,⟨Z1348,(R (R (R Z2756 u22 22) u56 56) u62 62),(R (R Z6314 u16 16) u80 80),Z1348⟩,⟨(R (R Z1653 u80 80) u88 88),Z3434,Z6624,(R (R Z1653 u80 80) u88 88)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z2188 u108 108),(R (R (R Z5497 u22 22) u62 62) u126 126),(R u24 (R u8 Z363 8) 24)⟩,⟨(R Z932 u84 84),(R u113 Z2511 113),Z6016,(R Z932 u84 84)⟩,⟨Z1416,(R u103 Z2829 103),Z6382,Z1416⟩,⟨(R Z1788 u39 39),Z3756,Z6848,(R Z1788 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1936,(R (R Z4314 u22 22) u23 23),Z7495⟩,⟨Z512,(R (R u44 Z2266 44) u60 60),(R Z5666 u100 100),Z512⟩,⟨(R u24 (R u20 Z1002 20) 24),Z2575,Z6146,(R u24 (R u20 Z1002 20) 24)⟩,⟨(R u93 Z1491 93),(R u124 Z2986 124),Z6502,(R u93 Z1491 93)⟩⟩,⟨⟨(R u65 Z118 65),(R u103 Z2021 103),(R (R (R Z4964 u22 22) u62 62) u126 126),(R u65 Z118 65)⟩,⟨(R (R Z614 u80 80) u108 108),(R u109 Z2356 109),(R (R (R Z5781 u62 62) u100 100) u126 126),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1196 u88 88),(R u113 Z2615 113),Z6244,(R Z1196 u88 88)⟩,⟨(R Z1552 u126 126),(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6578,(R Z1552 u126 126)⟩⟩,⟨⟨(R Z294 u72 72),(R u109 Z2116 109),(R Z5271 u100 100),(R Z294 u72 72)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2435,Z5986,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1358,Z2773,(R (R Z6326 u16 16) u80 80),Z1358⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z3496,(R (R Z6716 u16 16) u80 80),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),(R u44 Z2199 44),(R (R Z5533 u23 23) u32 32),(R u65 Z434 65)⟩,⟨(R Z984 u84 84),(R u113 Z2521 113),Z6032,(R Z984 u84 84)⟩,⟨Z1442,Z2872,Z6410,Z1442⟩,⟨Z1819,Z3799,(R (R Z6932 u16 16) u80 80),Z1819⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11079 ok11079)
