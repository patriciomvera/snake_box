import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s25259 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008901984982138926) (lf 155653) (lf 155653)) (node (lf 3020251147) (lf 12080971828) (lf 3020251147) (lf 3020251147)) (node (lf 7852433429) (lf 85222083821588) (lf 7852433429) (lf 7852433429)) (lf 140204310323383)) (node (node (lf 2885804043) (lf 864776900026302492) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412501) (lf 138550008840236) (lf 64324987412501) (lf 64324987412501)) (node (lf 16980353237) (lf 130852286480452) (lf 16980353237) (lf 16980353237)) (lf 9482770506747171569856)) (node (node (lf 29139004465157) (lf 954875280852942924) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362575901) (lf 136351656640566) (lf 4362575901) (lf 4362575901)) (node (lf 15906676901) (lf 6125057700878335901710) (lf 15906676901) (lf 15906676901)) (lf 3277113)) (node (node (lf 1581215) (lf 9371954881531346681884) (lf 1581215) (lf 1581215)) (node (lf 5436399625) (lf 698136016694919176) (lf 5436399625) (lf 5436399625)) (node (lf 139654017630382) (lf 1153035867104346182) (lf 139654017630382) (lf 139654017630382)) (lf 107214061830190))) (node (node (node (lf 7158066364012550996100) (lf 954870335600754742) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315234829) (lf 138549740404814) (lf 7315234829) (lf 7315234829)) (node (lf 135804653068487) (lf 1130531059885998102) (lf 135804653068487) (lf 135804653068487)) (lf 8121032761)) (node (node (lf 95117487743109) (lf 94569275457580) (lf 95117487743109) (lf 95117487743109)) (node (lf 1098981675319459988) (lf 918829986730311726) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101321431) (lf 140750777180230) (lf 15101321431) (lf 15101321431)) (lf 3211529)) (node (node (lf 117110136283269) (lf 15033565280) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980091037) (lf 117660629778496) (lf 16980091037) (lf 16980091037)) (node (lf 16040911015) (lf 747687701855387684) (lf 16040911015) (lf 16040911015)) (lf 3359055)) (node (node (lf 1466531) (lf 9150359766565317345310) (lf 1466531) (lf 1466531)) (node (lf 99740291179273090748661770) (lf 1130533257969762312) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 68727329300533) (lf 878297595318222876))) (node (node (node (lf 11074183301) (lf 963886881576763476) (lf 11074183301) (lf 11074183301)) (node (lf 3154436111) (lf 1144052855092527228) (lf 3154436111) (lf 3154436111)) (node (lf 991329) (lf 1130537657895387172) (lf 991329) (lf 991329)) (lf 2056427)) (node (node (lf 43432789794827) (lf 94567664304172) (lf 43432789794827) (lf 43432789794827)) (node (lf 1107989974220161174) (lf 139649654702126) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 843877) (lf 140754334580840) (lf 843877) (lf 843877)) (lf 3473693)) (node (node (lf 118209782145171) (lf 1116985077034582044) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292335) (lf 138552156323916) (lf 12819292335) (lf 12819292335)) (node (lf 16040960235) (lf 1153035864956862502) (lf 16040960235) (lf 16040960235)) (lf 3342691)) (node (node (lf 6641602578041397330052) (lf 963857187447881758) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1062970472097464460) (lf 1044920335097200652) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 139104664461525) (lf 1144021518340046878))) (node (node (node (lf 13355835527) (lf 15033983072) (lf 13355835527) (lf 13355835527)) (node (lf 20401618988) (lf 864785691690139692) (lf 20401618988) (lf 20401618988)) (node (lf 2056395) (lf 138001997414456) (lf 2056395) (lf 2056395)) (lf 9445881521099734106334)) (node (node (lf 9731956873) (lf 918833289694380084) (lf 9731956873) (lf 9731956873)) (node (lf 1548443) (lf 9371954894725486215220) (lf 1548443) (lf 1548443)) (node (lf 1925315) (lf 936823494653018120) (lf 1925315) (lf 1925315)) (lf 3227943)) (node (node (lf 10478164980977407000588) (lf 7822284264148849655836) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5704884293) (lf 136353669906516) (lf 5704884293) (lf 5704884293)) (node (lf 130307497500845) (lf 1044943972181000260) (lf 130307497500845) (lf 130307497500845)) (lf 3375485)) (node (node (lf 127005875364007) (lf 810742502201393196) (lf 127005875364007) (lf 127005875364007)) (node (lf 123159329734800) (lf 891797947900542990) (lf 123159329734800) (lf 123159329734800)) (lf 69826975162423) (lf 878297596391964716)))) (node (node (node (node (lf 1106053) (lf 13087653934) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 963870387090407478) (lf 11611234443) (lf 11611234443)) (node (lf 1098999269653364884) (lf 1130531059751780372) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9372063017957968363702)) (node (node (lf 13624270987) (lf 10470162460) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 8264952088618760306734) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980353181) (lf 17181139012) (lf 16980353181) (lf 16980353181)) (lf 3162371)) (node (node (lf 10537312403) (lf 1144026465202847820) (lf 10537312403) (lf 10537312403)) (node (lf 8389107765) (lf 7822338327135587500096) (lf 8389107765) (lf 8389107765)) (node (lf 7986864231) (lf 1153030365788028942) (lf 7986864231) (lf 7986864231)) (lf 3522875)) (node (node (lf 1843357) (lf 9298275991627431346204) (lf 1843357) (lf 1843357)) (node (lf 663621) (lf 1130493675550572552) (lf 663621) (lf 663621)) (node (lf 16577896691) (lf 1153049061915164752) (lf 16577896691) (lf 16577896691)) (lf 116557896908867))) (node (node (node (lf 4630585349) (lf 105558351306816) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 14362673238) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108007568553951382) (lf 140754333909014) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141303956283625)) (node (node (lf 95118293049477) (lf 11275468878) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508519) (lf 1008901980485697582) (lf 65424767508519) (lf 65424767508519)) (node (lf 17114587295) (lf 1062963871671484496) (lf 17114587295) (lf 17114587295)) (lf 3195149)) (node (node (lf 47832447049751) (lf 17046831230) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592303) (lf 9371954901322555981888) (lf 4362592303) (lf 4362592303)) (node (lf 1908841) (lf 891802890871013412) (lf 1908841) (lf 1908841)) (lf 3391835)) (node (node (lf 10773132750418740527108) (lf 95668115193886) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1679437) (lf 1107970729612066824) (lf 1679437) (lf 1679437)) (lf 139104933028083) (lf 10469531676))) (node (node (node (lf 2617319431) (lf 14228676692) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 95669054717996) (lf 61026049777679) (lf 61026049777679)) (node (lf 1827037) (lf 1130512369261789222) (lf 1827037) (lf 1827037)) (lf 141304224719085)) (node (node (lf 96216999387271) (lf 1144008873016803372) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737953558581) (lf 7527136372163099492404) (lf 35737953558581) (lf 35737953558581)) (node (lf 942147) (lf 1152999579059339272) (lf 942147) (lf 942147)) (lf 3408159)) (node (node (lf 7896026205551422750854) (lf 7822194192156302082076) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325167) (lf 14362001486) (lf 17114325167) (lf 17114325167)) (node (lf 9224444023324234301610) (lf 108856349327416) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3285391)) (node (node (lf 8412526040113556504708) (lf 1144001175227056158) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 61028331806735) (lf 1071941932861472780) (lf 61028331806735) (lf 61028331806735)) (lf 9298276040563618513108) (lf 98967321215011))) (node (node (node (lf 7305658333200028598407) (lf 1144037461594194016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7717953587) (lf 9150449846254446313516) (lf 7717953587) (lf 7717953587)) (node (lf 6510321741) (lf 138005084799032) (lf 6510321741) (lf 6510321741)) (lf 9408965512754617893054)) (node (node (lf 114908697043081) (lf 100065222443062) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564827) (lf 8265006136212335362102) (lf 1564827) (lf 1564827)) (node (lf 8929278100447367282850) (lf 7674737322161552801800) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244331)) (node (node (lf 14832345229) (lf 9298023790048298139676) (lf 14832345229) (lf 14832345229)) (node (lf 127008023044231) (lf 123159664394326) (lf 127008023044231) (lf 127008023044231)) (node (lf 1067481769849749676) (lf 140750776483908) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3539325)) (node (node (lf 92919941079177) (lf 1008900885806055468) (lf 92919941079177) (lf 92919941079177)) (node (lf 123159329734800) (lf 1130531059349127182) (lf 123159329734800) (lf 123159329734800)) (lf 136905775538391) (lf 107213927071788)))) (node (node (node (node (lf 1597573) (lf 819754092724666420) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 1144014372185554998) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 1130538756333289492) (lf 1761367) (lf 1761367)) (lf 9372058511608756486326)) (node (node (lf 42333143932933) (lf 819742003264143390) (lf 42333143932933) (lf 42333143932933)) (node (lf 99517816152213) (lf 7896026214343152943150) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338127) (lf 1130517868967493702) (lf 6510338127) (lf 6510338127)) (lf 3227907)) (node (node (lf 10537312389) (lf 138548129792078) (lf 10537312389) (lf 10537312389)) (node (lf 12953559221) (lf 9298077853035035983936) (lf 12953559221) (lf 12953559221)) (node (lf 7986798631) (lf 891794094777991188) (lf 7986798631) (lf 7986798631)) (lf 3440961)) (node (node (lf 1008911880251736208) (lf 11275583518) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 565257) (lf 85221278515208) (lf 565257) (lf 565257)) (lf 16309182643) (lf 1335440))) (node (node (node (lf 2483200005) (lf 12886237248) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763674276) (lf 1117015864165466208) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510272597) (lf 137999715696676) (lf 6510272597) (lf 6510272597)) (lf 136905708437736)) (node (node (lf 6346382602072256233604) (lf 1376400) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93694038668630720082395158) (lf 116559910174766) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 141302345490641) (lf 140751447654427) (lf 141302345490641) (lf 141302345490641)) (lf 3277077)) (node (node (lf 14429642899) (lf 86871887822876) (lf 14429642899) (lf 14429642899)) (node (lf 4228309023) (lf 9298276011418640646208) (lf 4228309023) (lf 4228309023)) (node (lf 1117020816129425576) (lf 7674737337554715590692) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3375457)) (node (node (lf 99517413531813) (lf 819741998834958366) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928551661581) (lf 698139315498287116) (lf 59928551661581) (lf 59928551661581)) (lf 139104664576181) (lf 864777994370547742))) (node (node (node (lf 2617434119) (lf 1008923977362178134) (lf 2617434119) (lf 2617434119)) (node (lf 855780147877691534) (lf 98967589650476) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1810587) (lf 1062940781927301158) (lf 1810587) (lf 1810587)) (lf 9445872513899808129212)) (node (node (lf 6420178585566483398790) (lf 95667175931950) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1405189058262908980) (lf 9298023803242437673012) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1990885) (lf 7674584199774221926408) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 10067542152) (lf 9297933718055750565916) (lf 10067542152) (lf 10067542152)) (node (lf 17248559295) (lf 1144037459110920270) (lf 17248559295) (lf 17248559295)) (node (lf 68726792233005) (lf 936857579513495608) (lf 68726792233005) (lf 68726792233005)) (lf 3195253)) (node (node (lf 10847144912192639614982) (lf 9371909846634584522782) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100949364644900102929465358) (lf 698140415144149006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9298262528114529304756) (lf 105564391891008))) (node (node (node (lf 11342520455) (lf 17046683683) (lf 11342520455) (lf 11342520455)) (node (lf 16308936883) (lf 112161729380396) (lf 16308936883) (lf 16308936883)) (node (lf 8389369941) (lf 108862053597252) (lf 8389369941) (lf 8389369941)) (lf 141304358969569)) (node (node (lf 1204243) (lf 1135007171320184886) (lf 1204243) (lf 1204243)) (node (lf 2056371) (lf 112162400469046) (lf 2056371) (lf 2056371)) (node (lf 7315693605) (lf 1153030365385375752) (lf 7315693605) (lf 7315693605)) (lf 3244337)) (node (node (lf 10551960982613777399830) (lf 9150503880653881835548) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1035945575395639430) (lf 139652339056726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826438094895) (lf 1098992666072973380) (lf 69826438094895) (lf 69826438094895)) (lf 3441023)) (node (node (lf 92919873962120) (lf 95668786544686) (lf 92919873962120) (lf 92919873962120)) (node (lf 16309215443) (lf 1130538755930636302) (lf 16309215443) (lf 16309215443)) (lf 140204444672183) (lf 13087637548)))) (node (node (node (node (lf 1597575) (lf 13087703092) (lf 1597575) (lf 1597575)) (node (lf 59926403964941) (lf 1135019267558703180) (lf 59926403964941) (lf 59926403964941)) (node (lf 47834326425623) (lf 85222218039318) (lf 47834326425623) (lf 47834326425623)) (lf 66528440295481)) (node (node (lf 112709673787531) (lf 10604380190) (lf 112709673787531) (lf 112709673787531)) (node (lf 1098981675319574692) (lf 7896071250339426730030) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6376054815) (lf 1071965573368102982) (lf 6376054815) (lf 6376054815)) (lf 3514795)) (node (node (lf 14295408773) (lf 1135023663994601556) (lf 14295408773) (lf 14295408773)) (node (lf 12685058205) (lf 1135012667535769664) (lf 12685058205) (lf 12685058205)) (node (lf 15638257863) (lf 936831191234412566) (lf 15638257863) (lf 15638257863)) (lf 3195205)) (node (node (lf 417827) (lf 7527046288075924013086) (lf 417827) (lf 417827)) (node (lf 7047094281) (lf 936833943771676680) (lf 7047094281) (lf 7047094281)) (lf 68727329415221) (lf 138549405024380))) (node (node (node (lf 10000343173) (lf 13691805772) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 16912810108) (lf 1433647) (lf 1433647)) (node (lf 8120967255) (lf 1130531060825522212) (lf 8120967255) (lf 8120967255)) (lf 1040507)) (node (node (lf 7527046286980775231620) (lf 783720902826508332) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135801968418967) (lf 123156980039726) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101305041) (lf 1130534363923857512) (lf 15101305041) (lf 15101305041)) (lf 3326231)) (node (node (lf 12282159239) (lf 819747501627588636) (lf 12282159239) (lf 12282159239)) (node (lf 8523341855) (lf 9298113888429124780108) (lf 8523341855) (lf 8523341855)) (node (lf 136355080077480) (lf 891803990382641190) (lf 136355080077480) (lf 136355080077480)) (lf 3539297)) (node (node (lf 125906229469349) (lf 105563719991326) (lf 125906229469349) (lf 125906229469349)) (node (lf 1062970472298815690) (lf 85221546852364) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 139104933028021) (lf 13087522846))) (node (node (node (lf 11208302727) (lf 1144031961552699459) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 7822239236948668891180) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1826971) (lf 140754334040102) (lf 1826971) (lf 1826971)) (lf 14093884496544902398014)) (node (node (lf 783713206245908614) (lf 1116988374764159022) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 94905178124558540946620442) (lf 116560312827956) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990887) (lf 891787497708126216) (lf 1990887) (lf 1990887)) (lf 3260709)) (node (node (lf 1302683) (lf 9371756723147742019612) (lf 1302683) (lf 1302683)) (node (lf 680003) (lf 117661971955796) (lf 680003) (lf 680003)) (node (lf 139104127639725) (lf 1071971067906097208) (lf 139104127639725) (lf 139104127639725)) (lf 3342711)) (node (node (lf 100616656707719) (lf 138549069316126) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750412365) (lf 1130494775464869902) (lf 53331750412365) (lf 53331750412365)) (lf 69827109511223) (lf 136350717468792))) (node (node (node (lf 11342585993) (lf 711654512695427100) (lf 11342585993) (lf 11342585993)) (node (lf 8929043885775664726162) (lf 117659287601196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369885) (lf 127553751547972) (lf 8389369885) (lf 8389369885)) (lf 141304224751809)) (node (node (lf 12013723795) (lf 954868683783176256) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150015983770) (lf 117659958689846) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906709733) (lf 1153055654153191432) (lf 15906709733) (lf 15906709733)) (lf 3424565)) (node (node (lf 12819095695) (lf 116558702215196) (lf 12819095695) (lf 12819095695)) (node (lf 7047012421) (lf 138555109113976) (lf 7047012421) (lf 7047012421)) (node (lf 139654017663206) (lf 140753863868484) (lf 139654017663206) (lf 139654017663206)) (lf 11275624592)) (node (node (lf 127554691580040) (lf 1135002774884286510) (lf 127554691580040) (lf 127554691580040)) (node (lf 1744981) (lf 1130493676355878932) (lf 1744981) (lf 1744981)) (lf 140204310421719) (lf 918841538044854318))))) (node (node (node (node (node (lf 548871) (lf 11677319203) (lf 548871) (lf 548871)) (node (lf 7181017131) (lf 1116991674909655092) (lf 7181017131) (lf 7181017131)) (node (lf 64327135043605) (lf 137998641954836) (lf 64327135043605) (lf 64327135043605)) (lf 140204310192311)) (node (node (lf 5033287691) (lf 918820095554846748) (lf 5033287691) (lf 5033287691)) (node (lf 31339638464533) (lf 139649520484396) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832803997) (lf 134150821412932) (lf 14832803997) (lf 14832803997)) (lf 1157564759124213952)) (node (node (lf 46731190509573) (lf 13691387980) (lf 46731190509573) (lf 46731190509573)) (node (lf 8389140541) (lf 138550679928886) (lf 8389140541) (lf 8389140541)) (node (lf 16443547813) (lf 1153012773601722382) (lf 16443547813) (lf 16443547813)) (lf 3359035)) (node (node (lf 1843359) (lf 136349911810076) (lf 1843359) (lf 1843359)) (node (lf 860231) (lf 698139315229851656) (lf 860231) (lf 860231)) (node (lf 1144045712696983726) (lf 1153049061244076102) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 98966986424372))) (node (node (node (lf 1089541) (lf 12215148598) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 963886879764824148) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804116066455) (lf 1130534358420930582) (lf 135804116066455) (lf 135804116066455)) (lf 141303956300021)) (node (node (lf 112709673787525) (lf 95668787085358) (lf 112709673787525) (lf 112709673787525)) (node (lf 1499191) (lf 112161863598126) (lf 1499191) (lf 1499191)) (node (lf 17114603743) (lf 140754334302278) (lf 17114603743) (lf 17114603743)) (lf 3227913)) (node (node (lf 1237015) (lf 1117015862554853472) (lf 1237015) (lf 1237015)) (node (lf 9298023808193998979228) (lf 9298122889031309770816) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16577781959) (lf 7674593222366639472676) (lf 16577781959) (lf 16577781959)) (lf 3457359)) (node (node (lf 1351717) (lf 9297933719155262193694) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 1071941932593037320) (lf 15772262603) (lf 15772262603)) (lf 68727329169461) (lf 954870333855924252))) (node (node (node (lf 738671712145571973) (lf 1008922877850550356) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 7449468967) (lf 6641611587432091074604) (lf 7449468967) (lf 7449468967)) (node (lf 1549304248956272724) (lf 137999849816102) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 2072701)) (node (node (lf 43433863667727) (lf 11543904300) (lf 43433863667727) (lf 43433863667727)) (node (lf 1107986125593821334) (lf 9298276001523035996206) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 827427) (lf 1071986464089030764) (lf 827427) (lf 827427)) (lf 3490077)) (node (node (lf 100615985488007) (lf 1134999475544096796) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819292319) (lf 139651667968076) (lf 12819292319) (lf 12819292319)) (node (lf 15906726091) (lf 1153052357631524902) (lf 15906726091) (lf 15906726091)) (lf 3195245)) (node (node (lf 8412526040113757855906) (lf 10603839518) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1062970472298815628) (lf 1130531059214909452) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 139104664461493) (lf 94569275613228))) (node (node (node (lf 11208417415) (lf 1117015865977405536) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 7822284272944942678060) (lf 1466419) (lf 1466419)) (node (lf 1663131) (lf 114359611818040) (lf 1663131) (lf 1663131)) (lf 9445881521099734106302)) (node (node (lf 114908697059465) (lf 12080775220) (lf 114908697059465) (lf 114908697059465)) (node (lf 2056381) (lf 136351522422836) (lf 2056381) (lf 2056381)) (node (lf 1925283) (lf 1044909887320522760) (lf 1925283) (lf 1925283)) (lf 3260711)) (node (node (lf 10478164998020038606868) (lf 7896071240443822080028) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 97926681115943859833552900) (lf 138552693194836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104127393965) (lf 1071965570347876420) (lf 139104127393965) (lf 139104127393965)) (lf 3391869)) (node (node (lf 8486285992611741450374) (lf 918828893258481708) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027423888) (lf 1130512367651176462) (lf 14027423888) (lf 14027423888)) (lf 69826975031351) (lf 918828892922937388)))) (node (node (node (node (lf 1138821) (lf 1116988376039227438) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 1008906383364194358) (lf 15772000427) (lf 15772000427)) (node (lf 134154714497172) (lf 1071941933398343700) (lf 134154714497172) (lf 134154714497172)) (lf 9372063017957968232630)) (node (node (lf 7453250302387237781643) (lf 1116978479159509020) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93089501971846011145191444) (lf 98967723868206) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9298167940976408625308) (lf 17180876868) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3187075)) (node (node (lf 12147925139) (lf 116557896908878) (lf 12147925139) (lf 12147925139)) (node (lf 4094009373) (lf 7896125303430559924288) (lf 4094009373) (lf 4094009373)) (node (lf 7449927751) (lf 1153035863346249742) (lf 7449927751) (lf 7449927751)) (lf 3350935)) (node (node (lf 1581201) (lf 819747501761806366) (lf 1581201) (lf 1581201)) (node (lf 7047094341) (lf 747682759421771784) (lf 7047094341) (lf 7047094341)) (node (lf 16443662515) (lf 1153051260938453072) (lf 16443662515) (lf 16443662515)) (lf 117658684096598))) (node (node (node (lf 1409392645) (lf 954868679756505152) (lf 1409392645) (lf 1409392645)) (node (lf 130304812884133) (lf 1135024765116842070) (lf 130304812884133) (lf 130304812884133)) (node (lf 1108003719927611542) (lf 747687708499165220) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153058410315284712)) (node (node (lf 112710479093893) (lf 116559508013140) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508503) (lf 11677581358) (lf 65424767508503) (lf 65424767508503)) (node (lf 1144037465621446814) (lf 1071971070926241872) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3244301)) (node (node (lf 10256777044238822162438) (lf 1144052853481914492) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592287) (lf 136352327729216) (lf 4362592287) (lf 4362592287)) (node (lf 136904835915945) (lf 936838887815807012) (lf 136904835915945) (lf 136904835915945)) (lf 3490139)) (node (node (lf 10773348923200854310916) (lf 810734799580200990) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928820162629) (lf 140747891343368) (lf 59928820162629) (lf 59928820162629)) (lf 136905641320661) (lf 774708756708950046))) (node (node (node (lf 4764803079) (lf 1117009263874179139) (lf 4764803079) (lf 4764803079)) (node (lf 96218744414351) (lf 7084360466799689891884) (lf 96218744414351) (lf 96218744414351)) (node (lf 1810643) (lf 936839992360697894) (lf 1810643) (lf 1810643)) (lf 9445872513900345131228)) (node (node (lf 96217938927759) (lf 819750799357165614) (lf 96217938927759) (lf 96217938927759)) (node (lf 66524279136309) (lf 8265006135112823734324) (lf 66524279136309) (lf 66524279136309)) (node (lf 106994141370981130044981282) (lf 1153003977105915912) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440927)) (node (node (lf 1237141) (lf 7895981168451274506268) (lf 1237141) (lf 1237141)) (node (lf 17114325151) (lf 1144031961552699470) (lf 17114325151) (lf 17114325151)) (node (lf 1941613) (lf 114354578554936) (lf 1941613) (lf 1941613)) (lf 3309935)) (node (node (lf 1368103) (lf 116558836432926) (lf 1368103) (lf 1368103)) (node (lf 61028197556239) (lf 1098963530625744908) (lf 61028197556239) (lf 61028197556239)) (lf 9298276040563618513076) (lf 98967322124340))) (node (node (node (lf 1122313) (lf 16643981379) (lf 1122313) (lf 1122313)) (node (lf 92487031301390908245950482) (lf 9371810775139363586092) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389402717) (lf 135250333057080) (lf 8389402717) (lf 8389402717)) (lf 141304359002361)) (node (node (lf 14026940557) (lf 954863186225037366) (lf 14026940557) (lf 14026940557)) (node (lf 2056383) (lf 105565330604086) (lf 2056383) (lf 2056383)) (node (lf 7047258181) (lf 8560181037701221892104) (lf 7047258181) (lf 7047258181)) (lf 3326251)) (node (node (lf 8117414155484147122316) (lf 9371810766343270563868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 126458200121538) (lf 9371954913417183887446) (lf 126458200121538) (lf 126458200121538)) (node (lf 1135037413930401964) (lf 1044949469739221060) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3359103)) (node (node (lf 128104447402149) (lf 11544100908) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430150867) (lf 1062934733740933134) (lf 14430150867) (lf 14430150867)) (lf 136905775538359) (lf 954857684640227372)))) (node (node (node (node (lf 1138823) (lf 864790088998453300) (lf 1138823) (lf 1138823)) (node (lf 3020251173) (lf 1008911880922333248) (lf 3020251173) (lf 3020251173)) (node (lf 7986667591) (lf 738675561106538518) (lf 7986667591) (lf 7986667591)) (lf 2039929)) (node (node (lf 42334217805837) (lf 918821195066474526) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573477) (lf 8264961095818015064110) (lf 134702322573477) (lf 134702322573477)) (node (lf 8523620447) (lf 1044943975603830854) (lf 8523620447) (lf 8523620447)) (lf 3260675)) (node (node (lf 12147990677) (lf 963886878154211412) (lf 12147990677) (lf 12147990677)) (node (lf 12953559213) (lf 9371864829330008408128) (lf 12953559213) (lf 12953559213)) (node (lf 6912794663) (lf 140747421024276) (lf 6912794663) (lf 6912794663)) (lf 3506497)) (node (node (lf 303139) (lf 1144006674933071902) (lf 303139) (lf 303139)) (node (lf 7046995977) (lf 137997836648456) (lf 7046995977) (lf 7046995977)) (lf 9224480056519836713138) (lf 1179715))) (node (node (node (lf 4630683653) (lf 12885450816) (lf 4630683653) (lf 4630683653)) (node (lf 1062944631225090188) (lf 1135030262674980960) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 712789) (lf 891802896575283236) (lf 712789) (lf 712789)) (lf 140754200477928)) (node (node (lf 7526974222789667537028) (lf 136350717313144) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93696104730989123407855654) (lf 9298113871936450363438) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101321425) (lf 140751448006736) (lf 15101321425) (lf 15101321425)) (lf 3162391)) (node (node (lf 10671546503) (lf 9371657643955939688476) (lf 10671546503) (lf 10671546503)) (node (lf 8523341879) (lf 13690847308) (lf 8523341879) (lf 8523341879)) (node (lf 128108541542568) (lf 1153030367264423972) (lf 128108541542568) (lf 128108541542568)) (lf 3408225)) (node (node (lf 95119098552453) (lf 8264961087021922041886) (lf 95119098552453) (lf 95119098552453)) (node (lf 100344237589254090412032012) (lf 738675560435449868) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 134706483601589) (lf 963877533244899358))) (node (node (node (lf 4765048839) (lf 14362001443) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260774) (lf 9150395803058917769260) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827027) (lf 1071947981182058534) (lf 1827027) (lf 1827027)) (lf 9335178535360133824700)) (node (node (lf 711647915559436422) (lf 954858788178526254) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 516157) (lf 112162266251316) (lf 516157) (lf 516157)) (node (lf 1876163) (lf 1153011673687425032) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 237595) (lf 783712102304301084) (lf 237595) (lf 237595)) (node (lf 140750441922748) (lf 16643981390) (lf 140750441922748) (lf 140750441922748)) (node (lf 13429788191944845590572) (lf 1098987168514752568) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3277173)) (node (node (lf 100617059377319) (lf 123155906297886) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644899552838074382) (lf 1130485979371716622) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 9298276040562678857908) (lf 112161461657676))) (node (node (node (lf 9731907717) (lf 17046683715) (lf 9731907717) (lf 9731907717)) (node (lf 12282388627) (lf 9298077842039919706156) (lf 12282388627) (lf 12282388627)) (node (lf 6241820701) (lf 138001997414468) (lf 6241820701) (lf 6241820701)) (lf 141304358969537)) (node (node (lf 1543675923) (lf 1144014370574942262) (lf 1543675923) (lf 1543675923)) (node (lf 1400987) (lf 1008906378532208694) (lf 1400987) (lf 1400987)) (node (lf 7852564549) (lf 8560226073697495678984) (lf 7852564549) (lf 7852564549)) (lf 3309873)) (node (node (lf 10551960982613777399822) (lf 9298077833243826683932) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1035945575395639430) (lf 136354475212896) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13503516619794991923246) (lf 1107999865461932100) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3473791)) (node (node (lf 127554691580068) (lf 954858789789138990) (lf 127554691580068) (lf 127554691580068)) (node (lf 14430134419) (lf 140754333843470) (lf 14430134419) (lf 14430134419)) (lf 136905775440087) (lf 1116987273641295907)))) (node (node (node (node (lf 1204363) (lf 1135006070465789987) (lf 1204363) (lf 1204363)) (node (lf 3020201997) (lf 123156577386574) (lf 3020201997) (lf 3020201997)) (node (lf 65426781003799) (lf 891797948437413910) (lf 65426781003799) (lf 65426781003799)) (lf 8121147449)) (node (node (lf 95118293049483) (lf 1116979578671136798) (lf 95118293049483) (lf 95118293049483)) (node (lf 1098981675319574676) (lf 105564793733166) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8523604047) (lf 1130534361642156102) (lf 8523604047) (lf 8523604047)) (lf 3547567)) (node (node (lf 14295670933) (lf 1144030863249358932) (lf 14295670933) (lf 14295670933)) (node (lf 16980091061) (lf 1144019866924728384) (lf 16980091061) (lf 16980091061)) (node (lf 15638257831) (lf 140747555242006) (lf 15638257831) (lf 15638257831)) (lf 3293509)) (node (node (lf 1351843) (lf 774706002561171486) (lf 1351843) (lf 1351843)) (node (lf 860169) (lf 1044920334828765192) (lf 860169) (lf 860169)) (lf 68727597867093) (lf 139648916652158))) (node (node (node (lf 11074084997) (lf 116561319460942) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 17047027838) (lf 3154468903) (lf 3154468903)) (node (lf 991319) (lf 1062939682415673380) (lf 991319) (lf 991319)) (lf 2072827)) (node (node (lf 7527046286980976582788) (lf 810742500590780460) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 135801968320663) (lf 9150593962542034059310) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248821469) (lf 1130537662458789992) (lf 17248821469) (lf 17248821469)) (lf 3375389)) (node (node (lf 14429642887) (lf 963862689703706652) (lf 14429642887) (lf 14429642887)) (node (lf 12953575607) (lf 117661435084876) (lf 12953575607) (lf 12953575607)) (node (lf 1925227) (lf 936839987327434790) (lf 1925227) (lf 1925227)) (lf 3162467)) (node (node (lf 125905424130181) (lf 112160789856286) (lf 125905424130181) (lf 125905424130181)) (node (lf 990906280989769868) (lf 85221546950668) (lf 990906280989769868) (lf 990906280989769868)) (lf 136905641205973) (lf 1116999920575774750))) (node (node (node (lf 13355786375) (lf 15033172003) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 100067101294636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728715) (lf 10402431032) (lf 1728715) (lf 1728715)) (lf 14093884496544365527102)) (node (node (lf 783713206178758790) (lf 1135002773273673774) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564861) (lf 8265105214304626065460) (lf 1564861) (lf 1564861)) (node (lf 1892547) (lf 1098953083654176776) (lf 1892547) (lf 1892547)) (lf 3309861)) (node (node (lf 1269907) (lf 100066027552796) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 9298122900026426048596) (lf 1630403) (lf 1630403)) (node (lf 130307900154029) (lf 1098992666072973368) (lf 130307900154029) (lf 130307900154029)) (lf 3449251)) (node (node (lf 127005875314855) (lf 139648580960286) (lf 127005875314855) (lf 127005875314855)) (node (lf 6510223439) (lf 85221681070094) (lf 6510223439) (lf 6510223439)) (lf 66528440148023) (lf 138549740724348))) (node (node (node (lf 756683911430455428) (lf 774704907478728732) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1482805) (lf 9298122878036193493036) (lf 1482805) (lf 1482805)) (node (lf 15101305045) (lf 138004279394372) (lf 15101305045) (lf 15101305045)) (lf 141303956119745)) (node (node (lf 7748434236364146507923) (lf 12886081600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 123157516910646) (lf 1548349) (lf 1548349)) (node (lf 16443580645) (lf 8707800028486463782924) (lf 16443580645) (lf 16443580645)) (lf 3424567)) (node (node (lf 8191210140077751713934) (lf 9298113862040845713436) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4765294601) (lf 139654620758136) (lf 4765294601) (lf 4765294601)) (node (lf 1144045712696983726) (lf 8560226107782356140102) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 94568939913260)) (node (node (lf 127554691563656) (lf 819754099502661684) (lf 127554691563656) (lf 127554691563656)) (node (lf 5704933397) (lf 747682760227078164) (lf 5704933397) (lf 5704933397)) (lf 140204310421687) (lf 95668451000366))))) (node (node (node (node (node (lf 548883) (lf 11678277678) (lf 548883) (lf 548883)) (node (lf 90068884478223274941366282) (lf 1135006073419169844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134155184283858) (lf 891797948303196180) (lf 134155184283858) (lf 134155184283858)) (lf 135805189939383)) (node (node (lf 9597722763) (lf 85771571281948) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864357) (lf 9298276000423524368428) (lf 64325255864357) (lf 64325255864357)) (node (lf 16980353229) (lf 138005084799044) (lf 16980353229) (lf 16980353229)) (lf 1157564758855778496)) (node (node (lf 46732801187861) (lf 1117004867438575692) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074925) (lf 139650191573046) (lf 4094074925) (lf 4094074925)) (node (lf 7449944167) (lf 891790796243107854) (lf 7449944167) (lf 7449944167)) (lf 3391803)) (node (node (lf 1286289) (lf 138548935098396) (lf 1286289) (lf 1286289)) (node (lf 581641) (lf 698140414741495816) (lf 581641) (lf 581641)) (node (lf 1990771) (lf 1153055658313941062) (lf 1990771) (lf 1990771)) (lf 100066498052150))) (node (node (node (lf 872488965) (lf 13087719478) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 14228455508) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108007568553951430) (lf 1107970730551590934) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905775554793)) (node (node (lf 95118293082253) (lf 100066833596470) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339772796951) (lf 954858784151945262) (lf 31339772796951) (lf 31339772796951)) (node (lf 17114587351) (lf 1044949473161969744) (lf 17114587351) (lf 17114587351)) (lf 3293449)) (node (node (lf 30238650327059) (lf 16644178040) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564735) (lf 123158187999296) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 1153012775078117412) (lf 16577781927) (lf 16577781927)) (lf 3277145)) (node (node (lf 29140078338053) (lf 783713201815928862) (lf 29140078338053) (lf 29140078338053)) (node (lf 13758980235) (lf 1098963530357309448) (lf 13758980235) (lf 13758980235)) (lf 112434528969722038816768052) (lf 1008913529384468508))) (node (node (node (lf 1006706695) (lf 14227767331) (lf 1006706695) (lf 1006706695)) (node (lf 7449468943) (lf 7527055302971760164908) (lf 7449468943) (lf 7449468943)) (node (lf 778333) (lf 91269867536422) (lf 778333) (lf 778333)) (lf 14020088513050675216444)) (node (node (lf 9961593105863866925062) (lf 1116987275252531244) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1107989974220062870) (lf 7896026217641687826484) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 942183) (lf 1130538762373087342) (lf 942183) (lf 942183)) (lf 3522845)) (node (node (lf 118209782210711) (lf 1144006674798854172) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325175) (lf 14227767374) (lf 17114325175) (lf 17114325175)) (node (lf 15906726059) (lf 1153055656166457382) (lf 15906726059) (lf 15906726059)) (lf 3244397)) (node (node (lf 8412490009117514285188) (lf 1116979577060179998) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 61028331806791) (lf 1062934733606715404) (lf 61028331806791) (lf 61028331806791)) (lf 139104664330421) (lf 107213927809068))) (node (node (node (lf 13355901063) (lf 1135030262339436640) (lf 13355901063) (lf 13355901063)) (node (lf 3691421747) (lf 7896071249239915102252) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956932425629850) (lf 138004279394360) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445881521099733975230)) (node (node (lf 14026940559) (lf 1135006071808557108) (lf 14026940559) (lf 14026940559)) (node (lf 1564851) (lf 138550545711156) (lf 1564851) (lf 1564851)) (node (lf 1990851) (lf 1107960283043233800) (lf 1990851) (lf 1990851)) (lf 3309863)) (node (node (lf 10478164998020038606860) (lf 105563585773596) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1630279) (lf 139652204838996) (lf 1630279) (lf 1630279)) (node (lf 1135037413930598604) (lf 1098987168514752580) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3416479)) (node (node (lf 8486322021408760414342) (lf 94569274916908) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 123159329734800) (lf 936833944174329870) (lf 123159329734800) (lf 123159329734800)) (lf 113038991888536552793096246) (lf 918841537910636588)))) (node (node (node (node (lf 1204357) (lf 1135002771930857507) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 12215189558) (lf 11745452171) (lf 11745452171)) (node (lf 1098999269653364884) (lf 1098963531162615828) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9150697582724241866934)) (node (node (lf 1155085) (lf 1144000076923781148) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 7084369475098456277038) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1826911) (lf 17181925444) (lf 1826911) (lf 1826911)) (lf 3195139)) (node (node (lf 14295408787) (lf 1179726) (lf 14295408787) (lf 14295408787)) (node (lf 8389107757) (lf 112163071557696) (lf 8389107757) (lf 8389107757)) (node (lf 7449927719) (lf 1153052356020912142) (lf 7449927719) (lf 7449927719)) (lf 3375425)) (node (node (lf 1843345) (lf 92369580572702) (lf 1843345) (lf 1843345)) (node (lf 5436383241) (lf 85221278416904) (lf 5436383241) (lf 5436383241)) (node (lf 16577880275) (lf 1153052360450097232) (lf 16577880275) (lf 16577880275)) (lf 117657408553027))) (node (node (node (lf 2483134469) (lf 954870336271843392) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 1144031964371599446) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108007568553853078) (lf 137999715598372) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1153058410315284712)) (node (node (lf 112711552835717) (lf 117659019640918) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633258007) (lf 7896161322331974303790) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843297) (lf 1098992668690514000) (lf 1843297) (lf 1843297)) (lf 3244303)) (node (node (lf 10671546515) (lf 756691609286066204) (lf 10671546515) (lf 10671546515)) (node (lf 8523358271) (lf 138551351017536) (lf 8523358271) (lf 8523358271)) (node (lf 136904835899561) (lf 1044925280483311652) (lf 136904835899561) (lf 136904835899561)) (lf 3539291)) (node (node (lf 10773348927598900822020) (lf 8264952079822667284510) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535388872717) (lf 140754333794312) (lf 44535388872717) (lf 44535388872717)) (lf 136905641320629) (lf 878296495940796446))) (node (node (node (lf 1543626759) (lf 1117009268907638868) (lf 1543626759) (lf 1543626759)) (node (lf 131403384971431) (lf 7527082324569524437036) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810635) (lf 1044926383417786406) (lf 1810635) (lf 1810635)) (lf 9445872513900345131196)) (node (node (lf 96217938911371) (lf 864786795630952494) (lf 96217938911371) (lf 96217938911371)) (node (lf 66524816023607) (lf 105565196386356) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 738665110243147784) (lf 1892581) (lf 1892581)) (lf 3473695)) (node (node (lf 1237129) (lf 94568469331996) (lf 1237129) (lf 1237129)) (node (lf 1581121) (lf 15033172046) (lf 1581121) (lf 1581121)) (node (lf 68726792478797) (lf 134148203774008) (lf 68726792478797) (lf 68726792478797)) (lf 3342703)) (node (node (lf 10846928735012479320070) (lf 117658348077086) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 61028197523471) (lf 140747891376140) (lf 61028197523471) (lf 61028197523471)) (lf 9298276040563618382004) (lf 98967321337908))) (node (node (node (lf 145136138895364) (lf 16912769148) (lf 145136138895364) (lf 145136138895364)) (node (lf 12282405043) (lf 918828887218683948) (lf 12282405043) (lf 12282405043)) (node (lf 6510321693) (lf 138005219033144) (lf 6510321693) (lf 6510321693)) (lf 141304359002337)) (node (node (lf 14026940553) (lf 12214992950) (lf 14026940553) (lf 14026940553)) (node (lf 1466539) (lf 9150449851752004452406) (lf 1466539) (lf 1466539)) (node (lf 7047258149) (lf 9002902895471056437256) (lf 7047258149) (lf 7047258149)) (lf 3178801)) (node (node (lf 1302559) (lf 7822338307344378200092) (lf 1302559) (lf 1302559)) (node (lf 117661100425350) (lf 136353804124246) (lf 117661100425350) (lf 117661100425350)) (node (lf 1135037413527748780) (lf 1062963868517138500) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3383707)) (node (node (lf 128104447402121) (lf 819750800967778350) (lf 128104447402121) (lf 128104447402121)) (node (lf 16309199059) (lf 1071941932995690510) (lf 16309199059) (lf 16309199059)) (lf 140204444672231) (lf 11543085091)))) (node (node (node (node (lf 1204359) (lf 12080930868) (lf 1204359) (lf 1204359)) (node (lf 3020251149) (lf 12886278208) (lf 3020251149) (lf 3020251149)) (node (lf 5839052823) (lf 1130494776001740822) (lf 5839052823) (lf 5839052823)) (lf 8121147509)) (node (node (lf 9887797121270128132100) (lf 86871082909726) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702322573461) (lf 100067235512366) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510338079) (lf 1130531063107223622) (lf 6510338079) (lf 6510338079)) (lf 3293443)) (node (node (lf 14295474325) (lf 14228258900) (lf 14295474325) (lf 14295474325)) (node (lf 16980123837) (lf 963875879145553984) (lf 16980123837) (lf 16980123837)) (node (lf 16040927463) (lf 1153030366190682132) (lf 16040927463) (lf 16040927463)) (lf 3522881)) (node (node (lf 319523) (lf 6420241643651337650206) (lf 319523) (lf 319523)) (node (lf 860241) (lf 891797947497889800) (lf 860241) (lf 860241)) (lf 2007157) (lf 136350381768824))) (node (node (node (lf 4630814725) (lf 1008918477656555596) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763674252) (lf 1144037461929738336) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8120885333) (lf 1130512369127571492) (lf 8120885333) (lf 8120885333)) (lf 140754200461544)) (node (node (lf 7527046280383705464964) (lf 138549740568700) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104730989123407855638) (lf 8265105211006091182126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17248821471) (lf 1062977065811017832) (lf 17248821471) (lf 17248821471)) (lf 3211543)) (node (node (lf 12282224791) (lf 774711505353801756) (lf 12282224791) (lf 12282224791)) (node (lf 4228243487) (lf 1117004865827618892) (lf 4228243487) (lf 4228243487)) (node (lf 1117020816129425576) (lf 8560226089090658467876) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3490145)) (node (node (lf 125905692598437) (lf 100066161770526) (lf 125905692598437) (lf 125905692598437)) (node (lf 130305886871693) (lf 1130493675819008012) (lf 130305886871693) (lf 130305886871693)) (lf 139104933028069) (lf 10940039198))) (node (node (node (lf 9597689991) (lf 14362894422) (lf 9597689991) (lf 9597689991)) (node (lf 1071952929991475342) (lf 9297969755648862617644) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1827019) (lf 1130534359494672422) (lf 1827019) (lf 1827019)) (lf 2089087)) (node (node (lf 783705509597364358) (lf 963865987433283630) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 499763) (lf 1008905279020580916) (lf 499763) (lf 499763)) (node (lf 1876131) (lf 7305658325498614562824) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 253979) (lf 95667980976156) (lf 253979) (lf 253979)) (node (lf 565315) (lf 16912449614) (lf 565315) (lf 565315)) (node (lf 13429720636300764741676) (lf 140750776483896) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3252619)) (node (node (lf 96218610196615) (lf 9371954882630858309662) (lf 96218610196615) (lf 96218610196615)) (node (lf 1712209) (lf 738675560569667598) (lf 1712209) (lf 1712209)) (lf 2023543) (lf 1376419))) (node (node (node (lf 92918464454789) (lf 17047249022) (lf 92918464454789) (lf 92918464454789)) (node (lf 16308953267) (lf 11543363628) (lf 16308953267) (lf 16308953267)) (node (lf 8389369933) (lf 114359611818052) (lf 8389369933) (lf 8389369933)) (lf 141304358772929)) (node (node (lf 3422740499) (lf 918839886764146752) (lf 3422740499) (lf 3422740499)) (node (lf 2056363) (lf 12214452278) (lf 2056363) (lf 2056363)) (node (lf 7852564517) (lf 1153035862943596552) (lf 7852564517) (lf 7852564517)) (lf 3195187)) (node (node (lf 86441664369572064459407374) (lf 10469621788) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5436399685) (lf 138553498501216) (lf 5436399685) (lf 5436399685)) (node (lf 140203773485231) (lf 140751447654468) (lf 140203773485231) (lf 140203773485231)) (lf 3506559)) (node (node (lf 1044928033423917192) (lf 1008901985317683246) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16309182611) (lf 1130485979774369812) (lf 16309182611) (lf 16309182611)) (lf 136905775440055) (lf 819750800632234030)))) (node (node (node (node (lf 1335435) (lf 1135006070465912884) (lf 1335435) (lf 1335435)) (node (lf 7315234853) (lf 1376334) (lf 7315234853) (lf 7315234853)) (node (lf 65426780905495) (lf 1130512368188047382) (lf 65426780905495) (lf 65426780905495)) (lf 8121131113)) (node (node (lf 112710479093899) (lf 1134993977180651550) (lf 112710479093899) (lf 112710479093899)) (node (lf 1098977826827436180) (lf 9298023799943902789678) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6375989279) (lf 1107994370387132486) (lf 6375989279) (lf 6375989279)) (lf 3383707)) (node (node (lf 99516339626117) (lf 14362476630) (lf 99516339626117) (lf 99516339626117)) (node (lf 12684992669) (lf 116561118134336) (lf 12684992669) (lf 12684992669)) (node (lf 16577847527) (lf 1153030366324899862) (lf 16577847527) (lf 16577847527)) (lf 3293515)) (node (node (lf 1368227) (lf 7895981169550786134046) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 1130531058946473992) (lf 1663051) (lf 1663051)) (lf 68727597867061) (lf 139647641436227))) (node (node (node (lf 10000375941) (lf 138546787237923) (lf 10000375941) (lf 10000375941)) (node (lf 3154468879) (lf 1135043456814514296) (lf 3154468879) (lf 3154468879)) (node (lf 794709) (lf 1130533259848810532) (lf 794709) (lf 794709)) (lf 2089211)) (node (node (lf 1171471) (lf 864785696119324716) (lf 1171471) (lf 1171471)) (node (lf 855784546461073558) (lf 136351119769646) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 17248821457) (lf 1108013062084804712) (lf 17248821457) (lf 17248821457)) (lf 3391773)) (node (node (lf 14429905047) (lf 1008898685977493532) (lf 14429905047) (lf 14429905047)) (node (lf 12953575599) (lf 123158993305676) (lf 12953575599) (lf 12953575599)) (node (lf 7449976939) (lf 140748628983846) (lf 7449976939) (lf 7449976939)) (lf 3228003)) (node (node (lf 99517413499013) (lf 9150503881753393463326) (lf 99517413499013) (lf 99517413499013)) (node (lf 1062963875027697804) (lf 891797947766325260) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 136905641205941) (lf 1134996726899245086))) (node (node (node (lf 10134610055) (lf 15033720928) (lf 10134610055) (lf 10134610055)) (node (lf 4362461229) (lf 9297978762848117375020) (lf 4362461229) (lf 4362461229)) (node (lf 2056403) (lf 16844881976) (lf 2056403) (lf 2056403)) (lf 115457101795695841518534718)) (node (node (lf 9731956877) (lf 819754097892048948) (lf 9731956877) (lf 9731956877)) (node (lf 1548467) (lf 123157382692916) (lf 1548467) (lf 1548467)) (node (lf 1892515) (lf 140746615619592) (lf 1892515) (lf 1892515)) (lf 3162407)) (node (node (lf 1269899) (lf 9150404801462079504412) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 123159530176596) (lf 1663171) (lf 1663171)) (node (lf 139104127590605) (lf 140751447654456) (lf 139104127590605) (lf 139104127590605)) (lf 3187075)) (node (node (lf 127004935774343) (lf 9298275992726942973982) (lf 127004935774343) (lf 127004935774343)) (node (lf 6510223437) (lf 137998239203342) (lf 6510223437) (lf 6510223437)) (lf 69826975260727) (lf 139649252352126))) (node (node (node (lf 1138699) (lf 783712106733486108) (lf 1138699) (lf 1138699)) (node (lf 31339638579221) (lf 123156845821996) (lf 31339638579221) (lf 31339638579221)) (node (lf 16980386013) (lf 129752774836292) (lf 16980386013) (lf 16980386013)) (lf 1157564759124410592)) (node (node (lf 1220629) (lf 1135012668878323776) (lf 1220629) (lf 1220629)) (node (lf 4362575925) (lf 9150593966940080570422) (lf 4362575925) (lf 4362575925)) (node (lf 15638241445) (lf 1153035863212032012) (lf 15638241445) (lf 15638241445)) (lf 3178809)) (node (node (lf 1302685) (lf 117658213859356) (lf 1302685) (lf 1302685)) (node (lf 663623) (lf 139654889193596) (lf 663623) (lf 663623)) (node (lf 131407344877742) (lf 9002947965552190685254) (lf 131407344877742) (lf 131407344877742)) (lf 107213927612460)) (node (node (lf 1400875) (lf 954862088324022324) (lf 1400875) (lf 1400875)) (node (lf 7852433477) (lf 1130494775867523092) (lf 7852433477) (lf 7852433477)) (lf 135805995245751) (lf 107214061289518))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 11677491246) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 1144013272673927220) (lf 11745468587) (lf 11745468587)) (node (lf 120960574963860) (lf 1044920335634071572) (lf 120960574963860) (lf 120960574963860)) (lf 9372063017957968363734)) (node (node (lf 13624254603) (lf 954848892573876252) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 7822230230848925761582) (lf 64325255864341) (lf 64325255864341)) (node (lf 14832738461) (lf 135250333057092) (lf 14832738461) (lf 14832738461)) (lf 1157563659344150720)) (node (node (lf 10182981059645083369476) (lf 1135019265948090444) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4094074909) (lf 918839882334961728) (lf 4094074909) (lf 4094074909)) (node (lf 7047274535) (lf 140747018371086) (lf 7047274535) (lf 7047274535)) (lf 3506491)) (node (node (lf 1581213) (lf 139648446742556) (lf 1581213) (lf 1581213)) (node (lf 7047012361) (lf 738675560167014408) (lf 7047012361) (lf 7047012361)) (node (lf 7986913395) (lf 9003056057440805912656) (lf 7986913395) (lf 7986913395)) (lf 112163273441356))) (node (node (node (lf 2483101701) (lf 1135007169977434147) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125925) (lf 1144030864859971668) (lf 130303739125925) (lf 130303739125925)) (node (lf 999917328870719638) (lf 1130538756467507222) (lf 999917328870719638) (lf 999917328870719638)) (lf 141303956300009)) (node (node (lf 112711552868493) (lf 105564391735360) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339772698647) (lf 963865983540903982) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967038111) (lf 1130531063778312272) (lf 14967038111) (lf 14967038111)) (lf 3178765)) (node (node (lf 30238650327047) (lf 16912613500) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362592311) (lf 9150593972437638709312) (lf 4362592311) (lf 4362592311)) (node (lf 15503777959) (lf 936838887815708708) (lf 15503777959) (lf 15503777959)) (lf 3359067)) (node (node (lf 55528894341157) (lf 8264925058224903012382) (lf 55528894341157) (lf 55528894341157)) (node (lf 1053954476615417994) (lf 1130537656016338952) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 112434676543674628493180980) (lf 10940022812))) (node (node (node (lf 1543577607) (lf 14227767363) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810471) (lf 783720898397323308) (lf 61026049810471) (lf 61026049810471)) (node (lf 104576584825608356753915930) (lf 891803996086911014) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14020088513050138345532)) (node (node (lf 96216999387275) (lf 1135001673762045996) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076653868811560468630) (lf 8264961099116549947444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843843) (lf 140754334695542) (lf 843843) (lf 843843)) (lf 3359007)) (node (node (lf 118209782145159) (lf 7527046286976412385308) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819226783) (lf 1008923970718318670) (lf 12819226783) (lf 12819226783)) (node (lf 16040943819) (lf 1153056755678101542) (lf 16040943819) (lf 16040943819)) (lf 3309933)) (node (node (lf 8412526037914533249156) (lf 1134993975838097438) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535523106831) (lf 1130533258238197772) (lf 44535523106831) (lf 44535523106831)) (lf 134705544077493) (lf 95668787241006))) (node (node (node (lf 13356032135) (lf 1135030264486920288) (lf 13356032135) (lf 13356032135)) (node (lf 3557187603) (lf 105564659515436) (lf 3557187603) (lf 3557187603)) (node (lf 6510321749) (lf 138004682096696) (lf 6510321749) (lf 6510321749)) (lf 9445881521099197104318)) (node (node (lf 9731940489) (lf 918834389206007862) (lf 9731940489) (lf 9731940489)) (node (lf 1564843) (lf 7896071254737473241142) (lf 1564843) (lf 1564843)) (node (lf 1990819) (lf 140746615717896) (lf 1990819) (lf 1990819)) (lf 3326247)) (node (node (lf 10537312397) (lf 9150449837458353291292) (lf 10537312397) (lf 10537312397)) (node (lf 5839118407) (lf 9372081013107238862932) (lf 5839118407) (lf 5839118407)) (node (lf 1135037413930598572) (lf 1107994367903711300) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3506557)) (node (node (lf 8486322024707295297670) (lf 954857690277511212) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15034097808) (lf 1044920335231418382) (lf 15034097808) (lf 15034097808)) (lf 140204444672243) (lf 94568939372588)))) (node (node (node (node (lf 1335429) (lf 1135002774548742190) (lf 1335429) (lf 1335429)) (node (lf 15772016811) (lf 1135007172930797622) (lf 15772016811) (lf 15772016811)) (node (lf 134155184283796) (lf 1130537656821645332) (lf 134155184283796) (lf 134155184283796)) (lf 9372063017957162926262)) (node (node (lf 42333143932939) (lf 810734804009386014) (lf 42333143932939) (lf 42333143932939)) (node (lf 93091568025196665124454420) (lf 819750794927980590) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510338135) (lf 936857584546742342) (lf 6510338135) (lf 6510338135)) (lf 3219847)) (node (node (lf 117110136283283) (lf 136349106503758) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107741) (lf 9150503900445091135552) (lf 8389107741) (lf 8389107741)) (node (lf 7986798663) (lf 7674584206371291693076) (lf 7986798663) (lf 7986798663)) (lf 3408193)) (node (node (lf 1843393) (lf 963862689837924382) (lf 1843393) (lf 1843393)) (node (lf 860229) (lf 137997836550152) (lf 860229) (lf 860229)) (node (lf 16577880243) (lf 1153056758496673872) (lf 16577880243) (lf 16577880243)) (lf 123156242235488))) (node (node (node (lf 4630618117) (lf 963875879145463872) (lf 4630618117) (lf 4630618117)) (node (lf 846771849111306380) (lf 15033761888) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9076798001593970114710) (lf 90170355908644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140754200477940)) (node (node (lf 112711552966797) (lf 123156577779808) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 8265096203806836424750) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585320401457348688) (lf 1107999867945271376) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326223)) (node (node (lf 12282159251) (lf 6346391615862070296604) (lf 12282159251) (lf 12282159251)) (node (lf 4228309039) (lf 139650862661696) (lf 4228309039) (lf 4228309039)) (node (lf 136355080093924) (lf 140748494766116) (lf 136355080093924) (lf 136355080093924)) (lf 3318163)) (node (node (lf 88255274414894044026257412) (lf 98966650126366) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 59928820162573) (lf 698136016963354636) (lf 59928820162573) (lf 59928820162573)) (lf 139104664576213) (lf 819744752982736926))) (node (node (node (lf 2617368583) (lf 1144030862041055299) (lf 2617368583) (lf 2617368583)) (node (lf 131403384938639) (lf 7822230229749414133804) (lf 131403384938639) (lf 131403384938639)) (node (lf 2056413) (lf 1130531060959739942) (lf 2056413) (lf 2056413)) (lf 9445872513900345000124)) (node (node (lf 96217938911367) (lf 918829991159496750) (lf 96217938911367) (lf 96217938911367)) (node (lf 66524816023605) (lf 9150449850652492824628) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925349) (lf 7305649318299359805448) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 1220745) (lf 9150359765465805717532) (lf 1220745) (lf 1220745)) (node (lf 1441187619047702584) (lf 1117015860944044110) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 68726792429645) (lf 17180426296) (lf 68726792429645) (lf 68726792429645)) (lf 3482023)) (node (node (lf 10847144907794593103878) (lf 9150548917749667250206) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100948774286038799349235726) (lf 698139315632504846) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9150688575524852891828) (lf 100066833752118))) (node (node (node (lf 9731907719) (lf 16912449603) (lf 9731907719) (lf 9731907719)) (node (lf 12148170899) (lf 7822338316140471222316) (lf 12148170899) (lf 12148170899)) (node (lf 6241820749) (lf 17181925432) (lf 6241820749) (lf 6241820749)) (lf 141304359002305)) (node (node (lf 936828446616682632) (lf 1116992772810670134) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1466523) (lf 9371810780636921724982) (lf 1466523) (lf 1466523)) (node (lf 7315693637) (lf 9076689871766028861448) (lf 7315693637) (lf 7315693637)) (lf 3211569)) (node (node (lf 10551960965571011592206) (lf 112160655638556) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 126457193447558) (lf 138552827412566) (lf 126457193447558) (lf 126457193447558)) (node (lf 1957999) (lf 1071971067906097220) (lf 1957999) (lf 1957999)) (lf 3408255)) (node (node (lf 128104447385737) (lf 918829992770109486) (lf 128104447385737) (lf 128104447385737)) (node (lf 14295916691) (lf 1130534357884059662) (lf 14295916691) (lf 14295916691)) (lf 140204444672215) (lf 11544059948)))) (node (node (node (node (lf 1335431) (lf 12080144436) (lf 1335431) (lf 1335431)) (node (lf 7315234859) (lf 13691584588) (lf 7315234859) (lf 7315234859)) (node (lf 7986667543) (lf 137998776074262) (lf 7986667543) (lf 7986667543)) (lf 66528440393785)) (node (node (lf 95117487743115) (lf 954849992085504030) (lf 95117487743115) (lf 95117487743115)) (node (lf 846776247694688404) (lf 7822284274044454305838) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8523604055) (lf 1062958374113345606) (lf 8523604055) (lf 8523604055)) (lf 3482023)) (node (node (lf 12147925125) (lf 1117009265485086804) (lf 12147925125) (lf 12147925125)) (node (lf 12685058221) (lf 12885540928) (lf 12685058221) (lf 12685058221)) (node (lf 16577798375) (lf 7674584207470803320854) (lf 16577798375) (lf 16577798375)) (lf 3547567)) (node (node (lf 352291) (lf 6715389548831227346974) (lf 352291) (lf 352291)) (node (lf 663561) (lf 1130512367248523272) (lf 663561) (lf 663561)) (lf 68727329415253) (lf 136349106503747))) (node (node (node (lf 9463472261) (lf 1008918479804039244) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763625100) (lf 16644374648) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 794711) (lf 1044925283906158628) (lf 794711) (lf 794711)) (lf 1024123)) (node (node (lf 7527046286980976582794) (lf 139649252196478) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 100617327796375) (lf 117659421818926) (lf 100617327796375) (lf 100617327796375)) (node (lf 141302345474257) (lf 1071984265065775208) (lf 141302345474257) (lf 141302345474257)) (lf 3277079)) (node (node (lf 14429708439) (lf 810740302372831260) (lf 14429708439) (lf 14429708439)) (node (lf 8523341871) (lf 116561923440716) (lf 8523341871) (lf 8523341871)) (node (lf 136355080093864) (lf 9076734923155465437220) (lf 136355080093864) (lf 136355080093864)) (lf 3514795)) (node (node (lf 99517145063557) (lf 864777995108745246) (lf 99517145063557) (lf 99517145063557)) (node (lf 130306155323533) (lf 747682759690207244) (lf 130306155323533) (lf 130306155323533)) (lf 139104933028053) (lf 10603749406))) (node (node (node (lf 10134560903) (lf 1117010363385823299) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260750) (lf 7084369473998944649260) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2056415) (lf 1130538757541249062) (lf 2056415) (lf 2056415)) (lf 14093884496544902529118)) (node (node (lf 783713206245908618) (lf 11678122030) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1007679) (lf 12080234548) (lf 1007679) (lf 1007679)) (node (lf 1925351) (lf 1153012773199069192) (lf 1925351) (lf 1925351)) (lf 3227941)) (node (node (lf 1286299) (lf 98966515908636) (lf 1286299) (lf 1286299)) (node (lf 614467) (lf 17046683726) (lf 614467) (lf 614467)) (node (lf 139104127639757) (lf 1044949469739221048) (lf 139104127639757) (lf 139104127639757)) (lf 3277175)) (node (node (lf 127005338443943) (lf 136350046027806) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436465229) (lf 747682759824424974) (lf 5436465229) (lf 5436465229)) (lf 69827109511255) (lf 1597608))) (node (node (node (lf 11342520453) (lf 1144052852273938467) (lf 11342520453) (lf 11342520453)) (node (lf 16308920467) (lf 116559775957036) (lf 16308920467) (lf 16308920467)) (node (lf 6241755165) (lf 138002668585028) (lf 6241755165) (lf 6241755165)) (lf 141304224751841)) (node (node (lf 12013707411) (lf 105562780581952) (lf 12013707411) (lf 12013707411)) (node (lf 2056347) (lf 116560447045686) (lf 2056347) (lf 2056347)) (node (lf 6778560549) (lf 1153049057083326472) (lf 6778560549) (lf 6778560549)) (lf 3391797)) (node (node (lf 10671546511) (lf 1144000075715428380) (lf 10671546511) (lf 10671546511)) (node (lf 581701) (lf 139653010145376) (lf 581701) (lf 581701)) (node (lf 140203773452463) (lf 140753058463812) (lf 140203773452463) (lf 140203773452463)) (lf 3539327)) (node (node (lf 1044928033423917192) (lf 11678318638) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8929188018558074372242) (lf 738675560972320788) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 136905775308983) (lf 918829992434565166)))) (node (node (node (node (lf 1335443) (lf 1144013269854871604) (lf 1335443) (lf 1335443)) (node (lf 4094009357) (lf 136350717116494) (lf 4094009357) (lf 4094009357)) (node (lf 135804116164807) (lf 936833944711200790) (lf 135804116164807) (lf 135804116164807)) (lf 8121131065)) (node (node (lf 112711552835723) (lf 1144001176435408926) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857884217955877012) (lf 9371810776238875213870) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8523603999) (lf 1130538759688732742) (lf 8523603999) (lf 8523603999)) (lf 3178761)) (node (node (lf 117110136348821) (lf 1117010364996714582) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091053) (lf 9150539929242110165056) (lf 16980091053) (lf 16980091053)) (node (lf 16040911047) (lf 1153035863883120662) (lf 16040911047) (lf 16040911047)) (lf 3457357)) (node (node (lf 1400995) (lf 94568603549726) (lf 1400995) (lf 1400995)) (node (lf 5302231115) (lf 1062934733338279944) (lf 5302231115) (lf 5302231115)) (lf 66528305913909) (lf 783715955829489692))) (node (node (node (lf 11074117765) (lf 963886874261880899) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 1144050656069271672) (lf 7449468971) (lf 7449468971)) (node (lf 8120967253) (lf 1071946881670430756) (lf 8120967253) (lf 8120967253)) (lf 2056435)) (node (node (lf 25840603750411) (lf 918828891647868972) (lf 25840603750411) (lf 25840603750411)) (node (lf 1107989974220161190) (lf 138550143057966) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1153045214564942032) (lf 1130538761970434152) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440925)) (node (node (lf 100615985488019) (lf 11275567132) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114341567) (lf 136353133035596) (lf 17114341567) (lf 17114341567)) (node (lf 7449960523) (lf 1153030367398641702) (lf 7449960523) (lf 7449960523)) (lf 3309923)) (node (node (lf 125906229502117) (lf 954849988058923038) (lf 125906229502117) (lf 125906229502117)) (node (lf 8707854109071898132620) (lf 936833944040112140) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 136905641074869) (lf 1144003926154002462))) (node (node (node (lf 11208351879) (lf 15033172035) (lf 11208351879) (lf 11208351879)) (node (lf 20401471532) (lf 7527136367765052981292) (lf 20401471532) (lf 20401471532)) (node (lf 1728667) (lf 108862053597240) (lf 1728667) (lf 1728667)) (lf 141304358953199)) (node (node (lf 114908697059469) (lf 864790094165835828) (lf 114908697059469) (lf 114908697059469)) (node (lf 1548459) (lf 9150593965840568942644) (lf 1548459) (lf 1548459)) (node (lf 1990891) (lf 891787497708224520) (lf 1990891) (lf 1990891)) (lf 3211559)) (node (node (lf 1286173) (lf 864776895597117468) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 9371954912317672259668) (lf 1728707) (lf 1728707)) (node (lf 139104127590573) (lf 936857579513495620) (lf 139104127590573) (lf 139104127590573)) (lf 3219847)) (node (node (lf 100617059360903) (lf 783720904437121068) (lf 100617059360903) (lf 100617059360903)) (node (lf 15034097868) (lf 85221681168398) (lf 15034097868) (lf 15034097868)) (lf 69826975162455) (lf 783720904101576748))) (node (node (node (lf 1006739467) (lf 819740903752515612) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864371) (lf 136350985551916) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832804045) (lf 138004547862596) (lf 14832804045) (lf 14832804045)) (lf 1157564759124410560)) (node (node (lf 29139004465171) (lf 112159850348620) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362575917) (lf 9371954895824997842998) (lf 4362575917) (lf 4362575917)) (node (lf 16443613413) (lf 1153003977508569102) (lf 16443613413) (lf 16443613413)) (lf 3211577)) (node (node (lf 1302673) (lf 123155772080156) (lf 1302673) (lf 1302673)) (node (lf 7047094343) (lf 698134917183275016) (lf 7047094343) (lf 7047094343)) (node (lf 139654017663150) (lf 9076734941847163109446) (lf 139654017663150) (lf 139654017663150)) (lf 95668451541038)) (node (node (lf 3154485291) (lf 1008905283852566580) (lf 3154485291) (lf 3154485291)) (node (lf 5704818709) (lf 137998641856532) (lf 5704818709) (lf 5704818709)) (lf 140204310323415) (lf 1008901980485435427))))))
set_option maxRecDepth 524288 in
private def p25259 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5640bd46538c76194a38ac30f0e2934c60318dfa9a4f0d1471b40bb8c7a02ea691c0671bd1345e2428dbc9a1f0bb417382be8c2f0fac21242378c2e053411b4507825a00821b7c6850b6e1a0a11bc61706de01646fe8d30846708cc16f823686df185c68b8d2300a234c41b785071a4e343c1ad86170822105c1628d369d47016c7034ea18a3e381a6d7c3411b5d3a3e2528e208eb3179435cc7590d7137ee0ce82bb1bf507460ca81d09cf3065473c4e718a0e39fa69ac0671bd534ae728806c8de7108474746a580da0884352825f0e5e1bca668c0511ce12b4623f840886df34c469a851906b6185c02d836e8dcf2b440c8461799a20e4469545118092144430b86e69c47124c71147438ebe1d0a74fc2a91c7e169a749c22109de0ec47494e9d8dba097a737c2af083a39bc7404d319d3a34c2687ce711a1d3a761bb8d2a8e071db438182d89d3714b42744e9981e60ffc01981069cff065473f4e8989f23a226f0c19d1bc11b9e2d385870bca1d64373440f8bee0b0a205c40b0896103a74bc5f708551bb622d845508491b7637686dc9d2b134430346b38eba1aca261c2ab0bc9130626184c1054e07422d3c1950b4d3a4e29e85549d23136c26e80209d1f107c2324e8d8bce13a23acc70b0eb107960ce81e49d17000409545a78a22169a744c5410ad13a1e2a0857c8adb14542be442d885a19241038db50ad93a1635e86c89d07083c17c4e81832a144c0e84e7f8482073a73ec23901b539ee26f85829cf3090c0e7442d8c92159c26f85c8885710ac229842c9cef019c6fe4e7587d610a2687c14f1a1d39ce01e81671cc10dc639786a4858b148c02d837085870b0c17282c48dc31b84356c7550d590dae1ad836a9ce3065407982a703a239be09586e30d6f1d2435b4e6d80c20dba150c1b702420a7615082dd053937860338de09b0f04dc253842895a3045424184088ba7174c568830d1495174e18182fd05fe29522e6c5f11c3915b62e984d10b9915ae2b684cf0ad5356e04280b09aaf16242e54621850a390230ec3410579139e273802084471874111861d1aad088e30f8d868357064c016822303551876310861d1ab539ae2c48e629cd3021406840b5810a02d2307c45705f1182e30584d90c1d079e0ce852503cd399e19e8df08e130b6438b87089ccb0ad43b886fb8eb61bea731c51d0cbe1822730c0850165397e0ae8157016539761f685928ea31d7c3a84e5b810a034a72cc19f041200822d3c2a903a106be27a81af0b4e395e36c87538e921d4a72ac26d05f1394e0ce852109d139462bf869e8dab1b543af86a08de31d5437846ed8eba1bb270cc0151c3131a61038250981f31a41418c0e9c9f0c041a74e4d88a2118c1dd4e4b832606aa724c2510af9391e28a852e9c8b1aac36b4e438afa081c17c4e41832a014415381cf1c7f0b4436e875d0df938f62e2864e9c7704dc253817a817712a41a58666816f02dc00580ba9c7311fc1dd4e378c7a129430186649c6b055419a80c302e538ce2e085af09d138c618685510c8d38be39a87370e2538b631d84810b6e194a715c33f0ccd38a60a9840102c5194624286508d1f18ec32786510b1213fc274468d800e1a3c3464e278a8e0e9a1b9c06506e5389631e85e70cca114c2c94e23895e196c211c76b0e610dce1ad84230a460dca710c3490cd1387e27e81eb0a6538761a286629c3712b40c84e198036034a70bc27505f1385613682be9c27384437f4e0982ae3822334c63d0cd11c063a4870097df0fac2324bed97de2fb4232471b8e5e1c6a708c75f0da9383e28c8e069c1b03dc17c408b82ba022a392c7490e49382e04480d29c131194171816a86db0d6c1b64e0786b60dba702c51f1c07149c1294dfd86b637f26fbc1b300411b1e6fb86c69c0315bc12b46cd8d2e1b3234ec69d0d8d37fe31e81e70a4214943344dfd8a4e0dba6fdc52503c937e60ce81e69bef1db43984df5821a04640104df389be172a6f8c20704ad37be23f84068e43124423683cf0d3a1c826f6c35b06e537ae1ad852706e537a60ce852703cd1aae3aa86aa9bcf1db439046b18e921ac23a2c7550e8937962c485c89bc718ec32847198ebe1c626f0c52703c91c8e35e87328d2f1a5c391469d8d3a377e39884ae9bbb1d8c3994ddb862636fa6ecc6f90eb61afa331c63d0cc5375e0ac815d01a537562ce83090c89374e10382529ba3081c2b081b5046114e626686088a6f14dc26685389b9f136426f85789b9b133426785789b971a643b34dc9811a152c6df4dc78ed61d826ddc3071b7537161638dc385da096a6e0c19f03420be26dfc207046936f631d831f0ac6194a38ac6370e2936ee31b84790b3a19126dcc73b069d36de38786bd8eca1af26dac1b1062e08ba37bc7650ded36ce1ae835f08c936c607e8595081136be1368dad840e0c5c17c4dab82a611e40b1473b8ec61c3a38ac4790c891606369857f8eba1b7206cc57f09ae160206bc0d70026036234dc69b0e291a2e345873b099536a61f584089b4f06dc0fb47638eca1d8a6d2c70d1b471db43634da18eea1b3e39b86ce8ed71db43b54d9f811a08d26cec3170461366e3b5876d0e191b0e248849513891a6634c86c2918b231404989049b33054c236830102c5365e0aa8495065605c26cac3a30771364e59f83d916a536462a482f308c9) (q (ReplayFast.packedGroup 6 0x32d463e821b06b6325c3e281ed1f370dec5cf4f9986b6325c7cbc37918f93e567c9821d0fe13e4e2698f9304421fc27c9cbbb176607140f481eb16fe0e4c5e047e182b605743f087df00413e4610e8bb29f1f2eec01d839316fd1ca6240831b0e513e3604981649f17074c0fc4f89823605427c3c9151f0b10fc4924f8389fe10127c0c4a70bee051421447118df61c427bfc6411efb151c2324f7b833e06741284f79892618e40a9846d0dd53dde1f584069eeb083412b4f738b62170c2744f71815605aa7b7c45b08aa10a27b6c3e7077933ce6b58cf306f635ea67bc38d071633da1cccd7519ce0e646bb4f6b8642193a7a8c4891ea13da6089829c9ecf07540f84f65869209662f784a50cc9095612c82e704a93d8e0e982c29eaf180c7ab4f61822a101a7afc1d31a1e094a7aec3490ccd3d6e23587169eb30fcc07d4f57827a0b027aac339093e196a78bc0fd1e2d39ee26c8e7a8427084c1454e01817a38027a9c5f10cc93d461908de28e5711d43954f4f8cee3d362dc864e9e97077c30e4f29892e3ca27a4c32d0cb13c163b48f049e8f0c242d186449e8b06c413782969e5b11f418f84a30cda0d146f186650cce15647964f3b81423cea7a1c2070692095a7a0c74105853cfe0d882969e7b146c2974f3b812e008279cc1b103e13cde22a83be9e6b175409182c29df7127c77d4f33863e19dc23e864e9e63046c20441758662126409485db02ea0ad4797c6fb0d953cb628e868e9e570fbc07d4f298bae1962793c49d018605d2792c22f1e4714040e34f21861e11e42a586469e3f044c14d4f1d8c9208c278dc1b105313c661f584269e2f165414d4f1580be0082366c0a704690f4636683d09e270ce432c8f119b4205ca787c52306d53c36046854b04693c2e2b8865a9e130bb41184f0787d610122cdc4710b361912782c59b0e293c0e6e386449e031bd43ba4eff867a095a77ec5e30cb13bee19985d90cb13be62918ea28387140c0e14ef7845e082c2b24ef589be1592779c1230baa0b02778c1d304a13bbe524857115053bb627e81c29dd729d4599809312e93ba627b802c9dcf13f4772c03b03893b8e76582851c253b8627d8edc9dbf011403640f781ee09e276ec5150c5214c276dc4a30cc93b660308ea08e83017c3a041a9850606a276bc1eb038d162e2c5827889db13b40164dfb810e37ea76ac6f104bd3b4e26f84cf0b9d3b460248e789d3307ac74c4e798a1a39e2765c2851d953b3e27d86290a5d3b3628c8e2a9d9713d40d64ec982360a6a763c3a30a913b1613682c09c27384c1684ec380c63a62760c52703c53afe35380949d7b0ea41ef402d805a086c725403380660a0c0d641d180a20a9c0e84ebb8a06071a75cc26d06820b0275bc44908513ad62668e069d670c5c6df4eb1814e0ef2757c11b1b513ab609880fa9d5709cc1604e998a3613f4504c1e503c6071c6d781c4924700cc1aa80f30d623a6248fc05b1c1d0f0e16182a714110ef61de844d0785245e48f89230862245a3a0c24f0e813aa61fa858f01f53a9e2d484e89d4b14940f14e81841e13a2738c51509f214c2737c34505f139b628f8dec9cbb1c1435d470188f6101a087c10f01f5001e38080068d231a4406246e184821b8271ec41519a11d6e3ad8236954f2a9c0948a8e9c7707b402c807a9c6f23b4094891c8d5b067429081e5004209cc07d46918d5a1a42718c47f1c53101c22d83ba8eb71cfc02d873d0eb537fe2898cd086db016c1b64dd580b61cf2457c8a907b622ba6e2c5150a65364628b85329a5b18343038343186b12a40bd473581e61cd23b6c3a501151d966198c3508c91d7e1a08dc48ebb13e4299475b872a0e246964757809e39c23aac21504fa1ba23a7c6350b1218ca3a4c341057d1b8606286e1039d1d0629081e28e7f0e241be8d288d631ac4003473d8a3237b2216c4ff08591cde2368e28835f064c0d7473580a639ba397c19d1bfd1cb63208d908a230aa428844c180a21302395c6371c611ca631d8e3c82c7054c0b1417382aa05ca0d4c193035106b60c981ac82cb054c0b2416182a605821b1c35506c505d60aa817482e305540b8416f82aa05ba0e6c1950399073e0ca81ce8cbb18e432e46598c72196232bc6390cad1c5e31b8dd48c8b18dc32246478c6e191a32dc6390cb51b4638b86d08d8b1c5c36246f58e6e1bd2385c7370e691a4e38586928d5f1c2c35743a18e5e0e8234ac72f0d291c7e3a7871e8df31d6c37c46eb8eca1baa374c7650dd11c163b687048e4f1d243ab42058eaa0812135c75f04d51aa63af86a88d131d7434444cb8e82132a38ec73f09951c1e39e84ca888f1cb422347058e4e111a37ac72b088d1bae394844687431c741d042d98e0e0b62374c70505b109ae37a826a840b1ba410246938dd60812003c693000d1a4634880068d131a2400346958d2a001a71ac0531d010b161ad82c49c570d6c7364e278c7e39720d5c4f10355387e0ac8e3a9bf70d7471346518c7619426f4c49d1c6936f631e8e2a9a6f146c70f40fb82b603ea2c9c63f0b25198631e86608ccb18f433246678c7a199a0f1c19d03c50e9e1ae83a682d7055c0b541c9833607220e3c19b038d070e0cd81c2838b066c0e245498c821522327c63b0c9d193631d864c8c9718ec3254279834209e21fbc35f07ed07060cd81c082f7) (ReplayFast.packedGroup 6 0x6ac1d587f0835703b41f1402385c20bcc11a87a1017e011c072802307622e42011c047017e1e8417082f3046a039412f8ea1172a088401183770aaa06ac36b86ab053e3e645c0429f80fe025212fc22105c20bcc11a846308a20efc5cc83af14e103965bf803b00722eec7c8838f1782039428a8ecf179903965d88bb317760b8422882ef08be2f2c14f840d01c9011e05f8047070a3a845de404b9c1e2ef2023c0bf008e012c1c3837b18f1012e7508c93072631c2023c0470f42383c278802d0db60dc4011825f009601b212fc39118e1011e11087a100460b84179823508c6114422f804704be13bc02084fd036e0f0429e85530762316c622804900da1a7c2bf85a7190e162431284070b9d154e0ab8947149a114422f87ad0722300229ec45108c60f04170815708be194c206853d149a251c5398a6f0b460414606453d8762316c6418c01050e2942277c06b03e1097e11082e105e608d44f54047844202fc3d082e105e608d4231845105de097c023804109fa3bb41e0829b13c63b741d88c88808f14540f2874117aa01fc023425f817e07ac12f815d02b2093c06d425f84421e840118bd500fe097c0118ede808f0884011804704bf1a843548095076230ba072c4030512293a05fc2f3017e08e43d082e1046a0394011855304be2dfc01d8bbb1f222ecc277853c84bf088412f86ef0e86384474981ab0aab2e4401d8c2e8aa7118c2288bc9174608841e08c8107621fc229ece4b04c33b5436b40e585e60ba405f825304ae1e8411c802301ca1a945dd837b0a790396025853d04c2039464c453d81ca2ef2130c22104be1bbc3a18e9318e203962938e2a817f1e8417082f3046a1b947c880bf107203945c3826117f630aa130c6e5107203945c382e105e608d43d080bf1f2205740ac853d1bf2011c35186f1148a0982023c02308c61164228845f00da012c0238765182604f46f5453d8a4e146c6198387186d098606d8bd481cb161417082f3046a1e8437280bf0a7a3e4427881ab0dae1d142aa83af0de229142a9825f04c2090c07283a91f2205740ac872d01b62f92396c2e105e608d41a6864302ae11641748eeb1dde19a439786670be212f434340e582ba05645eb8c4b01ca03422c2c83905c20bcc11a87a10dca02fc7c8845108b2118c22f872d00462ecc5bf84f11c961b4c2bf85851da22eda2c2c53d176613c40118e4b0db60dc43698193001e004417082ef07362f0428d8bb917760d543d5868b0b0a13a427d8bcb05320a1452847ab8a162ef476687aa90730b8417982350f421b9405f8f9110722ecc278853d0046392c36b87450aaa0eac6058baf048a01dc4ef4c0b82ba05647cf483988a2118c3d083c105c20bcc11a86e5017e14f47c8815d02b220e427881ab0dae1d143788e930aaa0eac5228f9f17bd2916122825e907305740ac8c2f076229144f1824500ea03445ea47f180e622fa05fcf9108c611445e48c3f017e0f0464083b113c502fe5e481ab0dae1aac5e4802308c611440ac83c119020ec45228999017e01dc5d140bf88c61164228845f06f60e4c04a8c99196e02fc7668bec8dcb1e8417082f3046a118c0ab845108be01041e086e519022f2460583b10442251c4f181b7149a1eb6082840714dd1d1e28d81e28dcb114423183c10f4200ec01182e105e608d43a387f116fe1b945db81e30a361eb23f8c22113d51d1e020803b004606dc3f882210e8e2e4441c8c4517f7090c286804904be1b740e7483983d60e6c63c47478442055c1d884ef1d2629144a38a4d0e8e090c38d8363020a2fec5c181eb0726301a3f8c03b00462dfc3728bb703d61eb67c78bc08dcb05740ac82430a1a01240e786e506e2036c3d5cedf175d1e8617082f3046a056c174815d10721eb40cd81a30fc600843d587a104423e4c5e48bb704a6090c40447a186b6114423183c105e6055c1748bc5198631f464b87f104a6314412187f901261e823f8c1e91f351eb641c82e105e608d40ad82e902ba3e947c887ad04a606743f880208f5b3e440ad815d0fc23e8c3d68cc31876090c628819d1f3a00823d6c7e102ba056406d815b02ba3e540ce87ad00413e8e3f0815d02b22f2412280db175d3e467d18f9117893e96231845107813e8e10d822118753e567ca82450482314a7cac46308b2114422f8bd704862fb273ec15d02b2036a724cc4504822f7a3f1c15b02ba1f8a41cce7d05c20bcc11a8f9508c6056c228815d0f5608741108bb3033600841e08e49075620e2724c22106b62ef45dd8e491f420dec5bf4e4989c2136c3f4c2f305d239223f1c1c50336134c01047ab85c20bcc11a8f951cfa114423183c10f56375c3f180e507551f96195834e8fc7056c0ae87e30fca00821d5c7e9075e0eac5dd47e9977e0ec463a47e781c2375a3d5c2f302b60ba40ae815904a21f843d680210fce1eac7d187e28f5b05643f487e50f5a3e8e0618bdf07622eba7d0c0e31bad3e660728dd69cfb056c0ae8bc51cfa00840cd8c3b04360b8417982350fdd39f617082f3046a3e546288bc502ba05641ad8c7d192e00bc28980531f3230ec10d84f71c9639f43694f9986b6325c63e84d3038a3e6465a81ef1f3539f62bf8e7f039e39f45f54f9f81c603427cac15b02ba067401084d31f2a2f1463e8f9d187607140f481eb173e0e4c65a4f9d9f32))) (q (ReplayFast.packedGroup 6 0x134c2b44261805a036c0ce815b02ba0eb40f6826106b60dfe03b802084c30dfc13043ad875a13b41bfc37f071631c2276c0db00ea148470343ad8046036c2318451077601d429081e503c60e2463c426198f20dd464941e38a42150422c82e909f239c4346856480eb1b941308745005a036c37281e303d2098417082f3045e118c22883bb1bfa0eb403a838b0d4501d6231802d01b611440ce83bb0dca078c17082f303d208bc1308dfd00461bc403a874111810eb66498c37196e31e41e2821b075a29b2130cc75071e32920f1c6e5005a036c0ce815b02ba1bbc0f18bbf194a1e041ad8ec1004208e401d823704c213b23c0c6e503c6329463a874386f2323a0f1c02d01b60bcc174815d02b21d0c01d81ab03c51d0e01680db0dca1bbc17982e1045e37f43a1474597820e2c5dd474393ca1d063a083750716324a3a0cc71078a3202378c15b02ba008426984e10ad11bbe10886f10dde1a92378c03b0fc51bbe351838b1782086c61b46e5805a036c17982e902ba05640f6851b03c7078c12b80e101a51a965df821b046d1a8e3778bba81b7036c6eb80db01c200b22c2c46308b2114422f8bbd04361d9206dc2f301b6008c17482510b0a3e542b686a307163922351cbe7048231322b6c5410ad9161637882e905e6094417086e5045e055c2c287df0f3e024c72687f68b0b036c17482f304a21614016846302b611440ae83bb0d461a9401046f185d20bcc128858501b600b45de8bb7175e0904378472d8cd6193a378c6a50356381a352c46308a20eec35288cf07ae2342352c07513e20f5c4f7458581b600b4179815b05d205742c286a504a21bc45db8baf078e09044f887fb11a201d401046f185d20bcc352825105c21b9411780db06ea30bc5ef8c4504360f1c1208a468ddf086c617458589c20b8417986e5045e008c26985848dcb036c016802308c60bcc0ad82e908a205740cd803b077606ac01086a30d4a094437286ef1d0e3e52377c7f90ffa0eb41e38bde8dcb2edc5d783c704821ff2352c7e700591a8e1ad802d177a31c41d6878701c20d6c62382f305d209445f082410ff1036e016815b02ba036c647835b0d46066c01d80208d471a8c6258bbf005a0bcc17082e9045e08dc10d80e104a22f9412089df00ea1f8206dcc4b005a1a8c3528bbf005a036c01146e182b605743e187c500411aa6117856881b7144c029815d02b2036c5f2807f1cfe1b8436f83cd1c2232ac2a0857d0a2a06ac652803b09da08da352c2f305d2038412846a39bae312c5df802d05e6056c17082e902ba09445f282410f021dfc010803b045e08dc10d88b88d3f0a144f0468b83e214ca2cbc19d03e1161672685688b0316a42c9453b87220e5c63a4531897e0d4c0c84045809234ac73c402d808a00b45cd850b872231e2016c58500460bcc17084f9005a08bc2988b910a76142c350453b97460bcc174851b0a32145c0d58b8b04a601041218b8317522e545c8845908a2117c212840707fe104c556450b8336056c0ae835b0a1514c60ae815b05c20bcc016822f0336008c27c84f106b61464285c021036614ca012c02500522eea216c8d711f606be12e88c2812b37cc2b3402d8d3e16145d18b7f05e60ba40168b8b04a6143473e8b8100fe013c37083cd1c1e2e52016c585004613e45bf81af0ad6159c29d84d702ba056c27184e10042142c5c8802d0a6605740ad802309f2159c27184e10042137c0f58043175618a421681210b9500b61d4802f03c639f40f58b81170e01fc10d84f7005a391404a450b97222e8c17982e90a62142c5c08257048a1602285c3a91d9a2e54285859703d61a8a2cbcb8d174a13cc017835505c20bbc5c382990326086c142802d14aa1b4c36d868b0e36165c1b14581974a0b8417781e303d62e1c5c6829904360a14521453197222e942798ba305e60b84174845105de117c5c58253048639f45c0804f0a6201045c1840d0536100c5c6453197162e1c01685811cf106be5c88ba309f20bcc17481af0a62094c27c85311716090c5d58649171a066c5c8845108be2e9435186a5008206dc5c1840d0807100c1438a868d4b056c0ae880900411a8e17082ef1dda1a8c3f1453185c20bbc28d81eb0a623bb43f185b90d47010414d41af970e1a8c10d8643005e2e345d586490d4a2e941428361035d1a965c68b8705c20bbc3248ba50532161c1428ba90c4e187c52941cf8b02073a351c4f7005a086c01786d70d560a7c5c08ecd0d430ddc5ca469f9c1e13c2346c5790cd63d4a2c2cea109e2154e5ca853d86ee2e42278c391070a31c2022c04509df3a841cd84ee808b0e6c0228b7f17462e1c10d84ed0dae1bc45228b8100da13be1c18b94808b0114273c38f172101160ae815b03360e4c1c38bbb18e20d6c010804500db0bcc174815d02b2036c7018e2a808b0104600802519020bcc0ab82e904ae2f7c03f8045048a201c4fb8955100606dc54580ff0d1a1a8403643ab8a82394a1b8c1bd045d097e0ad815d09ca139a0d5c15b02ba3a4205fc2a913f5008e0118c7d017e03961bb8c96817f3a8401187a1017e2e7c01d8c3b1f2231f45e28cc31dd21b5c3788e0f196a0e2c6548a451f422faa05fc023017e31f2023c04718f902fe1c98cb5008f383c1bd8c9680471e8417082f3046a02fc023802308a2118c1e080e50442) (q (ReplayFast.packedGroup 6 0xafc0a483b71cd208e405c88230a16306c1bb8c188a17142c15382af18d5142e1be8c46876f397c011815d02ae02c42ad83818fd200a21bac0a70ac9097e0ab815d045a02c205ccc4b046e32bc6318c1f191e32b4287862080d70bcc17088b9114607bc1174029805232046558375193100a67ca82f305d2094c014404581d2078a012c02509e100a60ac80d711a20e0412f83cd191d0096358850b00d6008c17982e906b60e3405c802d00ca018412880291f2a009407788d1008a0edc1cb8caa876f01ac07782e905e6094417782bd11960edc1e48c1f054e318a1dbcbd1054e2f6a022cc4b17ae0f24629402586b61ac41c6802507223112012c50b06b61ac41c680b9005a018401182e905e6094401480250722011464040b98a76008c35886aa805314647434025804e00a40ab815d004a30bc1db80b88a0b07ac28245e7802e006427c85410a2a13a4297857908b20ba4177845f0bce199476785928dbb037472d46b18d6213c2352c00f002213e417084510a8213a42bd86a509ef15940568566806713dc01946d78a320024016803f03e21d72358c0091c1e142e1cd850a8d5703ac0f146a9833600fc010456989fe15a205cc22d01711a9635486a50d1d1aa622c82e905de117c2c986490cc91a962a0865f0af51a8e28f857c8a0b00fc280822d038913ae073806f0059092600480370059078e1db8e5e839f09241e68aa7134903960ad815d09c2138c010402398fa008c1c88b9e808f09041538edf1ca20732011c02300b60392011c02303c632a40758047196a31f40e7803707262e7a0e7c047196a1a8c64b8ea1198614141ad8c7d09d6056c0ab815d035602c41c680211c560844628819b17d630ec0278249006a073a351c0471f2e32d21dfc2f305c2055c0ae80b3016e00fc118404783c632a41df8047173d0efe1df80230d1b03a41e3c03700f50efe17982e102ae05740f7802d046203a401b80b0871b056c0ae819d00ce00820f1c3bf18fa0f5422884630772078c5e283c7071a2e7a1e3c2f305c2055c0ae8037046202e20e7c1cf1c950efe1df8397173d0efe1e3805b077d0f1e0f18bc5007e066c0ad815d00420d6c1dfcc7d06ea325a0f1c3c7173e0efc5f583d5011a008c03081e2878f0efc5f5808d00aa008a1dfc08d0d1a2e7c1df83c7192e016c01143bf8d46314405e83d508c6114404683bf05e60b840ab82e9046a094412089531542024c52346a38d1a2e7c046805900451a361c68c7c8aab127c0b9453d88f20c3c32344ed8252178c61243c59b4a0d3a1c0c25f07920f1c64c437f80ce3b021b5c4790c8d097e231845908a2117c5f28bed078a2f820f1cc97070232a2025c02d00962e040308b9500be2e2c02e8b8508b20ba4177845f171a0af41538427082a2be2083c2431529036e1218e9d1cf1012e016853d172a019c03282e9017a0bcc1288b8b0482012c5c28b8b05d20bbc5c68075857a0a9c4f6406d8d62041a025c02d0a7a2e540338b8b04820ba405e82f304a22dfc170804b046a2e7c1108a488097012c27c853d172a146401680650a5e146422c845f06d62eac3138428809700b429e8b9500ce07e2017c5ef084900b6011802d01b60b84179802f045e06cc0d581b50336097c0f1855b09d20d6c0f78260805f00b406d815b02ba00bc0cd803b03de00841ad8260805f00b403a80db02b6057401786a301da1dec3be837e805f012c01781e309da0ea4774821b0dae1aac14f806c89db118c22c845108be0e3c1bb8c371c1e1d92036c02d00ea3e845ef814d029e117c0f18def071e0ddc27683ff0aaa09845f38ea100d9155601680db05d20bbc0f682bd1c1e306c2c28c5f188e0a9c52c44ed980e2f3c7668c0480972eec1c7837700962f021d6c42906d9078e01680db00ee078a130c3ad071e09821d6cc71070631e2130c3771925078e0ad815d03c6134c26a802083c7008c01680db05e6056c170815d03c60084270826103de1aa2130c15d02b6078c01084e1004615a40ae815b03c600841ad81ab004600b403a80db05e60b841748211045e07a413084ed18e231141d682531902302c121855517bd098617982e904c20d6c6498c4d05e60ba41298cb71816090c5f38555879a1ff2276c35b05e60ba4276825318160de46238be119321d5c36e8a4489db06ac1d6c2f305d209867d082511d0d078e01182f305c2066c27186a881b7036c03a802d05e60b84130819b045e1f0c35181e304363e840ce8bb705d23dec5d782410f8d078e26e819b1c0e078a130c2e105e600b4130803b045e036c03a83ad007203b42768bb104362282276c45f08a200e4203803b09da0e3c35144ed85c2055c17789e7126a041414b89e0875b00e401d806b08a2117c2aa8bf701da101c1ff88aa84c3056c0ae87d70041078e1bc8c3281b7036c63c802d00ea114422f80ed029e101c60383ff1229036e03a802d00460bcc17484f90a66145428d825318163e5417982e904a603b446b4075805a008c231845101b60eec03a852104c20eb465281ed03c607921d6c02d01b606741308c7502b605741d6803b00420d6c3a143ad84c201d41d6802d18ea008c2a0846308a20eec17982e108be08bc35286e113c600e41b0856913ce13fc20643ad805a036c0ce802300ea1504231845107760bcc0ad82e102ba07a411780770042) (ReplayFast.packedGroup 6 0x8c25fdc317037a2fea61dc5210af530de18b85c30abe19325d8c5d502462ec261ac56f1ea930ce1878daa985f0fc42f485ad13bd30ae0a6842a975f0ce424f8baf1ea930961bc8ce897cb0ce45f24c1f84da0af2403c057100d30060468c0097330c3c23c8b989837145c3344c198302035a609c5170c1130361878dab0d8a3c121fbc3f708c9302e24c83390d1604a45d74c078ae22d32602c0fd02a1300634c836697170c3c5c54bfb806e08ba5f2c20704a2374c05e856f17ca15525fbc25704a214845f6c05903c92fae0a7829697cf07ec0f9805903cd2f966d08f54979b0d245e64be18bee051416043af88ea0ebc3234b8580c610aa3d0c26d170a36bc31f87a097bf395c2d24bdb860619125ebc6030cd11e861368daf068219043d04bd58b7e2f4608d829c979f06c41194bcd8aee15d44684bcb8b7a06e414e424b8682056409a84ef05f2092c0a44bc99b661a3a5e2c1b705392f061a4857704a62efe29287fc977b17142054bbb83a613ba5dcc49b1e152ede0e982be97671fc43bb4bb18d562ebe6d0817097571aac7798170974b112c22d83c0954f046c1378aa6974705340a48190973f068446a4b83865a2e0a5cdcf551c0215525ccc6471b960d9a5c6c4491e6d2e2e3b186bd062e11e435483670c8e0bb47864b878c82082c17c4b85862e06fc2de829897071d843b48b818bce1fc2283c1330a0d2dfe02a807a8c0302bc3004aad829e0a72553c12d1e552a860918e74950f056c1378dac94ab11e41878a5502c5279606789e494db350468f82a71ab9047608e8f7094ab372c38a4a3194aa28c252cc05b02a129561668a0a94a70bb41294a4788fe0ee2522c12302a1290e2a0823093f70c5c1768291045d27be0468366919f0bb416f82f3119d279e17682df05312796066802093c7042c01049df84e2164a4d2c299053601040e2486190ba2184274495384e216b471249358bde3a3a46ac26f0041234618b8dad1b8209c427447c388fe1f0c2024601890e05aa2fdc6010bf5096e106825a919f370474082f891730cac19389b29157017c0f248a184e20be243ac4d1099a183241cc0630e5d20262c684e8900f01540a447fd89520d2c33447fb8aee13a22fdc5fb09d11fe61058ec68fef0c9c6dc47f18d360d3a3f4c71501fa1f9e2ca840a8fc70cac0b947e18aea3b1a3efc31d015e36fa3ebc34305f11f1e09487c5893205c23e1c45b07711ee608d840a8f5b06e40fd47ab84da04d416047a189d21e7c0f082be8f3f17ac2fa84e88f0f06c40fd4781840e08c2024c6391c45011e02480468efb07ac761477b868a3d5a3b2c3eb1ec11d7624f8f128eaf0c6478f41a9862e3c6a018c03103511d160278e7e84d706641354693832e1a4a102c19704090e861ab83a08dcb0c2c37246ab893e1aaa345c3330d1513ae18d84ea86cf0c3c1b3468d80b61a32238c4711e8d1d0e27e8ed6871b0d6c1c6474189123daa378c1ef1dcd1bbe19c8da30ed6127c35581710baa048c21446e588ee3e32370c477069e36dc7c646d7893e1d846d1876b02e61ac61228f548d570ce432c46a9861e11e435e876302c63c5c38a46a58636046c2e2829a8d43074c30e468b892e3bf2310c4a3068a19922f3c49f1b461dac0b882ab0cb1161617382db0461154e254834b0cd204d47a0814880db01fc015806c8847108c32c453b86823bc2298c4a906961992285c5bf1e61141671784ae89df04d41a182bc89d716e432644e785da0b740d882308807094c12b80851e290ede18b8f0905310e06181859a86cf11e40b242618bde18ba12fc5630ca1092624e86650cc20c942b783d102e5078e2f68e8c82930d2c61a40df89fe0eaa05cc0dd1ce501ae0bc834901ad012e0ad815d0d5100a62a0851f0af100962db864e80470094014802317320e245c8402380d6009401482f305d202e40118257009613bc5cd404b817200940148e0f0aa5008e03580250052012c01180df0292146c28281e30d4a1aaa0f1c04b17222e045d1824517561a845c68b910a360b8422882ef08be0d6c1c6803d1d9e2e0c203829708062e920a4c0250052139c5cd40df804a00a401180b90aa62e441c78b9b06b6056c0ae84f90a321b5c010819b0d1502e601480250096008c00486aa80d70094014804b004601ac00480b901be078a05cc025005201ac0308b9506fa2e62035c0250052012c0ac8e5b004a00a406e804a808b0114647838918e101161bb837d18e900a62758029005a011402d8260808b00a4016805b08b2117c02b842705d20164179805504a2008c2f38f95008a07bc4514045805a016c02a82e900b20bcc1288f9500d6235446883670b0900a61248023008a02e40d5805b00b201541308515005102e6011824904be02e40a4807b04c20d6c1c681f28293092472f802302ba055c058855b008a016c02c8055070102e61248e5f004605740ab80b10ac214cc03880230492011472f815d02ae02c42b0852f1d4638ec0ad845905d20bbc22f8159017200841db8627084a0afc0a485310ce6142a298c15902b6117c22c842505d20bbc15f8149076e055c0c886710a1705643dc8855104a13b443a43b785c2055c22c82e908a2056429840b985c2055c22c82e908a20564298802302ba055c0588e5f0ac214bc309825f02b6116417482ef08be05643148627084a)))) (q (q (ReplayFast.packedGroup 6 0x124c7a44fe785ca0b6c14c4c938336324a7f2c4890ca53f8e19680489e1302cc0de8f091c45043e1f7810e8faf05643eb46e186161b827f0c22d1ed13f7e18081649927067c11840b5992602d27eec54b00453ab61f98eac9fb711a42338900983f04f460f4cfb843a086c67d4fd989f613f414c4fd788da11a4233896c85270c5c1494fd586363dcc3294fd3890a0ee21fbc26f05e209c41fb45978336165a34ec4950d3a05ba7e8c1b70085028e0518020821f09bc0874ead84de3ab27e7cd3104a93f362e3829892e711ac236846912e53f2e2358469120d25ee235846d08ce25ea4f1c03913c53f2608b80429f8f0c0417f830312a13f1602d803b00f52dfe01d8b7e9cdf18f41368e6e9f8705dc0a84fc1837e13ec1db4fbf826e109a6e0c05d00be307a46acdc111aa0be248bc70b095d244e2568917087210fc4894fbd89b213342e44fbb80ba01540a84fb987020c0c6dc4fb7892a0cac363c4af0d8e05ca58fc441087a2c7a742c997059a268259cc46b08d2119c59c4b9b8ed6368c10383411735284e03c852b142539167398e850f8d16ae2d58e449daf120476b4f6b865a0cac4ea421382a604141098e728b3f1204719864e86d70c3c35e876306ce0dac0468f6a851b167c14641398272077c1614d0f9cb605aa316c4f909fe18b2509c1db03f11d9624187649417074c687853a80c7018c6fc42b9941627fc1648a1281f30ae407c4fb59d76071c280864c9f67002c00480d2901336cc40484649f6309e417c4faf8abe16d43264fad8a5e07ca7d5c4a51eb903e607c8fa69f5306dc03b81f09f4f163c13c4fa584ca0ad619882b49f4712042024fa1850608da35fc12f0d7d3e7e2df8ec89ccb04a47324601863a18027cec4a71ce93a761a08e9c9f3709941464f99862a00927cbc3030c8d0ac611d82b098fb13342808c7c97630d040e98339093e1a845d882be84bf0c7c12f471184ca0c9c734871105653e560d98ef29f270c7c2d4864e9f230c7c17c4e7f8df21b226d5ce7f1b553e3e23f83c0851b0c1c1468e729f1b345c2b1865f0bfe1fe47194f718bde39d27b5c54b04653d863018e749de702b41174e939b921c3a2c8c59107e609e2717c31f0ac638bc68b4b27867a0c4c7494ae98bb231e2565cae915962b7c5634ae995d22b7c7794ae9964e0b2c5744f5784ea0afa7a9c1d306822f927a5c1d30682374a5d9c32d17650fd61fa85929e8f09e42c786309e8318fc13b82f89e6f13742718578801b006c00680b28937125c24d8b469e630bf47854f2f8b6e345a76acdab0e2a03f476a4f1f9ce6372c2384f17861e3c5a78dc1b300ee07ea78bc76f0eee1fc637c87f09e2b066c0ce81f2804b12040124c07980e2dda146c10505193c4e0d980ad0465301e6038ab89e2300dc0594f0d8ec21aec1838dab05021c52785c32d1e0b0b3c1a74efd8e1a1dac7944adf85920b3456f4ef3859e2bf2778c2190e053bbe0f18ee7890a3b9a776c49916d53bae2db862e9dd316243044ee78aba16d43254bd7868a2f5a753c4850ca2193c2ab855d1d4d3b7628c84e89daf16dc3254c5b8686316a126c1d30a760954176824c9c97392c29d4ed58b2a36a2529c16f02463d8c350865f14a5392e17686a08df30c3c72546bf84e61a82109c6bb0d7e1c0c37c82129ccb0ccc2f18e650d15025627f80948aa717c42a94ed183be094215bc2b704a13b0e6e681c69d8309cc17c4e9d9b461dac5d582ed17353a4e1038dc90ede1b245cd4e918bee04f4207837f08553a3e27e82329d1b16543174e838b7616ac3fd4e818076054273fc2890e2939f62dd86349ce70c1c239810502c539c63878e69864e0d3a6e4c30f08f21af43b18dc897370ce45cd47c786621f1a6e4c3671b92191a728c5170c21393635e81629c971af43b18dab1c930a1c38a42b58252126415a8f2f02e1172e27d85ca9bb30cf41a9428d9bb20a32722c5bb09d138be11a8231007e3aea711c03f007a0a5a63ccc790e191fee2ba87fa99030c6c640865280830a6c02082988bcf0ccc2f386ba9c07127c19c81709c030c6c2e284810ca537f619c85e68aab0ce42aa4121824237ba206c47f0782116c2064df3838a00ec14b4deb97561c3212dc4db0a3a096c0104d2b8792196a68fc4fd09f60a72661c56f017a095226fc4df09ae183265bc3eb1bdd32d627f856697672ecc32d424d8cbe0932657c19f033a094a656c4a50cd132ae7aa8339093e3c42641c25704a6017c72d41c5852e320c0e24ca98ade195a652c6411d05093612682be986b0fac0fec47f0809050e3b58c350c720cc40aa8da30ed6155415680bd0e0607f412b413f828604fc0104c99991e018c1284c9784da2eea156c333093e1aac1568170914318fc4504c93807a00fc14e4c8f84ae094429081e48e5b0c6c2dc872c97df11fc5f74be18b7219ac3a0411d890e0c6408e45398b1214e42e4483786862f8241ac835106e008208fc5bf0906047a5d5c49f0672368c3b58baa990f0d147a94c83852e140c14d47d784da1f5a08fc11f1b51320614c8501134931f60f981fb00b237e263cc76b0d552f1608b8bc498d7129c0bd4c638be20b0262fc73b0e29316e253814502f5314e291860898a314943044c4d84da1dea625c449080d306e28a8c1a988f36dc1a74c4580aa01641284c3f82723d2a149c2ed0526) (q (ReplayFast.packedGroup 6 0x18441cd8c7a81d32e4c027c38f0c220e445ce805b1d6a041c3088391173a016c01d8fc506b6066c36a81c7189e013c1c48ca6809f065413d835505ea118407180e917d22f0c045804f0042278c0788c0907fe01b2308c19b09fa1842083c1071cee1aca36ac6410c7e0d6c7f846b78c7e18f46294107820e1adc0fc46d38c7a19f40c7867e8d6f066c27e86110d67041c1624625858a1846320863f06b63b721d6c51903f10b161628b93070a31ca162c37707222e5a083c1e9058a05341d68ef905e20bac15e82f50c7e115c31e845d084e184428e82530bca0e0c6248c1d19360a9c08345e5870631821d6c2c50a1a053422b845d075916961c7839518ed160e53f8abd04ba2caa286c383071e31ca162c14d03de07a46278c6518420b1464a8513029e38f460442c583de07a4627814d058a090c1208cb91db22fa2162cc4f18ca30842c18ed9197214340a78c0919a2104420b82c5197d160e6278c6518420a9c17882eb057a0bd41288583197216940a78c090bca143466884110589179622b845d198212f45498429086e2a422c1c6410c7a160a2d2cca717d232e41e48a8e8b07147c2c1457f992a31ec1bd8b9c8a1f249c2a8890283eb145429081f489e70ff427985a4898b104c28785e4856f0bb415b44c18c7a2f32221cd910a6d0f8e18d847d1e9d0d8e38781d18d7a1d8c39b8714808f0b34734400199b6189431386131b221304000804703de07b46a08d3d1a8a349427983fd199e00d47658dd50db21b6c20887250e36110c1b184ad075203b41f440478c4e011c0e6cd3f1b8e33c2023c6270c4a336c0008d3f008e0e4473b8cd6808f35e469e8ce71ad234dc7668d2f1a0e009c76f86d51d95000630986270c4a336c6c881d107c6341c0278241098a34fc6738d6906e6346c1538047039a000437186b70256104478744c59af207bc6978285098a247c6b444c58a2639040a68d1a87c735e47668d691a7e07bc6998285029a38d41538d1a83a3184c313862519b636441c8837703a20dcc3e88cf11b0a07bc27983fd1a6600d41428ecb0da61b6436d857f0ea61c6c2d28363098a0ea43a28d0901c60f8a0e8c6130c4e336c6c8837707221acc27983fd03a207bc6aa8ccb19e23b341538051199209040e686df0dc61c6435b87251e1e10440958443000212b475e83628d67189c31283770722361448f8cf883a3184c3138cdb06ee0ff43598d331a3a0a140e846b38c26189c66d83fd09e60e443598035050a3b2c0e886d30db215fc3a98ecd0b4a33fc26287448d67189c28b8ea319a513061ea8d550fa207bc0f68dd506e6104426083891af234bc66e8d1b0dfa0a9c02886b31d163b8a260c3891a79074615382d10dfa07442bf84c083a31bfc37e87510afe074271ace3f1c6936463778d909caf395c1c283971b01395e67a837d19e11f463e88d81071235a26e3c3911ad135566aa8ce7071233d26aac397072235d269fc377070a339a3e8c36506fa34fa3e5c7cf0fa20b243e54d539aaa0ddc6a74d4d9aa20ddc6a54d3f9aea0ddc6c04cdd9a9e35e46978d1b1a7a0a9c14282d083a3169426281d0835b395c0d64aad9a920e4466c46ef8c4e189427e852d0dde336c69f8aad1a9a28a42198cdc9a9b17dc5068ce7070a35a41b98de11a360a9c69e4d3f9a7e189427e86ef053a189c1c883fd200d34fe377852d09fa33765ea8a2499b7189c66d46ef8a5a1bbc50049178926245c7a446ef8dde353266dc51719b91bbe313852d0dde145c50a8cdb1a7e28341648cdc9a7f189c28b85f71a7e0a1466eccdd1a9d34fe27e8d2f1a660e446ea8cd299b714b43778a150c4a102c31384f9201234fc2ea8cdb059228342fb85f1022a28a451d893f092e1c546e38f4899b7189466d4d4d8c4e189427c852d0dde402469f8a15144a168c6a98a0d0592336e6a683770722336a6a9c5f7086628a266ec3770722337266dc6250a2e354c7518cda99bb33747518d54a0133b5c325847d2012289269fc52d1471333e69f83771a7933366668377199d402e22d844d08090f1e1ee8902816302c41e35007829e33e27fbc3330847124c21146ef831e189429690070dde28bc21e8437144a30d451446ef831e402450b8475144a28bc1ee8437145206042f783eb1fee26443778a3aa01310f451746ef880a112437750078a5a189427c8627200e28e2699cd3306ee34ba803c3150c99401623d8da89d9309b476450038b723faa777c66b1dae14c42ab8eee9f3319e47cc50018692198a7ffc46d11113b1e2ab8ec69ffb15742e086529e530ce47944faf85fa3c12735c30702c52ef608d8bbc995f0c7c7d7449b8926126a5dcc6231cd51f8610787e087eb0cdc5dc427784ee0fd2179c2f30046152c1708234880732bc20143c382460f0a546c3331519311e1808c469e83056c7a046d786521b5a7fdc30d0c893fe618581649d2f04f474b4ff7892612544c94b5b886e10f45ad4fc9837a3f22420c437087a2102623cc4702c93ab60858eac93a3124c24a848f13a1227e2498495113d372e6e5872a9feb1af41b3808d062e08d417686a89b3f1aa41b382ed1b3d393e1958e4e9fe7165c29a4ddf8e6612ba058c013001202c2377c6ef1bbd3fc629384e8944710f421b8a229fdf116c22684089fdb0c2c0b14feb8636194a48bc9170ee9108e21184ae9fd3) (ReplayFast.packedGroup 6 0x13c61883fd188112e617a84b88977037401644b9809e08c225bccf7073112d607e808d02c112ce18d8f4c89630c2c11081648877013c17a82e3046110ce1c38ce0882b19ac12f43ff87b212ba1cbc34b04b10e560278a0886870d0c3d54389822a18021c1c73b0fc90abe19682ae86fb0c840b5435f890a1cb21adc5b9058b0c6c14d42b584da0d1463142af85fa3bf4785416f84ca0b2c2ed82b481c736dc0b140db83620a72062c0bd02dd00d6341862e806716fc3dc40318ba218d2017c33d18d1004601a84db09a60d6c008803100660df401783951a9a14cc2978ecf03da184c3138d711a7635cc2c3805301b501163a686af018900ce019803501da0044018835b18e231cc02280338062004401a84db09a60d6c1ca8d490a6614bc76781ef03da189c6b282c50b4e34e2018c4db09a60d6c1bb838f071200bc2628534805f00c401a801981da0f9a008c035003200441cb807b005e038c01a835b00620abc6b4838f029a053c6c18d1d1a2a07bc0f683ff1a66333c219828300660a9c2208e12855f0d6c1bb83831aee05340a781ed1a36344c6ff8cce81c70d6c6a9402f886e10ec208803506be00c420a8863029e0abc2038867090600bc071443386b6210c0e78850872f0d6c3e8439586b60e5c6b083951abd0e5e1c1837d1ad50e1631180ba849b0d141264045808a0f9a162c35b0e7e08da03dc0ed00f500d61ad8035072e0b1426d84d3070a0e4429785330c262ab40e680011d9e359c6b286b30b0e0e441c2835b086e10f42888d3903d634a401384f51d960a145ef4397870a0e6c1c88d6086bb129423242af8b6e0aba01ac03506ba0d6c26d8377071e0e5c6754035858a138426d84d309ca00d421b8860855f0d7c7d1403590aa134c26d835b06ba0ddc1c78ceb0a5e33b41af8035080a11240008424806b134c26d835b06ba0ddc1c78ceb0a5e14cc1fe8e9719b2208401a82af105900d6309835b06ee0e3c67582c9000233bc2c382a9006a33540f58ccc882b2104428843310850e5e76781cc855f0abc162839686bb0b141ad81cd09a6136c66f838319c614bc0008ecf19ca104c359843d10aa212421582c78296102a162c35b058a0abc1ae8377070a2e44163435d855e0d6c162835d172a0b1a1aec2af06b60b1427882c786ba0d7c16340e386be10dc21987a50e021e8a017c031005d01161ae835f096212dc232403180620d6c0718415008a12f41bb8ca081c700c41ad80e3097a0ddc651441586b60d741af86110fa20b1e25c84b308c900c61ad835d06be0b1c1ea87d1097612d4071804508c900be26d84d306b600bc20a87d1055e00c42628389072a35840f781ed1a921cfc69c852f1d9e00046b285a79ace0a141548819104a3f9c70a44c5855e0d6c6af838f1af607bc6a8823706b6357c1c78d7b0fa2136c269852f1d9e184c0008d7d1afe0a142c3803480630abc1ad87d109b6134c1be8377070635ac0f781ed1a9608dc69d8053006235bc7238ecf0c2600046b88d730b0e036e2d382a90dc61c9c26240318c8613842698e790dbe384406d853d1ada1d9c34c85671866084401840db843a036a157c2af06b61c6237ec39318491056017835b0dfa004400c807b029a053c07084db09a610541c4838f06ee14d62998d7a882b0d6c3e884db09a61c6c6af8d19070610546b585350c520004205842b1082214238dc4db09a60d6c1be83951a0a34446b08dc50a6a18a46b18d6508160f24200883a8dfb00bc1ad86fd0e331c6466f837d19c11c661c4837719d11bf601782af87220aba36dc26d062e3cfa017c02f0d6503ae6e586e4805f0f9c1ef86db0e661d8c29e854b0dfa03ac076864306ba0f0423f844906b6110442081cd109a00bc0c586828db70f5423c84af088210dc2468495092605fc36d87ba8dff065c0cc86e88dfb10f4359402f86b60d7c01746db86b60d7c3d9802f0f811b6635e87631866100438a42c78db212f425c82c68db335d463b8c750c211b56196834e8d67138426d84d309ca2182308c4b5097636ca2f2c6bd0ec615163f48c3289e7129c7df43cd8b2a03f452a439783160f9a1b6c08d17310b1e6448c8d096636ca157c35b072e0e146af41ad8a82151412b403589ea00d40d684f2839f0fac6258f188383171476441958c4613fc3248d56820f0f741ed8b3281e30c3c6dc853c81d3053c6044075989e175417582f118ca0afc1548a0c809f01d402782c480eb0bac074805500ae016400c804f0c820bd431f82f1033601bc03a8be3189230740788c9509fa13a4128851704820b1c64f82af119503c60748057009e307402c8c4900de041c17582f101e20a9c15e88a480eb0e0c03a40f1809e179203ac0e905d6015422b805700b2013c08382f508ba094407880750a2e145421782eb05e20b1c22b817b032a30546118bd304820f344f8419583822f645ee819517e107060e08c4318ae315420e82ab048a2a420e0c1cf18ce33140cac41d078501d617582f504a22fa462782411842313c17582f100ea3192078c0e90032190431f819b09d213f41bb8c7a81d3041c01d807b01da013c071c0e307120ddc64840e398e60df463b404f81e203a4083803b00b63f141ad82f508c2066c027868d01c6022c01081951d5a0db20cac10705ea0b8c0e081c70a0208d2027c04f0b4a184463d40f1809e))) (q (q (ReplayFast.packedGroup 6 0x19f205cc33d0622081c1178db5037a009c6d680b9098236bc64780c711610a5644a83d9112502e619e8311040e228402f8607007a3eea02fce6700be138201ec207004e0c4419e803d13f60bcc17c403d867a0c4405c80a706a600f425e83e6852301840338250807b081c01e8d9d06220cf4013829105f2114405c8463077102e619e8207007a3674188802705220be40ae816703163c2201ec0270a96008c6d7833d02ce081c01e84cd0ac202e4128829503ca062c0094295807a13e40a78786832724841ec890c807b0cf4013854b004636b414a82070622228401e8a8705d60d4c2a0816707220e6c03a851d0a2a00bc06e8e610ac618c40c940df84da1c0431f804f0972037c14c40138026002405943c5878a05c2359c1e917d91ab629486ba841f083c763469f830a23b2347c489021205aa346cda51bd1198602a86648c4b17fc2fc80528c43158c3ef4607840e181a304c2071be2181e1288dbf0d6608ba022c0450ae5038e18080e309e117ee35e87631da9172e6d18d968b571294330456989123d443a0850d0ad1169623e85b71e0d167e35e8763186636c4322457f8cda0c6c327456787b214de0618fb68a53368c6f4422b894611f433280550ccd089e113822b05f1144e28b858f00a5143618f8f93195e378c2ac805280ab14746f1854100a9141e2f8862084d7150428f805281eb03d4152826b0d6a04aa274c76f0eea1af4367817300db30cc0368366874f18347378606810f150c04383a68023004477744c580223f52260c011173d118600888d488af00442cf444f802216aa20ec0111f1904fe008813e8807004428343fd80223a9a1e1c0110ff50f060088e82875700444f2439b802213021c8c01111a10e3e00888ce86ef00443d042f1802217ea175c0110805078e00881e28097004402542e380220eaa06fc01101bd0a26008879e850700446fa421d80223dca10dc0111e7502fe0088f2c80fb0044356407b8022396203ac0111ca5015e0088e3280ab00443474053802213a2010c011004100e625285ef0cc1009e01c80271cee143201cc02700720e6c1c78b9280a30b247344039804e013c29481f30c820bd4171863b007214342d2868d045e32d402b4039809e009c29481f30a1a169402d8051007201ea028c04f05e20b8c14c82831401009e01380510c7618fc02a807500a6013c32082f505c6086c05f828909f208c402782eb00fa08741c88c30843b0ddc10e839118fd0dde4f0828507223212175c04f171e2e241e1869f174d0a2631f8641017e189426e853280af015c4f540bf8022165c05f421b8c761b4c02a4193831e19f203ecc5d07222e3a03ac011009e190431f82e305e20a647ec862900ea13a428d81f10a6d01d626e8ff280a3009c02a804f0c7e0b8c22b82eb0c760bc422e814d029e0a5c0c9803701ce38ec15e807d08523754028828300a718a42e5405188ba115c214804f05e20b8c14b805100a6305c6218c6d0e6a3182029c2eb05e20af410d8c1d182a309c02980748437086c62b8c9f0a2638f210dc2ab082e2b12028cbff17fa2fd4608805100e9064e02782f105c60a5c32082f5089e18ec22e822f0436015c0c98407051213ec1418a4f06c232142008c028507013c1418c2d18820a1c5fc42898c7618fc02782f105c60a5c22e844f080e174453b84c514a20a0e607828505122ffa10dc4f90acd064e227845d08ae118470482f505c6013c11782f1052e18ec02b83c114e629344a384071e3e29ba074c51b03da2fb205fc52b1d3501f631386b680eb186c74f402780aa013c17182f1004e01d478a81f300b202fc07482970022013c61c82f505c60bc422e814d00f201dc61080fb004201f45e1822f043622ea03ec07d1812013c61c8193010a2fa4026892318f503a60a78026817f009c0278c3901d2319203acc7b00ea0ddc64a4075804e013c61c8c65017e01d4074c28301d102fe02782e305e22faa03ac63f05d618f41788e7700ea0dcc29182bd0c12188c63d844f08ba32ec20283fd13f901d66278c6505d60bc465f82bf017d009e2bf8b9d05d60bc403a8e77004e0afa03ac04f03f62e746f08027189e32fc02781fb039601d2013cc4f009e30e40138c650c7e0bac31e82f106e6148c61082bd054e182430986231dc632ea1e1c04f171208745d04057809e0f0c02b8c3c8787087410d8bc680af08845da405580aa2eb41c88c8c80ab31bc17a845705d60bc422e83c300aa016402d805717e6094462c8ca318520af412082a70e32331c217841d15211ade31f863d18250f0e1e18c591cee1ada1e1c14d07861ade38d8ca287870bac17881cb057a0f0c35b800119820e3c64643c39852072c0278c6f08ae11746638429082e1cf40f983c28e370ddc6464719809e18fc31e89ed17ce0004609405d802208d411880851bed00b6103853b06820be4350802300ba152c01682308e0300441a0820704da36bc543815d05e6388c0108dc11da11b8e19f8cac8dbf0bb416f82968147004404c80a28d67004428083aa805b0044025802c8d5f125425787390d360c143f282cf146d18460898f3e85ab0b541a745a787ea36846f445878b723da229ac301008d1446342825e89eb128c33044f186021b52272c33b1d89138619e8dd2814b029411744db81fa058a269c66f1b790dee1bd8d80898b) (ReplayFast.packedGroup 6 0x18f46f88641040e09446e680748c130d0416e827304ea086c30446738682081c12881df0c760c7c339821b02b63b02339c31f0c760d0410382f31c2e182206fc31701bd198625285ef0cd60d2433245e3820a038a2cbc2e506b5143e252850e8a270b2407142f585fa0bd2113c04f044d0e2e1c586fc856f0b9415b450f827a3d82283c04f0ef9138e0278e988343068428944dd8902178a0e0c31b038113562428ffc84ff0b9c13f44d38d3e256a1dac6710a0d021e1da8086883b156c3fc42138616084a1fbc30f1da90e3e31d8bc884b7149412d4375883a097a17ac2c90e21092e31e824a85df0bbc1fb42bd89f231f2142c4f91f8109fe17a838e847708ec0c288b084871294710820f0c49090625286250cc908ee236893e8457129418a833f043319bc33084d2833f19ac012419d9d3a1c320cdc5b7022a102a065c46b019622d2068c33f0ce60962065c46b08da06144a1401f8cda08aa00bc31f0ac61b32007c7ef09c613740ce819f0342066c00b800f0626324c117854b0046032c00f80a50af60d4439f817901ba03420bcc2431a1a09046a1401f830e007a065c19f034218f419f82f8803f21b40cf819b062608bc0468c930a962e643d3400f802e1fbc0cf819b003e324c1198d9d05f60c7c18e8831102a02343d386d302f20ca410c80a7001e032c0a9808d033a066c31b83670d761b143b4871504fe0a14381823b047a037468042198da61e9c0cd87990f1e1c6423c8785188e0864167879482f31b4c3d3819b101e200438c847906ce1fd436282190ed21c5c405401f8fde067c0cd8831003e0b6c117879101ce165c3ea40cb8e4a1f6a00fc54b0046067c0d080a5003e1e42052c63b1f21007e0cd819f014a0dd43d38317102a1c6c4364017802e20c43f7819d09c205e431e8f36802f1fbc3c880170336067c05287a6803b0d2417c40178f22032c3938017033e06741a0825103361c943ed831f01ba08ba00bc34d0342066c39d801d059a005c39287d9062e0a642dc87da803b1d24180801d00f2007c39a82bd0e9a1ef200fc4e309aa067c0cd801f011a08cc117831f0ac9007e3a4818d001d00760cf819b0fb60c7c39a822f0a1e1f4a00bc7250f95003e0078017003e007462384ef08da20d239dc7250f9d1c9e0cd819f0f2202943218375062e205438dc7190da6137426a819d03361f5442e882304323eb238cc3010e35029618e80a48dbb1e2c3f246b18d6215521bac4e309aa067c0cd822f06ea324a2d0c2651cc9143e04684ef88ee311a0bcc33d0e75034600b801d02f20342265c6510ca618a43424345860211dc0b142bd8da62192123c5a10b32132a10cc19d0d6a06740d082190be20d1415f421989de1e9c40a86d306021b7478b82190f7e091c1a786f90d921f7439282bc848f2744236830103361c3438787131b461af43b1870b0a1e36646d584af024603f41ea8718843320543d384ef0dba3c5c4e886370602054c0ce819f0342066c7f4865b0baa1e8c386870f1b461af43b186f91b320d9c6d5875b0a7a0a04046870304320afc16187271a420b6c091822f048e365c4ca47a39e2e3fa42ea8301033a0d3c37c82c30d92048c6cb87b489df06740d084ee8e8b16543a247a1829610aa3cfc0fd1c991e6e73f81708f171c346d1876b0ea11e0e164877f86061fdc322477988d60e0e18182cf07061c5a3a4c32706521d2406587f48eb711ac5ed475398be0d3a3a8c55519863d523a6c49508da0d3c623870d0e2602346d1870b02e612bc05e83d501dd1d2619583270f5d1d1607e9004819706740cf834701950df6244837c8e8331e4278473d8b2e1cf40ce819f0e821e44070825104aa0d2479b4741900a1fbc12e8830847f1dac381823f0cb51cfe0c5877e848709141218d028197032c128473d8e7e1cf403c87908e7f06740cd81f10e7b062c3bc473b833e06841898c931fba0be239ac563063e324a393c19d03421d22392c0790b2d0af6195819d03421e0c16487850d6a1e2c24c817102460af416183450baa1aac3cd471b85920dac73847198eb6054236ec32b065a1efa369c18d0f211ade0918e028d6b04f420745e38b6e36a22edc4a51ee1143e3df8d9710d113de3428de289db125424f849d16a112f61648fa488c70bc470e44618bfe16aa14bc2c91f350a4e1a0820704ae055c18e82f904e609d4303809b01520082148c077036607c2116c5c51d5d02e61ed890c80bf074c70a404b8a1e230a01ec18b00be0bcc013833d150e081c18882ef1c460bac1a9803d05360a5c0d88ee100963114148819b0e022ee41498387017219cc5148a0d0bb622ca05ccbb90ade055c22c82ef08be056418880b9045a264c5088a2d0f8e176c3648a3f0d5219e4520438788b2117c212422d9772116422f8159045a262c2f18425131d0a4e5d48cbd070e3272116c56f08b2117c5d78123085e22b427688a4817325144968939175e302c091842f1275017e013833d150e081c6d680b900be367414981bf007e0bac1cd822d014e02bc68b8181113222244948b27124d08b60c58207004e36bc05c833d1b5a017c2738d9d007e061c231405f867a0c441a9803d017208b414e8207114213fc01384b908c2017c0c086dc88c30214116829d09fe1924103854109ee3eec23044b984ae0b8c12844639cc2004c64743918ac6)) (q (ReplayFast.packedGroup 6 0x1cf608387a28987062c26140f584fa03d230dc7a3087a1faa261c2fb02da1e940af873d0322130c0688788898700143ce42fb8f460bec3d784c30cd60d5430d87a305f612543d2846d02a60d641ab84470da21e146cb81230f1a054403c8a22858b16e416247858f460bec3c2461b8f460bec3d784c30cd61e9430d83010f0b1eac0c5878c8c3703f43d184950f4a11b40a9835906ae058c35d83550e09130e00287b30f450d561aa8c8a85f70bec261886a85f71e8c24a80050f4a11b40a9835906ae186c22386c505f610dc42c42fb8b6e1e943d1846d033e0bec0b186b981fa102a30dc00510e60d543358c8a898711043d14005800a062c3c940058f9a1ec43db87a306b20d5c3d28f790ede3fa4236863909260cb43878301069e186c3c280050d72130a3d8c7a309261e94236835906ae3de439984af0d921dbc3d88f550aaa0f2441447cd82fe1e4a3cbc3111d911e263d18789087e1e5a3e5c48100ae192a1b9cded06e601840a4458184ea16023e4c5f30bd2014a3e1c0fd09b91e463d2815306b20d5c3c847c18902193c32582dd0aba155c17884631c4e0f0a3dfc301025212641e2439987e2277a1c7c63d0cce0e6416d838f08ca150c6f1428d84ca0b2c14647bd8abe194a3ddc0571869185609b85da8ad3185432240398cd600e47a8851f064219ac01c83fd0a8215a2347c32106fa1a3c08880208f6b04ec055814b06f902ae04e80ab00411cfe32f8054800b0014001835906ae055419587050e7e1c3409582ab069d1ece42c8431109d1ebe3d78857087e20fa3d7c4390862212a3c2c35906ae055478083390f091e363c684310f111eae41784311055130e1ac835702aa1bac2614795895e1e5432d47a98d0e14c23d3c34b1c3d1e963d481850f251e8e39e885e8f37158c75847999eaa1e561e485548f2330cc23c8e5c8e8b1d8c35e8c330e8a1c523c7c4a11ce91e2e14184068f0b1cfc20b86aa8efb148c715401f85d20b8400f47018692007a0a2c1450c063e721b6c7010b2a1f0c805854b06da38e23a4c5950c8e152c3e1473f82aa0d641ab84470da205c2263c3030fc9130e19584c9098e1dbc364870f0d5605c426187e48e7b06343c9473b8d9237a239ac4a71e311c9e62d8d2c82f70eac0bd4725920e0f64488471b8682074c12982ed17611c666d1876b0d610b1613682c48e2f0d5c1ac86ea8e230d047af470188fe295438a80fd0ece300471443b78a5606c46ce8285076e082c2d680528dfb0cec3508f6303a60bb42ea8ca904a51b4e196830308d60d3c30d861f1e063fa218ac5710091086619f8315090a0862366cd170d051a461728dc28d130d246e946738ce213d232bc5170c4e14ba007c00f0ce501f6007807c8433003c10c422b801e08aa120c00f0481090e007824288c7003c231426b801e09aa312c00f0c49015600780548a1b003c2864569801e15a200fc00f003d1826007870080bb003c02e40a3801e028a008c00f0021131600784c4896f003c4044457801e115a227c00f089d0dd600783748807003c20143fd801e0ff212dc00f04b50f0e00783c28783003c1e043ab801e0eaa1bbc00f06ed0bc600782f0871f003c1c741e3801e078a144c00f05110a0e0078282843b003c10e421b801e086a05fc00f017d015e007805680a7003c02940218042003e3ea873d0422003a1ccc2e908b2199a1c9c399096e36241c98cf487031dac6d1849f070205c2274cf031e5112366d1876b1c060e0679a86aa86d7121432942d181e6013434442a3809a01fc348429384e63d62114c06709c504fe2f582750581037e3778e7c800318bc0008634812f0c847f2407d82b6086c179400782fe0d047bd820704a2077c30486cd00fa0bcc17c83130a76285409f8229000e0d047bd82070ce614ec51c400786823dec103825103be1824366807d05e60be417d82931be2037c29d8007127e025c09182c10be228da04bc32b012e0b441da8a030546287a168c32b13fe286c151c49d0f360f1204bc32b092a365c1e286c90df22802003c3411ef6081c12881df0c121b341498df10ade14ec003894512822ebc09182c10bee24ec21b8096800f0d047bd820704a237c406f81df0c1215bc29d836b06560a8c5d78f5517561dd478b86bb0e1a1b3c3e487cd06ce30cc278855500fe03cc01582d1009a001a1b5c2070a7628ea114c2070a76264209fc2070a7604fc4c883411ef6081c12881df0c121b3403e82f305f20bec1498df101be15bc339853b065608a41b5848d140e1f243e68937093e196c5d78bab08f21dd435d876102c61b3c1c080f30aaa0134274448d8656167416787e50ea61c3474e894486d728145208deb1e6108a619583411ef6081c12881df0c121b3403e82f305f20bec1498df101be19cc29d8229140a2884167849d078a048c1608603145610e40c68a3284532804195859d059e1d4c49f413f86823dec103825103be1824366807d05e60be4189853b1429025e0c6893c80fb0d047bd820704a2077c30486cd0436056c17c831304520bec0508097014e02341498df101be15bc339853b00fa264409f8149058205ec2ea848d147224fc1b5876f0cae28ea03eca1500fa2864502894308ee059435d832b068213bc74e82cf148228f40978c6280fb077c49f8a011e3e289408683ef025e01f2366c3410c7e) (ReplayFast.packedGroup 6 0x1ce43b1869b0712131c26982c911c50a2e5c386248327133426884cf04f2390a07bc4950d8d01ae0be85ef094a18f418e8157039a10a47b781f707e20fcc0d3816b0222008403d808b00d6035c33482f9049e1ad407b409b813610aa08fc20b0469026e3fe8ed90291025e1cd82ea80cf24a43b280671fb6124c25689030326019c47d8fdb023e3e1c481817d012e1e4c18e815f06d2081c18a813d1d2e1ad41a0828b0a4e04fc04d878d0469025e24485f3012e14320c9c193095d0c562698899062a238a1b4c90d0bce235a18ac2fd02cd050e4778f3111b9047e08f87650c21047e08f836900ce050c0be87651f96130c18a841f9d2e39dc35a4315883e17a431083030926059c1ee84ae82cf0cb43988b810e71050e249811f00ce3f2c25688fd11be23d418483dd095e1ccc3b183890c8a0fac2ca86e7023e124c0338fcb11ea0f7425787330ec60e241f58369090623f446f83090c8a165420486470a960c747c081671b7e0c5208fc369023e050c308c43d1235050e0ab8369023e130c0a1837704da184474844c3887a24620a1c36900ce047c261817d1f9614442f481430c4310f447541438606124c5c18bdb0b2a1d5c172843d07ba242c25785a70e62050c46945e9887a2402288c43d112d130e1b4811f087a23e2210c8e711d6237447484c308e1107e44b88910f66223a18ac8f511ee1fec46683d9062900d62ca8034871323e447e847111bd0da63b28f8683ef0c740898ead0f9d07362258eb6821315240294067895a02bc30081cd00ce345c0fb85110b5216d431080d90222042420e87ef06d2014a0fbcd1704be180434286230f41019e2568683015e12b41c48601029e052c40581cd022204243f780671f0e0da4243831d02ae107c2f481f7102236fa20fcf6f100107de210841f0bd21fdc02986ef0c6a140c0fb8808901702bc0e68601095a044408487ef0296053c2158069101614942f48811015e3db2408c5610ab6014a3f7c7ef0041203e2358467123107360e6817d0c42035a0e6c601090e055c25681cd00c2202c08881090d0600841d280270de63b34319480b87123e1a0e6c4ad0c02053c34181cc901322dc45188a71152032c2b883db1fc520162dc8d1690030f9c1dd4433956210fc55e438b99e60e2c2198d5e8ff70cdc54647f980f6022a04bc5e90c46025a0bdc34702f51fde7bf841c8feb0fac22781fc8fdf01ec3b640978f1a025a2c9c3f10b251fae3d881508ea3368c3b58e030d56048c2ea842b1bc21d423efc13d1d711f760d880711ecd1f6e2fb87d9827a3d8a028c2fd00a11ec609d87b08fab11a42338b368fa7052c3e7c16b034f026c0d347cd8abe173a3dbc43d16c91ece16485a30efd142e1f5847f0a151ec60988020807317bc01c842a8c230c7430847af8baa32a412a47ab8dbe3c7414e47a5836236d4119864913cd1e8e0e98f568f3b3b5c775855705111a5618f80248bbb32bc0f142ad83c64002145c34102721e720d3c0a900410696182876b1eaa14246d185dd1bfa0ab4092828b034a069c34a479d8d1e0b04054827300411e4e24481130b72400c7f0837c8f2319ac657850d1f260f0c2f690008f1b157c2ac80528f1331e429a47859d3a1aea3a4c3030df21f9239ec30702c9110e31784430c691c760098e5a8e2f152c5d243b39b9e3ec21b0c36107651ba66f48b148aa704d42a985f11ec51b4624a86e88d2b1a54368470788d612bc6ee872a8deb1af46cf46e989222702102c2050dd10b4631f8e168007000c16842a380060a8a123c003048d01b6001806c8dd3000c38346d180061c7234ac0030d291b2e2b78bb2874f22841d3461f87aa0db230dc7490c8909360e9824d017a294a158c6c90d961ba437d82b087a3124c1ec839f1bd2030c2b883d08bcf0f642b88fe28b571c343b0834f09cb187c3ad44c39bba0ffa223c3390c7205546d1876b055a1c0a1d7c26d17610e3e23c86bb0ec212c429e437388ee0ce427785e71fbd0b9e1738baa86b31b243b786ab1c06175409184e486af148c1b940038f9a000a17dc6bb0e621d841b383af095d000e00187b6800b01e407740038f4612543d2846d02a60d641ab8005000618dc18784470dea1b143b387150e6e211a002c0050c6e000e001886e800b000c3d184950f4a11b40a9835906ae1bd43b380050816165438a886e800b1e940a987a3092a11b41ab8359088e1b1400180fd0f2239ac08d881c80070bec00183eb0902001426184a506aa3e0c170864f0b5e13242d58461071d132602a826b08490b8625282db05c2199c7bf824086ab12941f584810c76192c6f185c105b60b841208f7d0ccd0016002887309920cac17d800306aa186c38b8da30e1a3c14023850f0da11c5e3d187a508da186c17d84a50656000c1f584811b2e048c73a86030e2e3c1438786bd02c603f4203471787d612043d287a308da1b4429a870f0d7a058c07e84090b8a205a368c481045a204230dc66b10d5132617d80030902130c1158832898700144394355890200143d28301060e0d54337822d103d0d56240822d1025000e00180050f4610f4220884f0cd6212a07ac07902a1000e3d184950f4a11b40a983550e2e1ccc257835706b2111c362869b0da20bec20884c310660c04195834f1b2e3f7c6cc80030e12085430d825f0e79000e264800301e9))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c00a867d1b9a0e446e78d171c5e376c11885cf0a763e540ea809f0d660a0c3f54015805e399c19e8313002a077c3bd827504e61844303401586260cf4733802f03261484103801510220fc46478de10276202a0c9c2071f2a204a00ace67005e148431f803d067a081c1898ddb046202b404f87b11026323c6f081c7002a202c22f81929027081c6e881d507863d04054480b894a197c21748099dea09e2302c1e10c090e2610383130711200612782c28ff7152c1df435d8c7a0d7227cc4f91d1d1fde2528bd68c0b1814161445587ce11523f7c6df1b6901a6056809f0f62054414182251e3210ac03484a50a4a3ba43fa47ab89023dda149c13d00ee0a4a0fac4a517ae180c0fa872182821c820fac1b31e2607d4743472185861c8416044558cfa345c24285630772365422d84550fee10bc2fe860500a63b3c0da81fa8e4309cc0ec80a88a2f06c43d543ad894a0d4418981fb03f21e1c0da872f028a07741c38720844b348c1d640b3830e004c01383510fde13643fb87fb0a2e145428d83870dc60a440f88f390cfa02cc11280a5003609e23fdc18706a20c4c78d81fb0f0e397c059822500363ec23fbce7707590a4e03882928feb345c33e47ef9bf20fca1d6c3ad07e50a4e0a782930151130e0c38f1087e7130c0fc407b87e601ec22e43899bb60e2411847218e4210ba3e9c4ff0a8118fe31f88110875103e319840f0c69190622f87208b2706cc0f944e3840e0c4c7928dda82b705440ad80a8872b00bc7338521067a00f4103867901a20c4c2b280131b9e37342bc84b90c820efc118803f09c60e5429d85928f9f276429e89308f67060401c4781892612544ed453389b214ca0e8c1d10d911d3e01e80d1083e09e42c58dcf0c6234dc27041ad840e14ec017833d007a009c33c83130aca164c2968d37035a1e022c9cf1b1cbe02cc17c801b0b163d1a2b2c33d040e0c4c6ed82d3035b06b42b2457b846608bc40882ed0b25056e0ad8e0c8a833bdc11945038362279c6da41e79a46079c21540318e9e00c2207c5030f910b4e11a8501045d0a3e169828e823f39ec2bd8811023d051e0ef8147081d034e10380d31cb6002c11782351e4614042b285411ebd117622e859105f11c861f88591170e014a377c7c91f4e2e1a031cd230c4e146c031842a87270c24183896884930e7c0618248807300e447d437b872633d46ba852f0a320dea0dec30f03790da606180f6845b129c09b817a837b07443b74169890208b20a1c4a50ab2157c1cd86251c4105060a381410151026e442887d1bd221e201cc039095a064404d8143040e0c5c09b8ead094e05ec0de8ef306d1026e1b4809b0e4212b40a184f301b210747c381690f9216f437786348e4312b401c814309e606440a184ad1f0e361c1f8813708562014341862f0c6616f428c805301b2107204dc4ad0072050c1b484f301363e1a1b4c3690e4212b401c8191026e129c73a85d51ffe0f1c48b89288e4300e42568191026e129c73a83eb084e148c71587a686d33e1c25680390286064409b8ead094e0da4103834702f6387c08b8bfb1f850da6256803901363ffc48183691251026e04d8190828b197c0a246cd87d610940328e7489e70fac08d8dee873b3be47c443978a3210aa04dc13701350d9624284c4828b1074312414391f600e42568191121a0e5c01c84ad0e42050c240839d0f66051439986bd1b3203f47bb414589223ffc1ff890282871c84471890d072e0fac01c8fff0d9a1f3c39887330e72379c35e869b1b3201440a180fd017a32dc2798365079e051448343cf89220e7c1ec83ce8f9f12441ff8927028b0bf43ab8905059e16743c1875311ce0cb40a289088d9b1c84471890d072e0fac01c8fff1f021f3c39987390d36014436647cf924e12441ff875712051c8601c8888873b18ec1cb83eb02b2129c2408465073a24343d380bd09e6361c1b28375078e1c821cbc3971f0d1f36445843f110d0e5e01c84ad03221f341cb8039121a238c44489151ce61aec35e876b0e1e014449488ed07ea1ad446b81d311611f3601c81a68f7b03f465b47b3986a0dbc12f47a18786090a3becf1f16a91d5e61a83cd196d1b9e252866b190d050e3d38c5b028623ca366c8f10c2a1be427888f28d8f36947d7468f87d612042db84048cd311ac23689688c4311b423389608c2302b405446018852109409d8ea08be717cc3fa45e988b63f4a293c31f08960fc432787cd1bc5144609b84a71b0e1df421344d19836130e29784fd03e10e5e3358396871300fc730437f895e0c7639987390d361d2218ac6c91b461c343a441f7815a0ef20d3c8e3122a222478f892682d317bc31186cc82230c7c2da87bc813717bc04d40a98fde027c01040398eca00e2035c49509222252033cd93095d007631e8207003900e67c3806700723a5c09e86b500d6077c0ec837e8073019c25680a907ce00e2054c0a9022617bc2158a5900d502a6756813b029a07dc0d38fc9022100e603385ef0072121c057860102963dbc1dd403980ce0c740548111007204ec09887d28073019c0be815f00720c5426141118bde05f4252844b089a05a40e68425027604c43d88ea100f624d406b808a815317bc252831d0016002408880a90d1e05ac22584251c0e383c26c84cd0ba218c218ac3c7101e144424a84af0e66) (q (ReplayFast.packedGroup 6 0x3448e40b38bd61602057c2070a7502b61c6822880bf0d0402f40a5861e17ea04fc3010ea5026e19583c480f70c3c1b1406b862e1822034c6e514c10176586805987b22c5a01fc6e514d500f62488495136d00e619a8368805f14141a7402d843636d2014c8ff0aa22302013c8f507b223da00acc2f0b7a014a009cfc70726174a006c0390626016419e83530072016419e8207062612b40c0803d001a04f40c386051ffe004c31f806b083e005405e8e19004e19f41c88e2f1a2e376c11881d31e963744016805d0b2a02340d182250af2098c62285cf0a8e054452380fd07aa0582013c4a517ae180c400401380b200e4006813d0c0a061c01e8181067a081c18984ad002602b416880270cfa1e346ed83890462320c29d803f1d85009e0c3803d03020cf41898679028e17dc0698394802700e402c800d030e3ffc09e803d03020cf418980d1094a19bc2878bd70c061dec03583c71ec609d4257828f0c0e1ccc04686bd0f9a0d9c04d400d80b200e4256800d0026009c01e8181067a081c189867d0722005431d8e2f1bb6386402e8c83005e04ec6e784590325009e0c3803d030219e40138fb3034e0fac014815d08b2375c3d88061084d00a60c080271c3200f419e8207062600bc2b086ef0052320c117874f044d00a66e7802904f2183c212402f867a081c1898ddb08760ecc6414027807a0cf410383131cce00bc6e68dcf0a420f9c01388110c0e07dc118809f038e1acc3d881d502b5004e006803900b200f40c0833d040e0c4c256818707ca0f1c009867d00d20e247d98e190e3a249432482f3045e029413c8dcf09c21d0c1114069867a0c4c733802f1b9a373c1718607077e02ba009c03d03020cf410383130cf2004c1c48e190e3a0bcc16984e3045d004e33c833d040e159400981ad191d003601c866f01a201640c0833d040e12b400680151f6601a40ae845f05e6375c3d88c8300c2202a034c039030238640c384a500b200f419e82070626117400e8fa70852162c0a58ad1034d003601c805906260034056801c801b00e402c803d0cde061c0c0806b01a20f1c7ff84af0e661d8c03d8069094a003405e8e190d3a3e9c550400d8072016401e866f030e060403580d1078e3ffc25787330ec601ec03484a51cce159432f800d1cea162c1634069878e3ffc01c8059067a081c18984ad091601a419880f7017a399c2b28dfb01661fec01140b388ba0d72057c33d040e0c4c6ed843b001a3ec2056c0230ff60bca054c73300b71d8c02d407b9136223c7ad889c80d3203c21088f080c723646f4890e80b30164458405b9e421bd202cc039183200e41898059095a0d4c19f80b907ce036446b8d0b048a363202cc0391832016c01c84ad00f6016414983130676076c03180690bee0aec22a40698e4202b40d981fb1d9e15ea031c33b03e9016603d805900f6016c25680af00d2018c28d8ecf0fe901a6057807b00b600e425681fb0f0e06d40d980a900d202e41f3890d11da235c494892511c615c41658d5880d319f468b83130a4230ec08f80691da502a669180d9083a1f245c280a900361ec40f340af80720d4403d8d2300b612b406884a50cde20e439783ad03ba14bc14284f900d202bc0d3409b8e7a239203dc05b00f60a4c0f881f9036a06cc32b8141058501ee02d8039062612b4059807b01ae026c0f7852b0722051204dc03900b602cc03d80b903e6164c0d88181030e053c105889f1ffe16442578441087a1cc439989151b461d8c23f84090136165438a89270cf2249206bc07b01ae247c7678d170cfa189c61540d780f6036420e81f30b2606d40298071029a082c703858f085501ee1a88313094a035c2668c1b0bfe07cc2c986e30362147c1c3807100f6039206bc0d10626035c0f9852f0ac20516789823105da082a06bc4a506a20c4c0da81b1028a190430086e2816700e41a884ad07ce016c0f881f9036a06c432b80b301ae13642958519072219f468b85cf07d601a45c6842481af016c01c81870302227c05c8fff095e1cc46d1809b0e661d8c35e80d9083a07e40f881b50cae06c40d983f31d9e014c33c8277015210f409d891502a207341fb80fd1cd62392059c4a503f20344268405b81ae00e4189805b095a0fa41e380b303b607a40f681df0fee06ac33e8925041219241114209862608c41198209098506ae20f805a8167016c05985f7035508962fe8f5683bf077c2be40d780b6035c0ed84ad07d20f1c73b838b044a107c29742258a5a06ae220892481af016c0f881f9036a195c059c13d0585016e3d980d70166016c02cc059029a079a02dc0b300720d4402d814d029e10f40e7891480b700e4189805b1df2247c70381f30b2606ac0d8807b029a053c0e6843d080e2452072c4a5084a109c312813b01ca03e414540b3878e12b41f282251a4600e425686290dda0af40da80b304651bb679e838a8c53348c031838a844b00e40fc81f1036a195c0d984ad0c520894059842b026204ec3d886ed0ff118a601c835103f207c40da865703620c4c314852b0c8210f448a84050816052c0e646118a361e32271c809044d0a3e7d9871d007a138a105c14d029e01c47ac80a883bf082c5214193840e398c13c842908be0be20b0c4af0e621ccc3b586bd0dee1bf40b0893312b20a3c07b40159cce00bc290803d040e) (ReplayFast.packedGroup 6 0xc6c1a485c305750c4e2ea87de86131f843e087cb0b8215dc23142f18cd63b9c0cf85b71dae0b7416d8e250aae078c02986630a2a18aa175c20f0ebe07843dd42e7893e3bb216acee70f39090e12185570aba1e8431285b10731090e2428feb0fc20d942e1857704850b4625283eb196e03f40b1844502e2048c73a85f90f420afe2e081fc857716c415d83c31c2a083c0f0821c83f31a8416e807903a63d8c0fc81f109fa0aee242873f041e0bc2148c3490cd63b9c14883fd05ba0ab41e1820f00a50ab633585a91c490a4626b857705590a1e2ab855d05e109062ae836484630d341d4801a82db05b455a810b168d072e12e8a7c833b0a5c7398a930d5a2bca085c68d0625025e172808185da09c425c406b833a0d3a00dcb3d164a05fc4e9818500d6006c0e580970422081c42d8b7512fe28bc18184751ea62bec1b98b83011a191c38a8db50a9a020456e40e5805a042c0724097812e25fa0e5c06b0caa006c341835d145e06144bf847716ea2ae436b82cb17b63e5c1b38c330b2a0ec407e80db15ba0a1c6a7401b964a28bc0c2817f00d601e41188241015e274c4bf8afb093e11dc18081cb00362b7416480e303ba026a0e5c49f03962dca00dc5b90fba00b400d80da84d73ab4016401b803601d2120c32d02fe061453e89d312fe024c24f84771ff21aec6d18e0302e6048c05e8e4b06e62bea0e5c1cb059a1b2a118c17f00d607364e98ab90b4e2d320dfc2ed05cd06ee3358308835b0c7c10382311b7e0d2431e8a87037e0bac2bb85750736114426240b38cd602ca0adc079035902be0e986bf02b602ba0d6c3b70f0d047e2f8813900f2282c0e986bf03e2047c38880c7037600820adc0c9018e0a44010402d840e00b20a2c42b039a09ac6f140c580de3d9a03ac10b022e0082035cb2500ea05fc0c2897f08ee025c5bb89d3169a12741208ab900d62bec1a4863d16ea03140a28add062e2a1c51787dd0359051618082c91e3e026c0a28b5d0246176c5b440c596e60b441c182b3062e2b72035c17f13a62dd41a4832b0c7a01ac56e82b716e617c40ad86f9145e1b240624241969a2dd423b8de91b461c3436487631f2e1d242a58ff515b907760918c0482eb17c41a48207027e0b041e182dd04e607720adc5f106920cac180834f09de026c386808d0246368c09f82c102e60b7405e86071e85025e53e80eb16e901d6592836116ee05fc12089d3169a01d4335869502622d7456e8e730d76368c6f48ab901ba3d9457d8e4516d101d60bf89d3169a127431d8b7300ea0d2406e82d115f6081c195831f060218ec1a784ef01360cec387808d02462da435e8dbf05a6129404b855915ba18947398e7516b901d65b989d3169a0c7c23b8ab91bd2030c3648da30d7a1c3415d8345011a03f415f8a2f06a62b741678e7300ea2d7457d848104ca05d46f1864f16d215642af85af00ae12940ad82d480eb0c7c7398b5d090228bc6f1864f00f215642af85af08c601d42b681f8857f0c7c1808313059e28bc15f8adc826319ac27585b90ab204c4317430986921e442248f5d0cca15d409842d589921182168c207159628c4543802d8fba00b206ec20706920c7c00780dd019212ec6df82d305a21e341e181e10d1109060bf830914fa274c5a686e50d76368c6f48ab9069212741958171024605cc05e86c10e3e024c1bb8afb0f8e2da47d58575048207b416a8b5c83db0fac0f643779c9628ba1b1c3c31eb90c260bf866b14fa274c5a68b7301261b94184832b093a13bc35d8349059a368c517824d15f50d860c2897e8167321c2f885cd08a611242bb85750166014c2da862d0c950d761848a7c86a706c43f74351859a1b8219fca9315760cec4d3433d863e0afa19dc2cd02890c4e3f2834f0652269a0ccc19703321c0a184cab904ba2c9217dc59d061213a217bc41907a50b56237839f07ae0d82159ce93098d072e24f832b0bb20b343ae8f49017a1dc43bb82550df61a6c0e582d505650bd6187859e85c706c46da8503079a1b7a165c7190d75091e3c286e481030c0c11c82c900a21b7438681cb1b46111c17a8555010217843498246858f2ba479842bf8f4a12d428b42bd8592051215dc4771fbd03ce2ec878880db03cc03642b78b3a0b3c04f42938ce23d92147c5ef0ce50a2e091878e850b11ac7cb4279841a0082034c06912bd09de12e899e837706ec1e1427587b225d201cc3d9007108ce10681e884530bb416f829a844f22f43728880844b074c3d78a0a844706c428184b50539086e24784911695082e1c783031706111c10b853c84130ddc17b806a83ef0c0c19686d30b561c3c3b587630ad23fa20fac679096507b62408f8306a9040617f82fd117503fe08080ff054503160e98f63057e048c06282b683d30d0472a41e7818e050e0648020812f0c7c1a48207150e025c228802305e6152c0508d9d0ca60bac0df85b10785025e1a4820702863acc6ce80a1037e025a01fc03f12d5077e187846905f5077610d82d283b715c41ed8048838f249c39588c2836b124439181408367124424989c8835b06c410d8bcf0fa6140a0d5c4d30dca296a0d3c8890dca230a0d1c88d012623220c9c491028105866f48b5682b70fac293414788d2179a0a2c3310f7d050623483fe826319ac2ee411f86821e8a072c3171e89035e09887b481a7))) (q (ReplayFast.packedGroup 6 0x3edc35e83d91fbe366404680fd073216ac1ca8cb716810e665bc858305c628da1cac43f07310e4619a898513060c0c2d58da31bd225d21b4c0db066a2cb4595896508d610fc58e875700ba0da458b407d86e6036c1c0818507220e54236839b16a6169c6f4825d16f61b2453f86bd00fa28da1cdc43f02d20e665a285a71bd22d946d18c4d0e1a14d457b4395930610fc0b48978872711b4233897887232cac21f816916390dce11889cd0462036c1c08185095a0dcc34389b90652275c49889d908da07dc4ed8d27136a0b3429a809f1f721c3c389859513961af438583eb186603f456883879376064c4e14373846205a419ec9d7087e272a10bc3db138506fe13b89b881b701ec54540938d7a01b203dc387067a01ec21e8092815b01e479c40939562046c2df80db13ed01ee19e803306e60cf40498231015a2a6c558842d042e2ac4756818512aa01ec7278a49065603ac1c78ac11546368c6fe89f71b2e2a5403c8123037e0e3608b815086e708c44d440ad806626a42168ab1015a085e2188ab6815b2a6c0c28c4d06560c0c0aa86371492255454a838f00f6393c6d18d97054a1c0c10b82151731024e19e8231071a024c55f8131030a26a454d80ad12aa2b041b982c501fa366435d8da30ed6365c3558417156d0dce54a8c0b156d02b624a8131030a2014056895506022b045518a9502ce05045554093867a00cc118833d072226a455f8a9b072a0e4c55b8955073202b45248aa3152a2b040498372815b16e418d826d1d2e17dc35a8041053202b431843998b720c6c1b5855d0aae30bc3e4863100a614ac4fb43958b7219ac1308ab7072710c45584391830a0e361188e1b085a0cf43c988da867b0cf41c3c18b11ad0cf655e8231067a26a424a846b070e200c54d895506560c0c1c4c5ab087e368c6cb817300da1af4362870f0ed21394263406d809a01b40b14387830a235a1c0c0d308590dde24a8da30ed637f46cb81731eaa311c071812507920dda19ec33d157a10e455b433d957e05a4219407d80f20cf41118f390f0e01f42d8861086ef00ac15143758616136a0fac48503e90d5e1ab8e6d0ff90d960dc8fcc86c30d9c29e808d0e2d08c60bf823086bb15c458b4231830208c447d410f82ee043a0ffcb1d164207fc59643458ec61af418783671866191c04680fd0a961032118c17f046109ce18b8272867f124c248897685a3097454042bb84ba2532142c6bd0ec612c4142423185760b4411842eb85822472168c2c101a50b1e1f581370e6a0e746c342c18872249215dc8e30462034c45881b117aa0a1e218891484e716fc7cf8ec90c6a18bc1388e5084630d34216420f92361a2c47541ff88fe02920ecc935078230d20e6c49f0c720cd40ff83050dca1aec6d1876b0e06380c2aa826302460b042ea82450cb9067619a8f2682db11e431b838f01e23bc4623410b88fe1e2a081c12f1d5503061a08baa80fb30dc0d8831f1bc619342738585089211442d88b870cce199428e805280bf18ec0078daf019201f200dc0c100be0c7c00d80a70ac636fc0bf81cc8183006c060810300be097c3378b248207062c594401b8316006a060c17f0462017c18f80c1030a076440280a70ac6345c12f8e2d1b7e16543358b5f13aa26040ce8ae0818308c40ec89d306c20c0402f831f014e158c6df80c115fa2d3c55d810b15be2f3c51840c18602017c12f834d0d0a0c7c05385631b7e0ea445c8211041e2aa43ff8a93067e1274166853502da026c386870f0246368c35e8173018209cc55784731fbe058c08180031d7d09ce2528272841f0c0402f831f014e158c6df820f179e28c40858b4c841f017c18f80a70ac636fc107427386ea39d2118c17f0462017c0ec825f0cd62dda118cb7306c207644e9805f04be184c1a6868501ba2ae402f825f0c260d3434280dd0ac6029c1078bcf145d083e1808b4d02160b3c56e41d9869a006a0dfcda3037e0e042aa81d9017a028c3b6802083f31dbc36486b08397031c7ba41a584e60434795413f88e6178a02fc05f03162c92093c3eb057e1e842d78c3480bf0aec09f8afb00be2ddc1188b3d090a29f41a6818512fe049c56e82871816155c2ae8b69034a0b345b98a2f0b721f2461786310a56014a0d2ca7d00be04fc57d818512fe2ddc0938add18162da40b48b5d08e60cb417f8e69188e1c3410a8446824f0b1c5b982c90b422da424f82ff10b639a404d870d0e1e049c3b584470d7a1bdc3558203040239cc0d287c316b904fe0bf81cb00be2ddc4e9813f075e28ba09fc9d304622cf40e5805f16ee29f456e813f059e28bc5b98a1300f23e2c242834d17621c6c16e85790aae132a09fc18512fe0bfc0fc8b73093e0d041968e4f1766026c386870f0ade048c5d583810d7a083c09f82dd03c239cc02984d516b907e624f82af1e622ecc04d8b690e1a1c3c2b781231b461dac35e85550d5639cc05e85d505d62d7202fc1cb14fa0bfc1188b3d00be2bec15d8485068a0c9c0c2897f1c9e0a445b9870d0e1e368c35e87c716d2090c1688add051a2d7202fc2bb04622cf40e58b4d05222dcc53e82ff093a28bc02f81f915ba048c167809a86130c243e085570aba16bc1e18462868b0b241668add0e5a2dca15dc17f13a5072e0e58ab8850f0c6c80184f680bf121413682bb1fd63204143805e8577) (q (ReplayFast.packedGroup 6 0x2eec0a781350c3a07841a184ad0d02006414e803b1dca06dc74a401984da04d430e81e1068612b42c487271c5600643e84117816209b408b81fb906e00cc0ebc2871239045e05881350196054408d8912819704dc1c681b6816302c404080cb030202040eb40cb8ad612b41e383e50097012c6c540b1819602040c080b103ae0002058c0b1041e04dc0db8117043102c625680cb016224742df84311449075e256868281630d1c09b8e1f036e045c0a885110162112c22d810f80320eea065c0cb021e2f140eb81b79d5a08b2087c0cb010206dc48e821b03f610e41118235021e08f410f8226847b2a9c201802100e23e2210fc23d011a087a11ac0810446046c10d80771fa2023410f8227817212ba111c46b08da262210fc3690e6507ee04080cb122606de1a384a7026e387c75682c7045a14e47de811700ee06dc715842f07e2172468f81fa83af1ee44894121822e05445bf829c81970dac0408f870242247410d80cb03ae12ba090caa7024208b2040c63b063602041368135187e1f5c30e820d03c201d41c8420f886e2472040c0b91ffe02042dc8033043e247424784af0e621dac218820e843f129c09b8ead02f6045c740829c807f00fc58941d78e621dac1ca4145844e23d2040c181095a1a140a2891d1162075c30584ad078e0f946c780811a6a104c6c041d78636121432785b1048219442ab805303ae12b41f380b90103182c6c78d411aba0aa40404145894e04dc756817b022e051410cc07702a105160c084a71d5a04dc0bd8117068e387c25686850e520c6c31d8159028a0f1c1f280b71fae32cc6588cfd046a228417c826307620cfc10c84af034621fc39882230666085410f87028763357446283b118a222ac28d8d8f0c3236221d8ca6d114905162538ead026e05ec08b84ad0d0a0c6c24282410ca2193c2ab85b1043a08d41a38e05026e0514628842a828b094c28e8144846b0bb46f98150810323bc2eb88f2803b18f41a48a87062e029c04082f30039020618b8207014e026413b823505a6020401043ad81fa0e6204cc20d018e0e9404c808a8103032404041f3891e1b420f8c525085503a60dc81f303e213ec07080e8873b15dc2ff86e284831334267824087370f6c5a4421b8926086a087c10f075509d62de827486bf1acc07742df8cd613aa13ac275078602ea13cc2ed05be3f644d242758b7a16b4311835e83df06e41e140e981d207bc13a4041991e09e4176804084f309e4647436585da0d9413f4399861611b40b143698d7a3ffc1b48888872f0bb413883c304a50e56452868b116d0e461a38159194a087414d43719f9e1ff21b5c4ad115d0da61b38ff9118d0d7e1e187fc85c7093c5df88aa8597075c6d342a58622376213bc207062e0dc213ac9e704a101960328356847b08343b6412187d6048202dc05b00c6062c48e4223929e10fc4a4406381b6088c02d8063031611a401c890c843325b421f897080c7016c0c5806283eb10f45b3407d930e169c4ba40639206036c02d8223030e018c0fa84f311120dac19a8495072a05cc056807c83eb016c11180db030e018c0fa8169124a10fc1b54063894a086406884f3111208c448a80ad087e018a118cb79087e2d8a111c05b0462077e0c5889883a3270c2b889da801b003444088fd01d622f2054c317015102b618781d080fb24442d3892a80b701f406d8231015a247459089cd0652055424a8223167611a413a8b6f0c6e0c0c12e8a79062e06144be81df1b461c6402d81731b2e2dc4387823d02460ad47278703054a2be213ac5b9030a25f4180825d14f204c45b882cb02ca28a404685028447088c5b7818512fa097453c80a705c628a2111c80504ba29e20a3c185123902b603e80db04620da4056814704460e5c13b897304ea041c1af4373943a0f6450b435f862e12547db84af01861ccc02d8b5484eb25bc13a853712e909de11880db00fa02b41118369072e09dc0a342d1887a25e213bc495057609741688a7114ea14a40ef426184ea25ba111c369028e16e40b482610faa09dc1af83730722169c165822314390e465a1856716ad0dce4b7898707a225d21afc1470b72098412e8a750b4e2a0a13bc1850f2606ba0a3c9bb028e0e5c498825d133e276418b89c30152064a0a3c9bb04ba267c09889db028e270a056c23101b601f41b48277072230bc1af837307320c5c0568a39127e287402d873a815b01e40ad80ad0f0e146c40843999f8e142c12e894d150229dc53a8de90d921af43b187370eb50d7e1af850b087a0daa1c8c23101b60e4403e4397830a0dca1cac0c312190dae5a285a716c9035e18c85b906d615742ab87c9185e014c06b83970c6109de1b4839112620e544ec827704ba267c05382e3132109de0068276872b20140df4391830a0da41b9c00d035d0da64dc849506d22c3447d818512ca0dcc59681df0703368c1c44373961a16e41308b2f07a22c5a1b4c9b906e625941b48381071337a458b4381965a0c3c23686c90d7a1d8c0ff87370c890dce0c288fa86d30d7c59785a7162d07763b087671b461a640b881dd18650986335826080fb0e0406d818506e6125419a807d164225f45b6885308da0c041b4838916dd0da65b6843f177a2d6203ec0db06e60e040c2807d06d20e441ca844116a50e56180846d066a37a406186c91b46) (ReplayFast.packedGroup 6 0x2c32049c015010e06140c5811b095a01e4049809d034205ac1958fc7037206dc0a881231b2e368c08941b782121c346d181b683730cac06b81b7948a365a0d0c26d03a61afc61f8fa90042031c106853a82d719a424a8117023a12bc1ea81510246050c0b587611b4605c41988ae708722bb20b5c30d0e56186c5864143964610e4598411d8e62368c57587c71641045e534843914c902760c5811b0b8a1ca470086a505422f44114868505ca09c413781b9078612e40e581428127021c03c8015030a046c0b4809302a2048c04e832b1f8e365c6d1870d01ae0424089c5ab071e260a084c985160614d45bc40d79b461c347e380d70b5629fa06bc951150a14d452e409d810e062c00a818502d20274256868707d6125408d8669095e299c596830d01ae2b4402e40d78b2a171c2d986450ec2368c0b88e0306622bbc2528362813b12543988da31b2e05c41988aea810f00540198015010e027417540b588722a12055c43914fd0276241811b1eed021e4588071002a0064256809d0cfa1a1c04382ea813b00642568116810f021c279856a810f046c188839d010e02745e8829b1fde06e413883c3021102761a485c70b660f0c02982531dfe15240ea8e0a810f0d942d9822880e32ef400ac015030a006444c8015030a075c2568019002a0684043818500e22ce405540719d5a044c18c811d090e01c404e40ab892a0f1c25787330ec6071c481409d838a05ac17282ed013a02ac3d88c4502a101c6756811306320474243816b013a02ac3d88070810f044c2448be106fa06142dc858706b6400c11482e504e2140404381b701ae02d425c41b789560bba0d0c015030a3e1a038c07102a1005600a8120815b0f1c25740158032005405640cb83be26e2033c4391399010639986bd0dca26ea00ac2d10196019c00a82390342010421e8af7036e2d92020c31b0c76010416241b78c7211b419582ff02aa065c35d870d1ff23fb43f2821501fa0d6c131870905b21ddc36786ab0556365a0cbc49508da059c257832b06ee065c22341a1887a11045b040cb887a2c740c5891480b32c3437286bd0e66016425740938682032a033c015037a024c00a81bd03420cac0338b6108722d64626824315ee0d4459b406788da00540de8495087e10c45b68243167e1b9435e873300cd068600a81b7034106f61a4866b0b721cb414882df0892199c7448634834306840c58b1c8343068447c41b788da0d2424a8015036e062c0de866b0b721cb414882df12a6112402e8667095e0f0c39985010d7a0dd414e41bd802a06dc0c58b1e836f10fc218891d0cc224920d0c66f0549005600a8121887a29da074c52d0f59030643b86390dfd005600a8019015b10f44e54015802a0b42049c983087e25e200ac97b015a03a40498015087a2c741c78b650416030457b40ad92f6024c00a818b124e062c48a8637037a02b424a8155121a24a47aa855507960f2425787310e661c1435e83fb1fd9005600a80e9887a2d8a00ac121025a12540a7832b071e368c6cb8173024602f415a8015087a2d643e38af6802b0ad41a48c2f0bde24d421585770aea0f0c73b80150c6203a413c8250829f10f458e412d887a2452090c18b01a2075a049c09304620484256867d054a04b458f838f16f61dac10586ab06262c02096c43f163a07dc5b24093812604860908b6108622db2090c43f08722d62049cc4d1f0e062c1188093160210fc57b40938616125413d8331163e0e3c6d1817102e6024c21e8b608127011c21f870f108a024a08bc2a50321030613680c08197074c60f40b987aa0db41e340b188d611b44a840818ec60d142ca87151ff624ba03bc129013501d66f081f103c901061368c3f00ea0574119401982fe0d1c00c80410aa601dc04080cd019e01d414e822901621bc431886350bda197c35982528163010400c81e1010301dc2a98347029204cc0a5829d0452323c5e5825704a215d40f581e30c6101de2d68274808305f400c8041100e06042568ba3019a02c403a831b010202e403b81b7041d02e618d80cd100e0d1c1718df309820e5c01d85c3053902c6256818100321ea40208807019a01d40588137036e01dc01b8ef90a2204840e78de509fe2e941f086870fa102c600c8041100e033403a84ad03021ea40588c9700ee21d420183ab047a3aa46f2860d04522f02058c1810032010440380cd00ea12b43d480b910ea3b9414e86df0b1202c205cc181003212b41368116808305f400c80b90636053c06581e1029204b4099814b008206843fe85770aea08741c8829d04e207ba0d0c14902960c6c43a84df034207ec5e282cb043907ee099812d068e0564201825b041a0e9a0d0c31b09520d1c60d81a1072101060a4831b068e01042e185b107860dc205cc4ad030200643d4814f019621d40f08149029607ec05c868701760f0c2d9858d178a08a45688fef080602dc04540b983c205240a58133095a1ea40a780cb10ea0d1c0ac8de5178a0a741148687017639b405c850704a102e625680b907ce36246ba83791b0107ee00c81e10292052c0c080cb095a1ea40a78875068e34c464c82290b120f0c12a41e1819a033c03a8fc2829f09b409a8c3f02923f0c0668074822f04d430e824f0d0e02ea058cbc10c190206136824a803305f404080b104da060408b81fb04da)))) (q (q (ReplayFast.packedGroup 6 0x1ccc12e8d9700a212bc0918081010e160c55f8a950dce2ada043c085146e392c5804085852228e408f8b02810312546d181730ed602045558d2b1581020624a8da302e61dac3db865b1d3a0f2457a407d802a10f456c4071860211b400a87310e66368c35e8d9702c6048c07e80f51401010e03e8954804f1cc439c8da30d36365c0288123004d00a60148009002a26bc01d8043070d01b60c989ba805300240328009005200ec03689cb1e3e10fc4eb829113b101b64e58e730d761af43b580698e1e01440d9899113b608944da4065837e26a2030c04b14c6015e7398a4a80971b941cc8b09020a2b22021c7330d7a39cc4e5403b801224c2014c015135d009e00c893f1c96134a006c1390682040c010400b8386010a004c18100ae05f4043800d001205fc00584ad07ca0f1c2b580270c2a1a1c025402782fe083a008c069160d0036043817f0016002425683e5078e004424080b7002a003406680cf05061eac2058407123a0d5c2e085af07de0f0c1d580bb0ffa0654013803b046e33ec05540278016009c3fe400d810e05fc0058009095a0f941e380110f4e2e8c0a481350296019420585c10b5e0f0c00687fc80230d2c0cf866b05ba02ec29882ad01be0f0a006c875004d00260c0808702fe002c0be80150012185404087a68013015c00a800d001605fc04384ad00220c8c1a584a90c7a00a40a480cd019e0a0c205806d012a01840048d5a80db0f041c2401189521ff43d483c101c2102c086814b02f500360bf842d0016021c0088149019e0334141840b0b8216bc1e18015001a02ec0ca817f095a0f9c2f48dee80230034005863d09520564043847f002204d443a84df0266004c22d84b70a4a0fb41e1817704a901865d28dee80af05fc216402988fe056409980f90026329417c845b041a0a0c2058cb507ce0ee2013c37b0cae0e2a006c17f004e10b400587fd0292021c06780cd05060032013c00b0ffa021c0bf814b001a10b2009c47f08ca0e94085400d8aee15d402b840a801706040428087001605fc48e817d00c225cc00a8013094e04dc73a85d500da00343928027065a3fa43b7876b0ec6191c01483d9117e238444181530df23c340b6400d810a021c005817f123a05f403084a7026e39d42ea806d12e6245c00688f480c3021c240800b02fe24741f584a7026e109c73a85230baa05f4042806d092600547ff80d500c231ac62d810f064a0d1c77480270cb2102408080710f3e1dba030c4a7026e39d40ac83eb084e120431d86f300c2022414187aa81ab3ffc1f58f81078e3fdc47640858302045a040c0e701020fac2538137084e018406a8c35074a021404a8f8e822f021c0bf800b123a039c216410f826e31ac192842281cf0fac2538137084e0d1c70f8061019a042a040c3eb094e04dc2138e750a46056431d8bef0746015c0fe406d82fe24a2029c3050c720cb43aa86d4801705f40c0800b02fe0f1c2478fff111212bc029873311da1af409a81451fbe01b448b85d5010210b2036c1a3121100de72589ea801705fc0c0842d095a021c0bf806d11da04d40d280090756392c458400988fe002c00481190216054422d8037021d01b60bf818100a7014c494806d11f5038608c840a81af00544ab40b5859205b2058c01514a1021e21e817f122902067b188b080e321ec12e887c80db1a2c6cd805080cf0b24167895c80a7005447140198576255200ac27b002a10dc02d4015802a00cc0368019010e06144988015010e0614036801908da01c405a80b100a6019c4ee89cf01d6123c4de80810e66187c2574067802a021c058805300da006403340b180da006405889d681970f6c25740b1816a01c404380b100da00642368185136a14d438786bd0ec612c43e740b580e202c400a808700da046c00c89a31342266c06580530169032e248830108da3a144cb80cb1cd21dfc1f587130b2a2b4438581411331032e4d080b588722672058c06d0032032a036c015006601b204ec05d095d024e3b087671b461a640b5406d810e0614049893f002a09ec0438185013a045c03681c101623f1c1fc80b501c206da05acb7908722dba058c94d01623f1c195849504f6046c1fc840b0b2a02d432280e101ce1d8205ac0b514f501b608b809d012609ec00a8087030a0fe40388fc700da0474386870f1b461af406b84d30f8e25f206bc1b716062de419d8b6e80db045c13d8015010e06140388fc70656027424a83f901622a0406b8d9702e60384036894f0872252a036c32b092a044c03685ab0fe5047649f8a370a6a283208bc09d002a021c0c2818b092a045c0e08669023a12bc0a1816907aa0db402e411d802a021c0c58185022e070453386690e661d8c5968ffb0b2a1cac4b283451619045e04e8015010e06140c58495022e05a42368071023a12bc0a183d501d60db45878439161505a64b3843912c50276049827b002a021c0c283f902d2014c04e8fc713d628e4070893f036f11ac1958495071e039e08985ca81c3046c36287690fce1d6a029cead023609b41a08c3f027a1f7c302840b02a217f42e380e700e6038413f80530042095c2a3808a813b09ec00a8087030a062c0b4866907d6125408d83f914ce2cb4186809d0ec21d9c6d1869915d62594198816b82e2044e6d1863702aa05cc0cc806c813b3fec395859515a2) (q (ReplayFast.packedGroup 6 0x3eda020c495017a0cac0b986c91b461c34367804100a6125405e832b02e61b2435e8d9908da3edc0588e7301fa3f7c04683d50109014e23686bd1fbe0cac1808e4f1b32054c029825d042a036c7398faf04fa0b6431c8583157e2ac41788ac08083125405e832b02e61b242368fb7008211b435e8fdf011a366407e83d5002a294473980859c6229da020c32b092a02f40b98da30e1a1b2435e846d0d9e3edc029846d1fbe0cac18082151c9e36640a9804100a23ebc13e82d90c72021404ac3db16a5021604283db16ad010600a80b68077006401d80091386267c020806c80cb04bc0d2405388da0a1201dc01900120194004899f08da002400a803b135e014c04a870f0e261af43b1870b1ce6032c4e289bf1b7610e44e381271381025600a8009007626bc028805313ae26d421c80950679014e004846d00a61c4c38589c3019712440654053802a00244d7800900a226d408f89908077002400a89af0366270c4ed83db00a500660048e1b0076125401380bd065605cc36787751b461c3400a895700a23ebc00c893f01be0386269811f1305037e00c84d3130e3d542b7871a804f002425680270321035e35d86bd0156377a029c46d02a612bc39987390d7a1a6c6cc80531fbd00e658880391539035658c8057153900fe01f8b13036a2c6a067ca9f00ae2c6a066c33703b502ae6d1876b0f3102467db82451fc502261ed8441166901f6234803880e326ac4e08051083e26c202cc46d1b323f7c07e808d000a03bc0378073029a00840d283ef01f60b941768c8e8053015c58b402780e21254013802900fa11b4533805908da0fe421b8b2108822c5c59583db095e1ccc35e81ff0f860e62006c6e51619002e04c85f1023e0034039800b01c101f6013896480ef0d2412640718012009c4dc4069801226e2013c069004e00640388a4908da015c53a4071805201a4013801900e201dc220825d08da125406d8aab157a0f6c17884af063a2afa03bc25d15562a8c0da86e480e310dc220825d01b62af455b8ac1083e01f454a403782ba004a013c069065612540148015047201c4013830100ee29443f68a71086e29e401b8a830a1e296c1648051013613bc3868713024a02446d1870b02e6064c1514037802a294411c807d14b604f401b4077886e022405580770882033c06680bb0a1e2c02067c0cf0a1e031203bc32b02aa0b2402880770dc21c3c5a08b3b0d7a366407e87aa8157022411c80d50156035c09e8e4b0882107c51b40d79676091c5b840d586560b2403e86e11685033e57880eb1605033605980ab95e22bd40da81aa804f01c4034801512ae25bc0138087832625d2038c069092a00a400a80ab08da01c4528808715020c7425783db14e9021e00a8a5104720334541843700fa29e452d841f088229fa038c0ab00d200a40388087019a10dc062847f07d6143c0ec8def080a03f42ca839914aa1af43878108819b0bc409380bb886e11045b64087810e10dc038844108da08e405d807d018a033409e841f1c962d4c1ed86ae819b11b424a8af5016a2c0a062c46d092a2dbc1cd837e817711b424a8b7d16ae02d618e80ca810f10dc038844108da08e405a8b7b16a62db403e83db1602021c35740b588da026411c80150b6e038405d807d016a0fac20f84dd057e03f414181c9073203143a886ba816b0e6c05a8af881770c041958b71083e13745828283059201bc3a6407188da125400a8071095e02de1ed8ad6815701a400a8957004e1254014843712fa11044ba898307b612bc23580ab130902d600685d5122d02ae2db80e101320fac26e82bf05060724062823a80d300240328029001200544d7899f126201a44dd86e50d7a0276399838680d311b423f809d13b210dc4e683eb08820bd44eb876f03b201a204ec437139a11b409389db013a275c16787bd01c5027626e841f01fa144c4da40958a1e273202bc3350186012e1ed80f6808b1ba454c4029808a00a40048b1d002a25944dc8acd153639cc1c086ba808b00a40048045163a188400a896500961af439989b9092a0272025c04b00ad01160148b1d0052188400489651372125421f8431047200545668a67163e0c147398f1f0d761af45968da30e660a442578b2f067215540228e02810f04f47254081862a37a203ec30100a2065c38640778602099405a404d859201da022c76b009a055431c865b0cb20f2428480450e0601f422382690eb101161008203008901f60aa8639088e1c0c133812a805300a403e80810112021c5388a771ce61af4399819314e9021e014807d010202241958095166e09743708a2515620b3c164808716c22bdc08f8b64812b3f5c0408089092a39cc35d86bd1b461c3c399825d1b2e01442578123012a0dcc5558e4b15e902560c983731546392c5784089802a01c4569819315ad02067eb80d7092a009c13084ae80fb048401482d100fa0204044832b04ba2ac404a8da30e1a0e3c0288faf010a2d8204ac25d15620c041958d970246289403c8e4b0e9a0b2457b408980520b4403e808116ca02245a2408781122114180846d0656125411c80870e1a1c3c6d186bd1b2e05cc0b180ff02c90226236832b092a097455880870e1a1c4c6d1876b0e161e52043c051144a2bdc5d882ed0a750206236832b092a39cc78f843f08621aec35e8da30e1e) (ReplayFast.packedGroup 6 0x3662032c06502fe26e4011802d0016019c20a8069091e12440f98019138e00dc4d58f1f137d01a6005802300ce105401689a9042e11b4257806913b202a44d74069865211b4257806113b1019e016802308da002c4d48329138601b439986bd13223f7c6cc808d01fa0d4c4d780611ce627644e5866b0d2901960bf89b902fe00b423689a903a2276c10b8fe280c71ce4030869b00a2283a030c3070e661fc439c405f8f36002a027c07d15ad00e601c8b1880930174024835d1535010e0bf89d88047062c016805f00c205fc02784410d86008c5958063001605fc361802d08da2b8c5bc801d0152010a031c46d16f202d45a940238882017c0328063005a002c030817f009e1b0c1a4820708da12b418f8023002e364c1ef804301ee1ccc05e86bd1e8609442bb8067011a3f7c39e8ace80cf081c1af822e80cb002c030804f095a03743438d270175018e198832b15d90186016805f088211b455e805716a5017e220817f13ad013e030818b009e1104016800b02fe124c2368b2b13ae0c0402f8095095d017e398816717362c02027c18b00c2017c016844102fe2cac23689d7009e036c0668b52809f0254027405f80be01862208b7a80bf002c256868504be00b4220817f1b2611b44eb8b2b01222af2027c49308da0244257831d1585010e03084ae805f0cdc31c823e805b062c0c28965005a05fc498802f130a1de4021805f12de013c0348954809f25d40c987390d360144027405f80be01944aa405f8ef2260c24a82fd087a25e401b897d009a013e070893e808705fc498802d005e26144c3804308d6125417e800b009e12bc130897507aa11ac05587610c3611c44bc402f82fe24c4016800b095a0c7c0178469072625bc0538d170ac6097c6df836f00c62552017c00b00be00bc4aa806300d225ba031c32b04be19ac4ba89830d8e37a202fc98700860bf4103801712de021c027c73102ce2e6c269402f8656125417e82070376037400b806704c200ba016c063009e25bc03d806300be26142358957001602144c181f7005a261a042c00b12ae0214016c63d06922a1c016893e810b002c4ab820909a6013c4b7806300be2614181898702ce021a027c06300be261423589570016013c06d806592ea11ac02b404f814e0c0c18b8207003a36fc179822f130e152c0278f9703d22e0c269405f92ae002c032896f00be01ee06d806980fa25d202fc00b0046017c4c384d3181625f413584d3181625f43a88731010d019618b80a70ac620146df898308720062031c17f1261008e31e834900b62a1c0d681e70a96157c04b80231b5900de31e84a507d6176c09d8037021501861ee808880b7028413b40418822018a01ec49505cd009e06d8a8880130844004401984f6016a009c27b00f5004619782b080170044461800980160044004801908da12541e384af0e661af437289028017002c0088019004e004c49289270eae00f2005c011001200640138013001624940208929087211b424a890d123a035c1d68cb6808311fc115803d88722472013c009003211b400984950022009c07580b9095e1ccc481803b8d7a1d8c23f836105e9009e009800b1f32004449340198016061c00888888013002400888988027004c0088914802b247c2154013802600447c240138022002c0c3800b08ce002400a8899092a238c218891d01a222244948e7301ae2432008c18b0017006400888c3001601a401d84690022004c00a88e3065612544928faf0e261c2c056400b802201a400a800b004e238c01e87130e16064c486403d84ba014446b88b10fb61a7a013c03d00ca01a400580270082018400884950026249c1e3870680d3004c008890280cb002c0a380090016009c020848f00ca01840098011113a0a54383406580260024008889280c30c840cf40278022247402082c1004e01844948c0b04ba01940e388d711da3a743b040658026240a030c19b0015012e2db840a808300440eb403f8a7e15cc1d0874a8027004c00cc01111f5004e00980111185004e0058019002500f600882ea8027004c0088f868033006408a8cb68033004417580138016055c01f863d003212942f7803d07d61b34009403d807e00642f78011007a249c23580110016005447189150b461e0c21688b10fb21a7a00cc03b002a002c008803f11c624742188915022a121c004842d116201042f88019141604e416e8d0e8083125417f869f1c6e0b2404d403f802210dc48e800b002a238c494842d0eca00f401d80110016203c49389150b4611c43c187611d3a1a7a01ec00b03360044096403b8022009e004889880330d242f88bb680230614005400d87b62c5a005c03b08da054c00c8027017a002400a803d0082002c02e80f7095e1a7416b833906621cc4399803f1bce1af40088061001a297c52b839f079e143c375841914c9002e00c88fb00d200ec00c8015159a2cb478f8b1d0c3e006401d8015159a01a45968f1f163a012c0208009007a11b401380bd01ee12bc19883350e662bac54d876300ca031c0648dbb01460a0c0058b2a80d3012c02080190076009c05e8b1707b611b407b8331066a2bac54d80b308822caa029c0db1ce62a5a025c041003200ec2368027017a2c5c59783390095010600c80688077259400cc009095a064400c80270076010405e846d020e))) (q (q (ReplayFast.packedGroup 6 0x11b4004800500761ccc0064005801600141038009002e000c59640098006010c24a802d08da017425787330d7a1d8c2a28043092a00b4236800300ba12bc39986bd00462cb4019846d009603f47358acc800b003c002800300861254016802308da002c00a8009095e00a40094015892a11b420a80cf001a1cc4399876b0d7a3d541ae8052801f008c0218005000600b4236800f019e00dc00184371641003e236800b1e5e035423f8495095a195406c8683083a00045758c0b001e003600684ae801f1cc43998da3014a0112000c0010b2a16ec227871505121d84319851b09190016001800500ba00b40018043092a11b425780098e621ccc6d186bd0712014a002c003005a010c011846d00160014004803900ba00b4021849508da12bc2f2873280130c7c0cf8b2e800b000c021802d08da0ce40244003808600b4011846d0016003c00283a9014e105400c801d00060f5400486c91b461af43868d991c9e005401d86f90db22b6200ac0fd07aa38c45b1810515c900261a48207065612546cb8173024602f400a8f4280071254016846d001600247db84af017a1cc43998739005e368c35e869b1b2e3f7c6cc8e4f005601fc14f86a70006206c1648007104d0066004802d0086003c00283a90016008c20a80210062004c02b804f0822010400c8b451e3e2b5a009c0db00262afa018c043001200b400780050752002c0118415004200dc0188057808210dc5a4404f96aa0106236805680630f541b68abe80430cac180849508da054c7db84af0e621ccc6d186bd1b2e3f7c6cc802b00fe0a7c35380030dfe18dc4068de910790016083800b004600141a48207092a00b423684ad1f6e12bc05e87310e663d0c6d186bd1b2e3f7c091808d07be0056077807900de05d45fb40139e3e0f6c5524005820e004c24a802d08da12b47db84af00da02f439887331b461af47ef808d002a37a450e83df0009005639986bd1b32036c01781051565004e011800b026219ac005831f092a00b423684ad07be041c7db84af017a1ccc35e8d5d1fbe366404680ef00f201cc7da8fa1009d003e021800b095a01640098207001e005c341800b001200b41d48207002e01041ea80230132029c00a805b00f201bc039844300420ef42b080311d5a288a018c0310a66174202dc32b092a00b401181dd0e2a165400040158016002401683a9040e005c02080230132029c030831700b63acc11782d30ab62d6c0fa87b1081e1f2400a805e80c3002c103802316b607d420f805f00f201bc03984430f623aec03a822f05b62f9202fc3d501de02f4064875d0baa18cc7078e5680830cac180849508da054c7db84af0e621ccc0178da30d7a365c7ef8d9900fe00ac14f86a70182000a007c01300b2010c24a802d004611b4256800f07be041c7db84af017a1cc4399802f0d7a3f7c04680ef00f22d6c0fa841f0ea100be39986bd1b321cc46d18d970ec60cac180849508da018438a84010225003e0058207092a00b4011846d095a0c7c1ef81071f6e12bc05e8733001e1af47ef8d99011a03f46df822f01de01e40378073191e165c791401380860164017806307aa002c053802d095a036402f868300ce09ec009804100ca02f401180ef02f201e40378ea50e8e18ca033c3db168a1df456b4065865612540b986c90d9e2d6c3ba86d900c9018e1d4832b005a0c0424a846d02a600247db84af0e621ccc6d186bd1b2e3f7c6cc807f00560a7c35380030dfe18e4438402f820e00b42368495095e1ccc35e8fdf011a1ce434d8e4f1b321cc46d18fb7017a12b41ef80ef00f200bc06d809102c100be1808153020a09f4513802f13e501660218023001601a41f5806700b2029c2858099083e018c1ea807100de042a038c09907d603bc064810a80c7002c103801707520cac24a802d08da00247db84af0e621ccc6d186bd0076365c7ef8d99024601fc07e802b02a20a7c03c86a700c6206c001405980ce0164021406780d2010c011800b095a01c423f80d9083a17cc033807b0d060f54319862f089e1464215814d1cad019e016849508da12bc3998067014a2afc0488b7c80f71a3c0114069808601ec03e804300d2008c00584ad010a1a0c13980b6810b00b421b80c480fb002c053802d092a11b425787310e66368c35e8d971b32048c07e815101da38c203dc04300e20166083800b040e1254016846d1f6e12bc05e87310e66368c35e8d971fbe3664091808d01fa0544076807b0116016203dc45b089a101a038c04300d2041c036404f81b6013c569406d892a00b423684af0e621ccc6d186bd1b2e366409180fd02a201e403d8a2100ae27e2034c02300160c7c716856300ce00b42368495020e12ba033c0230b6e019c0164065968a2ac41fa8b64808705fc4dc800b00ca05fc103802d00d2005c021806d00e226fc78f89ab01ca2632038c06d0016081c00b8043092200b4005817f08da085c25787331b920c5c4d7802d02fe3c7c4e5406d8016081c00b8043005a05fc011846d042e00ec3878733095e123c2488781003a01c2034c02d001601940bf806900fa270c03687331b920c5c4e58f1f135d01f604e807b8d7a1d8c3f48d9880d301a40bf89c3001600b40bf806d13961ccc35e8e73132203944d7406982fe27640bf89c3004616dc016817f00da019e39986bd0d72) (ReplayFast.packedGroup 6 0x22640c18016800b005c0c78013002e23ec17e80051252127c00c88890012249416782af01361d0409f891d024617543c789148013005c00489270cee0024493801911120014494863911f60cac0098017001a23b416485a1123a169448a82970b2a003c79988c2801f0b241328212801b0024493801911120014494801302aa003448a80250d2a0b5416e82db1186240c0d381cd0d7622c446b8da30d6e1a82006c0170012249c23e80191112001449480131ce61aec6d18e030aaa048c05e800d118622c400788d71ec6074c02986a0801f097447d400d8a1a044426b85f5001e0032004c0191112004447d40058026005c2518005123a0024492867105260a3c2f7818904b22224174842d003e249c78f891508f60fac30b8f7f0d45007e00b867104b20b6c14988d7094611f40168de302220f540284009800a247447d832b0026005c00c8889056e249c3368d27003e0022002c01711f60cac00980191112001449282b7059e05bc21a892711da245433680bf118610b418486e11205001600c8889002e128c00983b50ce223b425e8e450baa2454332802305b6235c01280050c6e249a009c031006624a401589250032222407988ed005e22c41d780128067005c0c7818911f6222401d8017005e063c47d8033094600ac492847d0cda0c6c3808de30b8a170c46b8915086a247425f83d5035e014600b866d0946097c2ac89030c4a0924486403b8022249a019c0170066063c47d4033802e00bc01d8033124d00ee23e857e806700cc00b402b805e005c1f18927005623ec019c18900222222009c01311ad00c647d802b831e005a008c01106560d3401d80171e3e0adc48a8925006224a42518c8711da014415e870f0e8a2472008c479061e00bc02b802f06560d3401d815f002e1b2438780551c9e245402c817102e6048c05e80111252016c71b83b5124a303445880fd0db600aa008c6c90656057c387805902e2048c3b7834d006607e432c801111ae175475c88ec80b7048c69388ed00220a9c15585ef1a8e39dc215405580aa016624e890c80ab0cac1fc802f08f20c3c049811b0fce1c5201dc479061e005c01d89290ce219d449288fb070600bc02c86c90e1e011c476826d11621dec48e849900ee10b402a86db0236245202cc017007624a4338892508f219d447d8383005e0c3c02bc6bd0ec60d9c32382211716230a01dc643002e00ec33d80338062245478f802f11f600cc46188b1085a082c1d788ec80670c5c01984c705661c3438c88d680670ce424f8b8b0ede1b240fc86591c06235c155820911d900c647d8479002e00c448e8c0b11da00cc01780570d761c343b08e6b1c92393a02bc7191d3a235a01dc655124e11e418780170cfe249402b89150062247427482fb1816165401d879711d9015e1878f1f0b3600bc3b087630ed60d6477d88ec80ab3c7c01780170ce219d449288fb181a0cac7dc80fd059a22c436d88ec80a70b7402a8690809f013c01780e50051013e0288037015e00a2026c01d1bd200f2025c1850081008600d8020809305fc021401f87d611f431d84a1003e0d540f684650a860b84312845709ea147c30b403b831e00ea001c003180d006e001801a808b000c5b440438006274a01fc00314f900f60018b4c8073000c5ae403780062bea01ac00316e500c619c849f0e8a1dbc36486ab02e21754145402f806e238a016c47d0cee12fa013ccdb1d1a2f6a011c3491db5001e0018b250003000c0c6801b16ea000c000818d005e05fc4bf8b6913a6000c56e82bd15f6000c0038003169a2b740408ab8800f047c51740018006063400d8b75000600040c6897f15ba3c7c5ae40018006063400d8b75000606340bf8f6b000e00bc00d89d312fe2da456e8b3d0d062ddc01e8c0b1e2e2bec32d80010ade107453e825d007d001e001802f031a006c01c8b75000605fc7b58023000e0ae451a863708ee0c040a9849b01d6010c78b8c4701c60d3c5d980f1013e3d2404782810e1a1424016854f0a9a166438181990409001e00380031469001e001817f1ed60c0424d80271e2e196c0168031000605fc7b580eb13a60c04003806a8063000c4fa402d800615c450d40278006126c23b83f915b626b456a809300621c5401385951d3a1aec35c8c328047000c23b8301003601e4016803515c22dac4ea802315fd00d60018f6b0936010c78b8f490baa00d400187150f0607744d9404380062b6c4d68c0b158d00b60018b7700063dac24d803b1e2e196c7a4856f0baa1c44603400780061be436489e9000e02f4016403f892e18e40a98479071e03ac6d1876b1c0615543558f550bbe106c3828083079600fa018c4750c6e12640aa839f07ea1dbc3b987750dd61a5c36780308083000c4bf403b80062b72017c003005e06345b9402f800600bc01d818d16e900ee01b8039031a05fc00182cf1b761da434d8e4f13a500e6001818d12fd00de001818d15b900c624b819d0ae2030c17b402f8006063400d402d89da1f8a015ce4b085900a60018a2e80471264026402180062dd200ec003157100660c480178006248200ac00316ed002e5928003886e002c00180d28027169c4864011911214d4492400f8a360b0a006c2890c65002648a828d11d900163e3812902aa0bf416482650021000e0c58003029e000c0218495005a)) (q (ReplayFast.packedGroup 4 0xfc074815b062e06c43c3804d002214ac36488110d7a27bc2a0400d803206140218041000200bc010800b0006001c01b82cd006a00a403c80e90012007412e803f1716005a004c021000e00dc072803f071e368c3e38045126a30bc1e140018032012c005827b0042000c0af8479000205fc02183831e3e00d401c85db0246001c01b82c900420c0c00f4003802a000c00e80050036006434181850042002c0bf8043000e00dc02080f3006a082c007803f1bfa1c340274003800a000c0bf8043018600f2001c239000600140248cab0029001e00c80230026012c010802300860064005832b001200bc0af82b7000e107c01a4009800a012c00c800b04da008c021832b004a00340048015093e380c2aa86ab0cb6048c2ea8eb9048a0072006c00500421dbc3b5800c804b001401280208013001400c800b004209b40bf8c4d030a010c02280410656002415a81230f8a00963648da3001b1aa41c78317007d00260028021030a010423c817f0086313402284990032002c195830304da09ec01a800d07f2024c38a80290b2a06840d48008804705fc002401f8136127401e40198316001200bc6c90099004e00c819080230c5c13885ad0531003e23c832d09e2027c38785950ec6009c31a400d831a10d401c4009803a097401f4005800a) (ReplayFast.packedGroup 2 0x140c6800502fe00840c2804108f20004017801900160c0c0038037064e00340018035008e03c4623870f04422e2c01f40038052000c007818500860104000802f00f203a4004400f803206140218041000200bc010801b00160074014825d00f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25259 : (runProg 6 (evenMask 217) (s25259,get4 s25259 0) p25259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h36 h44 h56 h64 h76 h80 h92 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25259 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4402,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u29 Z1050 29),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u44 Z2152 44),(R Z6194 u98 98),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3043⟩,⟨⟨(R u1 Z206 1),(R Z4757 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1317,(R (R Z5504 u56 56) u120 120),Z1317,Z1317⟩,⟨(R u109 Z2361 109),(R Z6554 u98 98),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3313⟩,⟨⟨Z476,(R Z4869 u8 8),Z476,Z476⟩,⟨(R u29 Z1503 29),(R (R Z5702 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2555 113),Z7082,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3585⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5186,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u36 Z1825 36),Z5958,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7775 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4488,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1111 24),(R (R Z5395 u20 20) u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2232,Z6272,Z2232,Z2232⟩,(R u44 Z3072 44)⟩,⟨⟨Z285,(R (R Z4784 u8 8) u20 20),Z285,Z285⟩,⟨(R Z1359 u92 92),(R Z5551 u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2409 109),(R Z6598 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3352⟩,⟨⟨Z505,(R (R (R Z4894 u8 8) u56 56) u120 120),Z505,Z505⟩,⟨(R u93 Z1536 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2614 113),(R Z7490 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3680⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5219,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1894,Z6012,Z1894,Z1894⟩,Z2964,Z4136⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4652,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1154 24),(R Z5417 u20 20),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6392,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z315,(R (R Z4805 u8 8) u103 103),Z315,Z315⟩,⟨(R Z1409 u92 92),(R (R Z5583 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2490 49),(R Z6672 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3455⟩,⟨⟨Z554,(R Z5085 u20 20),Z554,Z554⟩,⟨(R u93 Z1590 93),(R (R Z5812 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2708 113),(R Z7611 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3774⟩,⟨⟨Z930,(R Z5286 u103 103),Z930,Z930⟩,⟨(R Z1975 u98 98),Z6078,(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z2989,Z4252⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4696 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R Z5456 u103 103),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 Z2325 109),(R Z6500 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3258⟩,⟨⟨(R u80 Z384 80),(R Z4829 u8 8),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1487 93),Z5646,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2516 113),(R Z6840 u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3501⟩,⟨⟨(R Z693 u16 16),Z5141,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u36 Z1723 36),(R (R Z5847 u56 56) u120 120),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2779,(R Z7735 u98 98),Z2779,Z2779⟩,Z3873⟩,⟨⟨Z980,(R Z5314 u20 20),Z980,Z980⟩,⟨(R (R Z2078 u100 100) u103 103),Z6134,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,Z3017,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4408 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),(R Z5357 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2185 u108 108),Z6212,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3047⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4764 u8 8) u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1327,Z5516,Z1327,Z1327⟩,⟨(R u109 Z2365 109),(R (R Z6566 u64 64) u98 98),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3317⟩,⟨⟨(R u76 Z486 76),(R Z4875 u8 8),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1507 29),Z5718,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2586 49),(R Z7144 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3596⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5190,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5976,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2921 113),(R Z7807 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4023 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4523 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1138,(R (R (R Z5404 u20 20) u56 56) u120 120),Z1138,Z1138⟩,⟨(R Z2238 u108 108),(R Z6292 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3089⟩,⟨⟨Z290,(R (R (R Z4791 u8 8) u20 20) u103 103),Z290,Z290⟩,⟨Z1369,(R Z5561 u103 103),Z1369,Z1369⟩,⟨(R u109 Z2424 109),Z6610,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3373⟩,⟨⟨Z531,(R (R (R Z4900 u8 8) u56 56) u120 120),Z531,Z531⟩,⟨(R u29 Z1555 29),Z5746,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2628,(R Z7522 u98 98),Z2628,Z2628⟩,Z3735⟩,⟨⟨(R Z904 u20 20),(R (R Z5231 u56 56) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1924,Z6022,Z1924,Z1924⟩,Z2973,(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4660 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,(R (R Z5427 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u109 Z2313 109),Z6416,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3195⟩,⟨⟨Z332,(R Z4812 u8 8),Z332,Z332⟩,⟨Z1414,Z5599,Z1414,Z1414⟩,⟨(R u49 Z2502 49),(R Z6747 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3462⟩,⟨⟨Z564,Z5095,Z564,Z564⟩,⟨(R u93 Z1594 93),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2731,(R (R Z7688 u92 92) u98 98),Z2731,Z2731⟩,Z3823⟩,⟨⟨Z934,(R Z5291 u103 103),Z934,Z934⟩,⟨Z1987,Z6086,Z1987,Z1987⟩,Z2993,(R Z4261 u20 20)⟩⟩,⟨⟨⟨Z139,Z4706,Z139,Z139⟩,⟨(R u29 Z1261 29),Z5461,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2331 45),(R Z6524 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3263⟩,⟨⟨Z392,(R (R Z4841 u8 8) u103 103),Z392,Z392⟩,⟨(R u93 Z1491 93),Z5658,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2521 113),Z6848,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3521⟩,⟨⟨(R u80 Z712 80),Z5146,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1811,(R (R Z5853 u56 56) u120 120),Z1811,Z1811⟩,⟨(R Z2783 u120 120),(R (R Z7740 u64 64) u98 98),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3879⟩,⟨⟨Z1018,(R Z5322 u20 20),Z1018,Z1018⟩,⟨(R (R Z2082 u100 100) u120 120),Z6148,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3028,(R Z4340 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4423,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,(R Z5362 u20 20),Z1095,Z1095⟩,⟨Z2189,Z6228,Z2189,Z2189⟩,Z3051⟩,⟨⟨Z265,(R Z4772 u8 8),Z265,Z265⟩,⟨Z1341,Z5526,Z1341,Z1341⟩,⟨(R u45 Z2384 45),Z6572,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3321⟩,⟨⟨(R u76 Z496 76),(R (R Z4881 u8 8) u103 103),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1527 93),Z5723,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2590 49),(R Z7248 u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3616⟩,⟨⟨(R u80 Z827 80),(R (R (R Z5204 u20 20) u56 56) u120 120),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5990 u98 98),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,(R u113 Z2939 113),(R (R (R Z4034 u8 8) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4538 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1143 u88 88),(R Z5409 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u44 Z2243 44),(R Z6364 u98 98),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z294,(R (R (R (R Z4795 u8 8) u20 20) u56 56) u120 120),Z294,Z294⟩,⟨Z1381,(R (R Z5568 u56 56) u120 120),Z1381,Z1381⟩,⟨Z2469,(R Z6625 u64 64),Z2469,Z2469⟩,Z3417⟩,⟨⟨(R u76 Z542 76),(R (R Z5069 u56 56) u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1565 29),Z5750,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2676 u120 120),Z7531,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3758⟩,⟨⟨Z920,(R Z5250 u103 103),Z920,Z920⟩,⟨Z1943,Z6034,Z1943,Z1943⟩,Z2979,Z4211⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4676,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1195 u88 88),(R (R Z5439 u56 56) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2317 109),Z6430,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3208⟩,⟨⟨Z347,(R (R Z4818 u8 8) u103 103),Z347,Z347⟩,⟨(R (R Z1437 u12 12) u20 20),Z5606,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u113 Z2508 113),Z6798,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3467⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5100,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u80 Z1642 80),(R Z5831 u103 103),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2754,(R Z7697 u92 92),Z2754,Z2754⟩,Z3843⟩,⟨⟨(R Z960 u20 20),Z5302,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2001,Z6106,Z2001,Z2001⟩,Z2997,(R Z4270 u20 20)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4717 u56 56) u120 120),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u93 Z1287 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2335 45),(R Z6534 u98 98),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3296⟩,⟨⟨Z406,(R Z4847 u8 8),Z406,Z406⟩,⟨(R u93 Z1495 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2529 49),(R Z6855 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3547⟩,⟨⟨(R Z747 u16 16),Z5162,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1815 u100 100),(R (R Z5859 u56 56) u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2807,(R Z7745 u98 98),Z2807,Z2807⟩,Z3883⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z5332 u20 20) u103 103),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 Z2121 109),Z6164,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3032,(R (R Z4356 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4456 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,(R Z5388 u20 20),Z1105,Z1105⟩,⟨Z2204,(R Z6254 u98 98),Z2204,Z2204⟩,Z3061⟩,⟨⟨Z277,(R (R (R Z4780 u8 8) u56 56) u120 120),Z277,Z277⟩,⟨(R Z1355 u92 92),Z5536,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2395 45),Z6586,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3337⟩,⟨⟨(R u76 Z500 76),(R Z4887 u8 8),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1532 93),(R Z5730 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2604 113),(R Z7354 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5213,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u36 Z1837 36),Z5998,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2953,(R Z4042 u8 8)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4608 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1148,(R (R (R Z5413 u20 20) u56 56) u120 120),Z1148,Z1148⟩,⟨(R u44 Z2248 44),Z6380,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z298,(R Z4799 u8 8),Z298,Z298⟩,⟨Z1402,(R (R Z5577 u56 56) u120 120),Z1402,Z1402⟩,⟨(R u80 Z2476 80),Z6660,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3430⟩,⟨⟨(R u76 Z546 76),(R Z5076 u20 20),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1569 29),Z5800,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2680 u100 100) u120 120),(R Z7588 u98 98),(R (R Z2680 u100 100) u120 120),(R (R Z2680 u100 100) u120 120)⟩,Z3764⟩,⟨⟨Z924,(R (R Z5264 u56 56) u120 120),Z924,Z924⟩,⟨(R Z1971 u98 98),(R Z6058 u92 92),(R Z1971 u98 98),(R Z1971 u98 98)⟩,Z2985,(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4691,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1199 u88 88),Z5447,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2321 109),(R Z6448 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z351 u103 103),(R Z4823 u8 8),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1483 29),(R (R Z5634 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2512 113),(R Z6830 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3493⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5126,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5839 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2769,(R Z7708 u92 92),Z2769,Z2769⟩,Z3857⟩,⟨⟨Z970,(R (R Z5308 u56 56) u120 120),Z970,Z970⟩,⟨Z2032,Z6120,Z2032,Z2032⟩,Z3006,(R Z4302 u20 20)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4751 u8 8),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1304,(R (R Z5495 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u45 Z2339 45),(R Z6546 u98 98),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3303⟩,⟨⟨(R u65 Z446 65),(R Z4852 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1499 93),(R (R Z5694 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2549 113),(R Z6882 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3566⟩,⟨⟨(R u80 Z758 80),(R (R Z5174 u56 56) u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u36 Z1821 36),(R (R Z5869 u56 56) u120 120),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7767 u64 64) u98 98),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R (R Z3986 u8 8) u20 20)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z5338 u20 20),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2136,Z6180,Z2136,Z2136⟩,Z3037,Z4388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4405 u56 56) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1051 29),(R Z5349 u20 20),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2156,(R Z6196 u98 98),Z2156,Z2156⟩,Z3044⟩,⟨⟨(R u1 Z207 1),(R Z4759 u8 8),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1321,(R (R Z5505 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u109 Z2362 109),(R Z6558 u98 98),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R Z3314 u120 120)⟩,⟨⟨Z477,(R (R (R Z4872 u8 8) u56 56) u120 120),Z477,Z477⟩,⟨(R u29 Z1504 29),(R (R Z5703 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2557 113),(R Z7106 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3589⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5187 u56 56) u120 120),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5962,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R Z2839 u103 103),(R Z7786 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z3998 u8 8)⟩⟩,⟨⟨⟨Z35,(R (R Z4498 u56 56) u120 120),Z35,Z35⟩,⟨Z1114,(R Z5397 u20 20),Z1114,Z1114⟩,⟨Z2235,Z6280,Z2235,Z2235⟩,Z3079⟩,⟨⟨Z286,(R (R Z4785 u8 8) u20 20),Z286,Z286⟩,⟨Z1360,(R (R Z5555 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u109 Z2411 109),(R Z6600 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3353⟩,⟨⟨Z512,(R Z4895 u8 8),Z512,Z512⟩,⟨Z1552,Z5741,Z1552,Z1552⟩,⟨(R u113 Z2615 113),Z7493,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3684⟩,⟨⟨Z883,Z5220,Z883,Z883⟩,⟨(R u109 Z1905 109),Z6014,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2965,Z4164⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4656,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u24 Z1155 24),Z5418,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z6408 u92 92),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,Z3158⟩,⟨⟨Z320,(R (R (R Z4809 u8 8) u56 56) u120 120),Z320,Z320⟩,⟨(R Z1410 u92 92),Z5584,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2494 49),Z6674,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3456⟩,⟨⟨Z555,(R Z5086 u20 20),Z555,Z555⟩,⟨(R u93 Z1591 93),(R (R Z5813 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2713 113),(R Z7629 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3811⟩,⟨⟨Z931,(R (R (R Z5288 u56 56) u103 103) u120 120),Z931,Z931⟩,⟨(R Z1976 u98 98),Z6080,(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z2990,(R Z4254 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4700,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,Z5457,Z1254,Z1254⟩,⟨(R u109 Z2326 109),(R Z6502 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3259⟩,⟨⟨Z386,(R (R (R Z4834 u8 8) u56 56) u120 120),Z386,Z386⟩,⟨(R u93 Z1488 93),(R (R Z5647 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2517 113),(R Z6842 u98 98),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3503⟩,⟨⟨(R Z694 u16 16),Z5142,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1737,(R (R Z5848 u56 56) u120 120),Z1737,Z1737⟩,⟨Z2780,(R Z7737 u98 98),Z2780,Z2780⟩,Z3874⟩,⟨⟨Z985,(R Z5318 u20 20),Z985,Z985⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6136,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,Z3018,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4410,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),(R Z5358 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2186 u98 98) u108 108),Z6218,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,Z3048⟩,⟨⟨Z244,(R Z4765 u8 8),Z244,Z244⟩,⟨Z1328,(R (R Z5517 u56 56) u120 120),Z1328,Z1328⟩,⟨Z2381,(R (R Z6567 u64 64) u98 98),Z2381,Z2381⟩,Z3318⟩,⟨⟨(R u76 Z488 76),(R (R Z4876 u8 8) u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1508 29),Z5719,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2587 49),(R Z7151 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3613⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z5196 u20 20),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u36 Z1830 36),Z5978,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2928 113),(R Z7811 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4026 u8 8)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4527,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1139,(R Z5406 u20 20),Z1139,Z1139⟩,⟨(R Z2239 u108 108),Z6350,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3099 u108 108)⟩,⟨⟨Z291,(R (R Z4792 u8 8) u20 20),Z291,Z291⟩,⟨Z1370,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1370,Z1370⟩,⟨(R Z2433 u103 103),Z6614,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3375⟩,⟨⟨(R Z536 u12 12),(R Z4903 u8 8),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1556 29),(R (R Z5747 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2663,(R Z7523 u98 98),Z2663,Z2663⟩,Z3739⟩,⟨⟨(R Z906 u20 20),(R Z5239 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1936,(R Z6026 u64 64),Z1936,Z1936⟩,Z2975,Z4194⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4663,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1186,Z5432,Z1186,Z1186⟩,⟨(R u109 Z2314 109),Z6418,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3205⟩,⟨⟨Z334,(R Z4814 u8 8),Z334,Z334⟩,⟨Z1417,Z5603,Z1417,Z1417⟩,⟨(R u49 Z2505 49),(R Z6778 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3463⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5096,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1595 93),(R Z5827 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2734,(R (R Z7689 u92 92) u98 98),Z2734,Z2734⟩,Z3824⟩,⟨⟨Z936,(R (R Z5294 u56 56) u120 120),Z936,Z936⟩,⟨Z1993,Z6090,Z1993,Z1993⟩,Z2994,(R Z4262 u20 20)⟩⟩,⟨⟨⟨Z141,(R (R Z4711 u56 56) u120 120),Z141,Z141⟩,⟨Z1278,Z5463,Z1278,Z1278⟩,⟨(R u45 Z2332 45),(R Z6526 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3291⟩,⟨⟨(R u80 Z394 80),(R Z4842 u8 8),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1492 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2525 49),Z6850,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3525⟩,⟨⟨Z722,Z5147,Z722,Z722⟩,⟨(R (R Z1812 u100 100) u103 103),Z5856,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R Z2784 u120 120),(R Z7742 u98 98),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3880⟩,⟨⟨Z1019,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1019,Z1019⟩,⟨(R u109 Z2110 109),Z6150,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3029,Z4343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4427,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1096 24),(R Z5368 u20 20),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u44 Z2197 44),Z6238,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3052⟩,⟨⟨Z267,(R Z4775 u8 8),Z267,Z267⟩,⟨Z1342,Z5527,Z1342,Z1342⟩,⟨(R u45 Z2385 45),Z6578,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3323⟩,⟨⟨(R u76 Z497 76),(R Z4883 u8 8),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1528 93),Z5724,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2591 49),(R (R Z7256 u64 64) u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5207 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u36 Z1834 36),(R Z5992 u98 98),(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2942,(R (R (R Z4035 u8 8) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4539 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1144 u88 88),(R Z5410 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6366,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨Z295,(R (R Z4796 u8 8) u20 20),Z295,Z295⟩,⟨Z1382,Z5570,Z1382,Z1382⟩,⟨(R u80 Z2470 80),(R Z6627 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3422⟩,⟨⟨(R u76 Z543 76),Z5072,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1566 29),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z7538 u64 64),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,Z3759⟩,⟨⟨Z921,Z5253,Z921,Z921⟩,⟨Z1946,Z6046,Z1946,Z1946⟩,Z2982,Z4232⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4677 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1196 u88 88),Z5440,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2318 109),Z6434,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3209⟩,⟨⟨(R Z348 u103 103),(R Z4819 u8 8),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1468 29),(R (R Z5621 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2509 113),(R Z6805 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3488⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5107 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R (R Z5832 u56 56) u103 103) u120 120),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R Z2756 u56 56),(R Z7702 u92 92),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3847⟩,⟨⟨Z967,(R (R Z5303 u56 56) u120 120),Z967,Z967⟩,⟨Z2003,Z6108,Z2003,Z2003⟩,Z2998,(R Z4278 u20 20)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4719 u56 56) u120 120),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u93 Z1292 93),Z5479,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2336 45),(R Z6536 u98 98),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3297⟩,⟨⟨(R u1 Z408 1),(R Z4848 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1496 93),(R Z5682 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2530 49),Z6857,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3550⟩,⟨⟨(R Z748 u16 16),Z5163,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1817 u103 103),(R (R Z5863 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2810 u56 56),(R Z7746 u98 98),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3884⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z5333 u20 20),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z2122 109),(R Z6168 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3033,Z4357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4461,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1107 24),(R (R Z5392 u20 20) u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2205,Z6258,Z2205,Z2205⟩,(R u44 Z3062 44)⟩,⟨⟨Z281,(R Z4781 u8 8),Z281,Z281⟩,⟨(R Z1356 u92 92),(R (R Z5538 u56 56) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2396 45),Z6588,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3339⟩,⟨⟨(R u76 Z501 76),(R Z4888 u8 8),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1533 93),(R Z5731 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2605 113),(R (R Z7361 u64 64) u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5214 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6006,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,Z2958,(R Z4046 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4624 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1149 24),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6382,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z299,(R Z4800 u8 8),Z299,Z299⟩,⟨Z1406,Z5578,Z1406,Z1406⟩,⟨(R u80 Z2477 80),Z6664,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3451⟩,⟨⟨(R u76 Z547 76),(R Z5082 u20 20),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1580 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2681,(R Z7589 u98 98),Z2681,Z2681⟩,Z3765⟩,⟨⟨Z925,(R (R Z5281 u56 56) u120 120),Z925,Z925⟩,⟨(R Z1972 u98 98),(R Z6062 u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2986,Z4244⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4693 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,(R (R Z5450 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u109 Z2322 109),(R (R Z6494 u92 92) u98 98),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z352 u103 103),(R Z4824 u8 8),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1484 93),Z5638,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2513 113),(R Z6836 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3495⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5134 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5841,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2770,(R Z7709 u92 92),Z2770,Z2770⟩,Z3861⟩,⟨⟨Z971,(R (R Z5309 u56 56) u120 120),Z971,Z971⟩,⟨(R u36 Z2035 36),(R Z6126 u92 92),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3009,(R Z4306 u20 20)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4753 u8 8),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1307,Z5497,Z1307,Z1307⟩,⟨(R u109 Z2356 109),(R Z6548 u98 98),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3309⟩,⟨⟨Z455,(R (R (R Z4855 u8 8) u56 56) u120 120),Z455,Z455⟩,⟨Z1500,(R (R Z5698 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u113 Z2550 113),Z7011,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3575⟩,⟨⟨Z776,Z5176,Z776,Z776⟩,⟨(R u36 Z1822 36),(R (R Z5870 u56 56) u120 120),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2835 u120 120),Z7770,(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R Z3990 u8 8)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z5340 u20 20),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u44 Z2140 44),Z6182,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3038,(R Z4390 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4406 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1065,(R Z5350 u20 20),Z1065,Z1065⟩,⟨(R (R Z2183 u98 98) u108 108),Z6198,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,Z3045⟩,⟨⟨(R u65 Z221 65),(R (R Z4760 u8 8) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1322,Z5506,Z1322,Z1322⟩,⟨(R u109 Z2363 109),(R Z6560 u98 98),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3315 u120 120)⟩,⟨⟨Z478,(R Z4873 u8 8),Z478,Z478⟩,⟨(R u29 Z1505 29),(R (R Z5704 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2576 49),(R Z7128 u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3591⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R (R Z5188 u56 56) u120 120),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5966,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2893,(R Z7795 u64 64),Z2893,Z2893⟩,(R Z4002 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4500 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,(R (R (R Z5399 u20 20) u56 56) u120 120),Z1127,Z1127⟩,⟨(R Z2236 u108 108),Z6286,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3080⟩,⟨⟨Z287,(R (R Z4787 u8 8) u20 20),Z287,Z287⟩,⟨Z1363,(R Z5559 u103 103),Z1363,Z1363⟩,⟨(R u109 Z2420 109),Z6606,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3357⟩,⟨⟨Z524,(R (R (R Z4898 u8 8) u56 56) u120 120),Z524,Z524⟩,⟨Z1553,(R (R Z5743 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u113 Z2616 113),(R Z7500 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3729⟩,⟨⟨Z900,(R Z5227 u103 103),Z900,Z900⟩,⟨(R u109 Z1906 109),Z6018,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2970,Z4172⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4657 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1158 24),Z5422,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z2297 45),(R Z6410 u98 98),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z323 u8 8),(R Z4810 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1411 u92 92),Z5592,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2496 49),Z6696,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3458⟩,⟨⟨Z557,(R Z5087 u20 20),Z557,Z557⟩,⟨(R u93 Z1592 93),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2714 113),(R Z7631 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3813⟩,⟨⟨Z932,(R Z5289 u103 103),Z932,Z932⟩,⟨Z1983,Z6082,Z1983,Z1983⟩,Z2991,(R Z4256 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4702,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),Z5458,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2328 109),(R Z6512 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3260⟩,⟨⟨(R u80 Z388 80),(R Z4836 u8 8),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1489 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2518 113),(R Z6846 u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3505⟩,⟨⟨(R Z695 u16 16),(R (R Z5144 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1765,(R (R Z5849 u56 56) u120 120),Z1765,Z1765⟩,⟨(R Z2781 u120 120),(R Z7738 u98 98),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3875⟩,⟨⟨Z986,(R (R Z5319 u20 20) u103 103),Z986,Z986⟩,⟨(R (R Z2080 u103 103) u120 120),Z6138,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3023,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4413,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2187 u98 98),Z6222,(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3049⟩,⟨⟨Z247,(R Z4767 u8 8),Z247,Z247⟩,⟨Z1330,Z5521,Z1330,Z1330⟩,⟨Z2382,(R (R Z6568 u64 64) u98 98),Z2382,Z2382⟩,Z3319⟩,⟨⟨(R u76 Z489 76),(R (R (R (R Z4879 u8 8) u56 56) u103 103) u120 120),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1509 29),(R (R Z5721 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2588 49),(R Z7169 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3614⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5200 u20 20) u103 103),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u36 Z1831 36),(R Z5986 u92 92),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2933 113),(R Z7814 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4027 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4528,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,(R Z5407 u20 20),Z1140,Z1140⟩,⟨(R Z2240 u108 108),(R Z6360 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3100 u92 92)⟩,⟨⟨Z292,(R (R Z4793 u8 8) u20 20),Z292,Z292⟩,⟨Z1376,Z5566,Z1376,Z1376⟩,⟨Z2435,Z6618,Z2435,Z2435⟩,Z3385⟩,⟨⟨(R u76 Z539 76),(R Z5057 u20 20),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1557 29),(R (R Z5748 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2669,(R Z7525 u98 98),Z2669,Z2669⟩,Z3741⟩,⟨⟨(R Z907 u20 20),Z5242,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1937,(R Z6028 u64 64),Z1937,Z1937⟩,Z2976,Z4196⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4664,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1187,Z5434,Z1187,Z1187⟩,⟨(R u109 Z2315 109),Z6426,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3206⟩,⟨⟨Z340,(R Z4815 u8 8),Z340,Z340⟩,⟨Z1420,(R (R Z5604 u56 56) u120 120),Z1420,Z1420⟩,⟨(R u113 Z2506 113),(R Z6796 u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3464⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5098 u56 56) u120 120),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1606,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1606,Z1606⟩,⟨Z2742,(R (R Z7694 u92 92) u98 98),Z2742,Z2742⟩,Z3825⟩,⟨⟨(R Z957 u20 20),(R (R Z5299 u56 56) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1996,(R Z6098 u64 64),Z1996,Z1996⟩,Z2995,(R Z4263 u20 20)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z4714 u56 56) u120 120),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1281 93),(R Z5473 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2333 45),(R Z6528 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3293⟩,⟨⟨(R u80 Z397 80),(R (R (R Z4845 u8 8) u56 56) u120 120),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1493 93),Z5660,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2526 49),Z6853,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3545⟩,⟨⟨Z724,Z5158,Z724,Z724⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5857 u56 56) u120 120),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2786 u120 120),(R Z7743 u98 98),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3881⟩,⟨⟨Z1025,(R Z5328 u20 20),Z1025,Z1025⟩,⟨(R u109 Z2115 109),Z6154,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3030,(R (R Z4353 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4454 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1098 24),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u44 Z2198 44),Z6244,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u44 Z3055 44)⟩,⟨⟨(R Z270 u8 8),(R (R Z4776 u8 8) u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1343,(R (R Z5528 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u45 Z2386 45),Z6580,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3325⟩,⟨⟨(R u76 Z498 76),(R (R (R Z4885 u8 8) u56 56) u120 120),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1530 93),(R Z5726 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2602 113),(R Z7264 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5208,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5994,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,Z2946,(R Z4038 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4602,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1145 u88 88),(R Z5411 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u44 Z2245 44),Z6368,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨Z296,(R (R Z4797 u8 8) u20 20),Z296,Z296⟩,⟨Z1383,Z5572,Z1383,Z1383⟩,⟨(R u80 Z2471 80),Z6654,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3424⟩,⟨⟨(R u76 Z544 76),(R Z5073 u20 20),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1567 29),(R Z5793 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2678 u100 100),Z7540,(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3762⟩,⟨⟨Z922,(R (R Z5254 u56 56) u120 120),Z922,Z922⟩,⟨Z1960,Z6048,Z1960,Z1960⟩,Z2983,(R (R Z4238 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4680 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1197 u88 88),Z5441,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2319 109),Z6436,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3211⟩,⟨⟨(R Z349 u103 103),(R Z4820 u8 8),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1469 29),(R Z5627 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2510 113),Z6809,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3489⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5111 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2757 u56 56),(R (R Z7704 u64 64) u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3854⟩,⟨⟨Z968,Z5306,Z968,Z968⟩,⟨Z2030,Z6114,Z2030,Z2030⟩,Z2999,(R (R (R Z4298 u20 20) u56 56) u120 120)⟩⟩,⟨⟨⟨Z179,(R (R Z4720 u56 56) u120 120),Z179,Z179⟩,⟨(R u93 Z1293 93),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2337 45),(R Z6538 u98 98),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3300⟩,⟨⟨(R u1 Z420 1),(R Z4850 u8 8),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1497 93),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2531 49),(R Z6862 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3555⟩,⟨⟨Z750,(R (R (R Z5168 u56 56) u103 103) u120 120),Z750,Z750⟩,⟨(R u36 Z1819 36),(R (R Z5864 u56 56) u120 120),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2828,(R (R Z7747 u64 64) u98 98),Z2828,Z2828⟩,Z3885⟩,⟨⟨(R Z1038 u88 88),(R Z5335 u20 20),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z2128 109),Z6172,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3034,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4463,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1108 24),(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2209,Z6260,Z2209,Z2209⟩,(R u44 Z3066 44)⟩,⟨⟨Z282,(R Z4782 u8 8),Z282,Z282⟩,⟨(R Z1357 u92 92),Z5540,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2397 45),Z6594,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3341⟩,⟨⟨Z502,(R (R (R Z4890 u8 8) u56 56) u120 120),Z502,Z502⟩,⟨(R u93 Z1534 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2612 113),(R Z7369 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3668⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5216,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1871,Z6008,Z1871,Z1871⟩,Z2959,(R Z4047 u8 8)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4641 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1151 24),(R Z5415 u20 20),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6384,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z300,(R Z4802 u8 8),Z300,Z300⟩,⟨(R Z1407 u92 92),(R (R Z5581 u56 56) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u80 Z2481 80),Z6666,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3452⟩,⟨⟨(R u76 Z548 76),(R Z5083 u20 20),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1581 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2682 49),(R (R Z7596 u64 64) u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3769⟩,⟨⟨Z926,Z5282,Z926,Z926⟩,⟨(R Z1973 u98 98),Z6066,(R Z1973 u98 98),(R Z1973 u98 98)⟩,Z2987,Z4246⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4694 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1203 24),Z5452,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2323 109),(R (R Z6496 u92 92) u98 98),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3237⟩,⟨⟨(R u80 Z381 80),(R Z4826 u8 8),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1485 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2514 113),(R (R Z6838 u64 64) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3498⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5135,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5843 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2777,(R (R Z7711 u64 64) u92 92),Z2777,Z2777⟩,Z3866⟩,⟨⟨Z972,Z5310,Z972,Z972⟩,⟨(R u36 Z2041 36),(R Z6128 u92 92),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3012,(R Z4310 u20 20)⟩⟩,⟨⟨⟨Z194,(R Z4754 u8 8),Z194,Z194⟩,⟨Z1310,(R (R Z5499 u56 56) u120 120),Z1310,Z1310⟩,⟨(R u109 Z2358 109),(R Z6550 u98 98),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3311 u120 120)⟩,⟨⟨Z459,(R Z4857 u8 8),Z459,Z459⟩,⟨(R u29 Z1501 29),Z5699,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2552 113),(R Z7015 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3581⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z5179 u56 56) u120 120),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z5871 u56 56) u120 120),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7773,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z3992 u8 8)⟩,⟨⟨Z1042,(R Z5345 u20 20),Z1042,Z1042⟩,⟨(R u44 Z2150 44),Z6184,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3041,(R Z4392 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4407 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),(R Z5351 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2184 u98 98) u108 108),Z6210,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,Z3046⟩,⟨⟨(R u65 Z227 65),(R Z4761 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1323,Z5514,Z1323,Z1323⟩,⟨(R u109 Z2364 109),(R Z6562 u98 98),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z483 u12 12),(R Z4874 u8 8),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1506 29),(R Z5717 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2579 49),(R (R Z7136 u64 64) u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3595⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z5189 u56 56) u120 120),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u36 Z1828 36),Z5974,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2895 49),Z7805,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4505,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1128,(R Z5402 u20 20),Z1128,Z1128⟩,⟨(R Z2237 u108 108),Z6288,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3083⟩,⟨⟨Z289,(R (R Z4788 u8 8) u20 20),Z289,Z289⟩,⟨Z1368,(R Z5560 u103 103),Z1368,Z1368⟩,⟨(R u109 Z2421 109),Z6608,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3372⟩,⟨⟨Z529,(R (R (R Z4899 u8 8) u56 56) u120 120),Z529,Z529⟩,⟨(R u29 Z1554 29),Z5744,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2617 113),(R Z7514 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3733⟩,⟨⟨Z901,Z5230,Z901,Z901⟩,⟨(R Z1920 u103 103),Z6020,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2971,(R (R Z4174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4659 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1161,(R Z5423 u103 103),Z1161,Z1161⟩,⟨(R u45 Z2312 45),Z6414,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z329,(R Z4811 u8 8),Z329,Z329⟩,⟨Z1412,Z5593,Z1412,Z1412⟩,⟨(R u49 Z2497 49),(R Z6712 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3460⟩,⟨⟨Z558,Z5093,Z558,Z558⟩,⟨(R u93 Z1593 93),(R Z5823 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2719 113),(R Z7632 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3816⟩,⟨⟨Z933,(R Z5290 u103 103),Z933,Z933⟩,⟨Z1984,Z6084,Z1984,Z1984⟩,Z2992,(R Z4258 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4704,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1260 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2330 45),(R Z6520 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3261⟩,⟨⟨(R u80 Z390 80),(R Z4840 u8 8),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1490 93),Z5657,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2519 113),(R (R Z6847 u64 64) u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3506⟩,⟨⟨(R u80 Z708 80),Z5145,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u36 Z1770 36),Z5852,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2782 u120 120),(R Z7739 u98 98),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3878⟩,⟨⟨Z988,(R Z5320 u20 20),Z988,Z988⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6146,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,Z3026,(R Z4338 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4414,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),(R Z5361 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2188 u98 98) u108 108),Z6224,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,Z3050⟩,⟨⟨Z256,(R Z4771 u8 8),Z256,Z256⟩,⟨Z1332,(R Z5524 u103 103),Z1332,Z1332⟩,⟨(R u45 Z2383 45),Z6570,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3320⟩,⟨⟨Z495,(R (R Z4880 u8 8) u103 103),Z495,Z495⟩,⟨(R u29 Z1510 29),Z5722,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2589 49),Z7207,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3615⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z5202 u20 20),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5988 u92 92),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2934 113),(R Z7817 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4030 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4531,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1142 u88 88),(R (R (R Z5408 u20 20) u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2241,(R Z6362 u98 98),Z2241,Z2241⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨Z293,(R (R Z4794 u8 8) u20 20),Z293,Z293⟩,⟨Z1380,Z5567,Z1380,Z1380⟩,⟨(R (R Z2459 u16 16) u64 64),Z6622,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3390⟩,⟨⟨(R u76 Z541 76),Z5058,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1564 29),(R (R Z5749 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2675 u100 100) u120 120),(R (R Z7530 u64 64) u98 98),(R (R Z2675 u100 100) u120 120),(R (R Z2675 u100 100) u120 120)⟩,Z3756⟩,⟨⟨Z908,(R (R Z5243 u56 56) u120 120),Z908,Z908⟩,⟨Z1940,Z6030,Z1940,Z1940⟩,Z2978,Z4206⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4671,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1193,Z5436,Z1193,Z1193⟩,⟨(R u109 Z2316 109),Z6428,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3207⟩,⟨⟨Z343,(R Z4817 u8 8),Z343,Z343⟩,⟨Z1426,Z5605,Z1426,Z1426⟩,⟨(R u113 Z2507 113),Z6797,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3465⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5099,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5829 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2751,(R (R (R Z7696 u64 64) u92 92) u98 98),Z2751,Z2751⟩,Z3830⟩,⟨⟨(R Z959 u20 20),Z5300,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1999,Z6102,Z1999,Z1999⟩,Z2996,(R Z4266 u20 20)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4715 u56 56) u120 120),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1286 93),Z5474,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2334 45),(R (R Z6532 u64 64) u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3294⟩,⟨⟨(R Z402 u88 88),(R Z4846 u8 8),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1494 93),Z5662,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2528 49),Z6854,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3546⟩,⟨⟨(R Z746 u16 16),(R (R Z5161 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5858 u56 56) u120 120),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2787,(R Z7744 u98 98),Z2787,Z2787⟩,Z3882⟩,⟨⟨Z1031,(R Z5331 u20 20),Z1031,Z1031⟩,⟨(R u109 Z2116 109),Z6156,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3031,(R (R Z4354 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4455 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1099 24),(R (R (R Z5386 u20 20) u56 56) u120 120),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u44 Z2199 44),(R Z6252 u92 92),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3056⟩,⟨⟨Z276,(R Z4777 u8 8),Z276,Z276⟩,⟨(R Z1354 u92 92),Z5535,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2394 45),Z6582,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3335⟩,⟨⟨(R u76 Z499 76),(R Z4886 u8 8),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1531 93),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2603 113),Z7312,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5210,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5996,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,Z2952,(R Z4039 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4604,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z5412 u20 20) u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6378,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z297,(R (R Z4798 u8 8) u20 20),Z297,Z297⟩,⟨Z1400,(R (R Z5573 u56 56) u120 120),Z1400,Z1400⟩,⟨Z2475,Z6658,Z2475,Z2475⟩,Z3427⟩,⟨⟨(R u76 Z545 76),(R Z5075 u20 20),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1568 29),(R (R Z5798 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2679 u100 100) u120 120),Z7544,(R (R Z2679 u100 100) u120 120),(R (R Z2679 u100 100) u120 120)⟩,Z3763⟩,⟨⟨Z923,(R Z5260 u103 103),Z923,Z923⟩,⟨Z1966,Z6050,Z1966,Z1966⟩,Z2984,(R (R Z4239 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4683,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1198 u88 88),Z5443,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2320 109),Z6444,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z350 u103 103),(R (R (R Z4822 u8 8) u56 56) u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1476 29),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2511 113),(R Z6817 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3491⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5123 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2768,(R Z7706 u92 92),Z2768,Z2768⟩,Z3855⟩,⟨⟨Z969,(R (R Z5307 u56 56) u120 120),Z969,Z969⟩,⟨(R u36 Z2031 36),Z6118,(R u36 Z2031 36),(R u36 Z2031 36)⟩,Z3005,(R (R (R Z4300 u20 20) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4729,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1299 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2338 45),(R Z6540 u98 98),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3302⟩,⟨⟨(R u65 Z440 65),(R (R Z4851 u8 8) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1498 93),(R (R Z5689 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2532 49),(R Z6873 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3564⟩,⟨⟨(R u80 Z755 80),(R Z5171 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R (R Z5865 u56 56) u120 120),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2831,(R (R Z7758 u64 64) u98 98),Z2831,Z2831⟩,Z3886⟩,⟨⟨(R Z1039 u92 92),(R (R (R Z5336 u20 20) u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2133,Z6178,Z2133,Z2133⟩,Z3035,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4467,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1109 24),(R (R Z5394 u20 20) u103 103),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2229,Z6262,Z2229,Z2229⟩,(R u44 Z3068 44)⟩,⟨⟨Z283,(R Z4783 u8 8),Z283,Z283⟩,⟨Z1358,Z5541,Z1358,Z1358⟩,⟨(R u45 Z2398 45),Z6596,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3351⟩,⟨⟨Z504,(R Z4891 u8 8),Z504,Z504⟩,⟨(R u93 Z1535 93),Z5735,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2613 113),(R Z7376 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3675⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5218 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1873 45),Z6010,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2962,Z4134⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4651,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1152 24),(R Z5416 u20 20),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u44 Z2254 44),Z6386,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z314,(R Z4804 u8 8),Z314,Z314⟩,⟨(R Z1408 u92 92),(R (R Z5582 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2482 u108 108),Z6668,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3454⟩,⟨⟨Z550,(R (R (R Z5084 u20 20) u56 56) u120 120),Z550,Z550⟩,⟨(R u93 Z1583 93),(R (R Z5811 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2693 49),(R Z7604 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3773⟩,⟨⟨Z927,(R Z5285 u103 103),Z927,Z927⟩,⟨Z1974,Z6070,Z1974,Z1974⟩,Z2988,Z4250⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4695 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),Z5455,(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 Z2324 109),(R Z6498 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3242⟩,⟨⟨Z383,(R Z4827 u8 8),Z383,Z383⟩,⟨(R u93 Z1486 93),Z5644,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2515 113),(R Z6839 u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3500⟩,⟨⟨Z671,(R Z5140 u103 103),Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5846,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2778,(R Z7733 u98 98),Z2778,Z2778⟩,Z3868⟩,⟨⟨Z979,(R Z5313 u20 20),Z979,Z979⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z6130 u98 98),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,Z3016,Z4314⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4756 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1311,(R (R Z5503 u56 56) u120 120),Z1311,Z1311⟩,⟨(R u109 Z2360 109),(R Z6552 u98 98),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3312 u120 120)⟩,⟨⟨Z465,(R (R Z4868 u8 8) u103 103),Z465,Z465⟩,⟨(R u29 Z1502 29),Z5701,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2553 113),(R Z7067 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3582⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z5183 u56 56) u120 120),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u36 Z1824 36),Z5954,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7774,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R Z3994 u8 8)⟩,⟨⟨(R u29 Z1044 29),(R Z5347 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z2151 44),(R Z6192 u92 92),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3042,Z4401⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25259 ok25259)
