import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s36660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 8781289767206029213708) (lf 57349)) (node (lf 1044936280432214152) (lf 918833290969448500) (lf 7674737355146901635140) (lf 1044936280432214152)) (node (lf 44535120453701) (lf 9298122870339612098590) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 137998104748044) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490004101) (lf 3440955) (lf 6493920524759159963662) (lf 13490004101)) (node (lf 7583703085) (lf 136347495546947) (lf 7583703085) (lf 7583703085)) (node (lf 8117504253868195217548) (lf 9298239971626505338924) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930605) (lf 698140415546802196) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161191059) (lf 3375473) (lf 8707691946493453205524) (lf 14161191059)) (node (lf 101717107957927) (lf 810743593928343580) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308434414017740820) (lf 7822338320538517733428) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7584161841) (lf 11812429872) (lf 7584161841) (lf 7584161841))) (node (node (lf 86441664369572064459407374) (lf 819741998096760862) (lf 101166076067876) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 6715389548831227346974) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1117002666804363336) (lf 8389369941) (lf 8389369941)) (node (lf 136905775538359) (lf 6493884492663606050824) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 7158066364012550996100) (lf 3408153) (lf 6493992581253686394892) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 1135006070465912884) (lf 8560226107782356140102) (lf 59926403915789)) (node (lf 128106595147913) (lf 810742496161595436) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798631) (lf 1130534357481406472) (lf 7986798631) (lf 7986798631))) (node (node (lf 5167620109) (lf 3457353) (lf 6789194530728616263694) (lf 5167620109)) (node (lf 7717969971) (lf 1135023667417153620) (lf 7717969971) (lf 7717969971)) (node (lf 100948774286038799349235726) (lf 9297978763947629002798) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823949) (lf 1130494776001740822) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 954862087049461892) (lf 3359103) (lf 130851816718356) (lf 954862087049461892)) (node (lf 3825655861) (lf 1008905279020367900) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 9298113875234985246772) (lf 1761367) (lf 1761367)) (node (lf 1085498367919390896) (lf 1071957873766367259) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10773348927599370608674) (lf 1116982328389730334) (lf 101166210285606) (lf 10773348927599370608674)) (node (lf 1564857) (lf 8264925058224903012382) (lf 1564857) (lf 1564857)) (node (lf 6376054863) (lf 1117004865827618892) (lf 6376054863) (lf 6376054863)) (node (lf 8121147497) (lf 7674521149379438624776) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 96766418878476) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 918844280247222339) (lf 8707908152260916215888) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 7822320301741961707564) (lf 13758980235) (lf 13758980235)) (node (lf 13282160193960349040712) (lf 9395462156) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3154370575) (lf 3408215) (lf 8707800029585975410702) (lf 3154370575)) (node (lf 64325255864357) (lf 1117024662070427760) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965261) (lf 1008901980485697582) (lf 7583965261) (lf 7583965261)) (node (lf 7584211023) (lf 792723704772952100) (lf 7584211023) (lf 7584211023))) (node (node (lf 963857191810515078) (lf 98966985670684) (lf 9076545764274534137878) (lf 963857191810515078)) (node (lf 499755) (lf 1008916274136809500) (lf 499755) (lf 499755)) (node (lf 1108003719927611542) (lf 9298059833138968330294) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727597867061) (lf 1130517868967493702) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10847144907794593103878) (lf 963864884029186092) (lf 7674728336952530599984) (lf 10847144907794593103878)) (node (lf 46734412161093) (lf 7822239229252087496734) (lf 46734412161093) (lf 46734412161093)) (node (lf 827459) (lf 1008922871206674510) (lf 827459) (lf 827459)) (node (lf 136905574121656) (lf 101164197019656) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 4765048839) (lf 3506479) (lf 108861046964236) (lf 4765048839)) (node (lf 91277957943850287122169894) (lf 954875276826345539) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114897932) (lf 1080958476085739564) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712081641) (lf 1130494775464869902) (lf 16712081641) (lf 16712081641))) (node (node (lf 3288457225) (lf 3514795) (lf 8707538824106122330132) (lf 3288457225)) (node (lf 9002857885867424759972) (lf 1008893184392282140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704933395) (lf 9298239972726016966702) (lf 5704933395) (lf 5704933395)) (node (lf 131407344877742) (lf 11141341222) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 253979) (lf 123158389325852) (lf 8560226081394077073430) (lf 253979)) (node (lf 2056371) (lf 138546787237916) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 8855401025763917086774) (lf 1827027) (lf 1827027)) (node (lf 139104664461525) (lf 15570526312) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15637733513) (lf 918829992434565166) (lf 8781695110963702595632) (lf 15637733513)) (node (lf 1630279) (lf 8855355976573503766558) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 8855446078252865290324) (lf 1925283) (lf 1925283)) (node (lf 1024121) (lf 129751499767816) (lf 1024121) (lf 1024121))))) (node (node (node (node (lf 1204357) (lf 3391755) (lf 6493920523659648335884) (lf 1204357)) (node (lf 11611234443) (lf 954862087988478004) (lf 114362363281476) (lf 11611234443)) (node (lf 44535120453641) (lf 9298239963929923944478) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 138001057775643) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 3277117) (lf 8781316789903305113614) (lf 9597722763)) (node (lf 132503030849709) (lf 138551552344142) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898083468) (lf 810743595673223214) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016824881924623630630988) (lf 1130494775867523092) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1220629) (lf 3309941) (lf 107762072190996) (lf 1220629)) (node (lf 135802102669463) (lf 95662746484764) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112149942421) (lf 9150503893848021368884) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107241) (lf 1071953478740197424) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8191210140077751713934) (lf 918823944785068062) (lf 108862657576996) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 7822194193255813709854) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 8855401035659521736776) (lf 8389369885) (lf 8389369885)) (node (lf 135805995245751) (lf 6493893499862860808200) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2483101701) (lf 3375389) (lf 8707601870102859120652) (lf 2483101701)) (node (lf 90673421238059478307651596) (lf 918834384642531382) (lf 127556637229126) (lf 90673421238059478307651596)) (node (lf 128107132035209) (lf 8855247897879028072492) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 1130484879725854732) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835717) (lf 3490125) (lf 8707655914397899292686) (lf 112711552835717)) (node (lf 12282388627) (lf 1135024764781297750) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644899552838074382) (lf 8265042160611307880494) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057627309) (lf 1130511268676403222) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3691241495) (lf 3473791) (lf 9076843000750429503508) (lf 3691241495)) (node (lf 12416639157) (lf 900819985864507420) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856248672278) (lf 8855446060660679245876) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577896691) (lf 891820488761327684) (lf 16577896691) (lf 16577896691))) (node (node (lf 12148121765) (lf 1135014319085289502) (lf 114360350015526) (lf 12148121765)) (node (lf 1515697) (lf 6715425577628246376478) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 8855392030659290234956) (lf 6375989279) (lf 6375989279)) (node (lf 8121131065) (lf 90169080578056) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 13221798021) (lf 3326245) (lf 9076590794773249785868) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 954873085252239432) (lf 130857453863016) (lf 8707709976289488437388)) (node (lf 44535388921925) (lf 9150485875051465343020) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803303) (lf 1130531059214909452) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81605370723245044522893318) (lf 3359067) (lf 129751902421006) (lf 81605370723245044522893318)) (node (lf 93089501971846011145191444) (lf 1135043456478969976) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709085556937) (lf 8265096203806836424750) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449960495) (lf 891802896575283236) (lf 7449960495) (lf 7449960495))) (node (node (lf 7896026205551422750854) (lf 109955995164700) (lf 9076590800270807924758) (lf 7896026205551422750854)) (node (lf 11584834534455200006170) (lf 112155421147164) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761939) (lf 8265060179407863906358) (lf 761939) (lf 761939)) (node (lf 139104933028083) (lf 1130533262130511942) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15503581351) (lf 1008913530458210348) (lf 108863462883376) (lf 15503581351)) (node (lf 97926681115943859833552900) (lf 9150404802561591132190) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 1080981565829988430) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2072701) (lf 107761266884616) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355786375) (lf 3375413) (lf 8560226075896518934540) (lf 13355786375)) (node (lf 96218744414351) (lf 1080976068271767619) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 8265096202707324796972) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 882790748645785614) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435924489) (lf 3309923) (lf 91269397528596) (lf 5435924489)) (node (lf 9002857885867424645268) (lf 783720896249823260) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 7822239241346715402292) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946225) (lf 1071947981182058534) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269907) (lf 136350381572124) (lf 135249997512726) (lf 1269907)) (node (lf 9224227824150015983770) (lf 1117009263874179100) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 9150593966940080570422) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513076) (lf 16846274670) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12416491657) (lf 963865983540813870) (lf 107764488110136) (lf 12416491657)) (node (lf 47833655336967) (lf 963857187447881758) (lf 47833655336967) (lf 47833655336967)) (node (lf 1876069) (lf 9298239993616737894484) (lf 1876069) (lf 1876069)) (node (lf 991329) (lf 8781713103371979554824) (lf 991329) (lf 991329))))) (node (node (node (node (lf 1204359) (lf 3408145) (lf 81373255860236) (lf 1204359)) (node (lf 8633859947400709554314) (lf 1008905279020367907) (lf 127556503011396) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 783720898397323308) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 792708304429342728) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3195205) (lf 6125057700878335901710) (lf 13624270987)) (node (lf 1450157) (lf 1008922877850550356) (lf 1450157) (lf 1450157)) (node (lf 44535523106831) (lf 9297969756748374245422) (lf 44535523106831) (lf 44535523106831)) (node (lf 110016824881924623227781164) (lf 1130504671472320532) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5704687637) (lf 3187075) (lf 108861583835156) (lf 5704687637)) (node (lf 135801968320663) (lf 1116988373152940060) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206549) (lf 1008905279020580916) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507191877809) (lf 1107982275759226928) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 319523) (lf 954852741804097566) (lf 114360215797796) (lf 319523)) (node (lf 516143) (lf 9150359766565317345310) (lf 516143) (lf 516143)) (node (lf 14832804045) (lf 9298167929425630068808) (lf 14832804045) (lf 14832804045)) (node (lf 1117028513516011702) (lf 8781289765007005958152) (lf 1117028513516011702) (lf 1117028513516011702)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 7305658327697637818380) (lf 2483200005)) (node (lf 130303739125925) (lf 963870386754863158) (lf 135253218738246) (lf 130303739125925)) (node (lf 1044945627757707400) (lf 7527091331768779194412) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911015) (lf 1130494775330652172) (lf 16040911015) (lf 16040911015))) (node (node (lf 112161729912970) (lf 3457359) (lf 101164599672846) (lf 112161729912970)) (node (lf 1482805) (lf 1117015860944044067) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 918829986730311726) (lf 5436465229) (lf 5436465229)) (node (lf 139104127393965) (lf 16845553686) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447049751) (lf 89620801110044) (lf 6789140491931134230550) (lf 47832447049751)) (node (lf 16711622839) (lf 1008906378532012060) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 9298239976024551850036) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880243) (lf 16845930564) (lf 16577880243) (lf 16577880243))) (node (node (lf 15369412773) (lf 819749701120606252) (lf 7231952435987167510576) (lf 15369412773)) (node (lf 581699) (lf 7822230222052832739358) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 9150548943038434689100) (lf 14967038111) (lf 14967038111)) (node (lf 136905775554793) (lf 7674593206973476683784) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1543577607) (lf 3326247) (lf 8781478918390379118604) (lf 1543577607)) (node (lf 26941189316623) (lf 1117002666804314147) (lf 134156257230956) (lf 26941189316623)) (node (lf 44535388872717) (lf 7896125292435443646508) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016103) (lf 1130534357749841932) (lf 16712016103) (lf 16712016103))) (node (node (lf 86871016292486) (lf 3490139) (lf 8781695092272004923406) (lf 86871016292486)) (node (lf 93091568025198314593222676) (lf 783713199668314140) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159329734856) (lf 8265105211006091182126) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449731119) (lf 792724804284579878) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825377289) (lf 5235040284) (lf 9076626829067826954262) (lf 3825377289)) (node (lf 1548443) (lf 1080976068271767580) (lf 1548443) (lf 1548443)) (node (lf 778315) (lf 963870381587415094) (lf 778315) (lf 778315)) (node (lf 139104664576181) (lf 1130538759688732742) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11879637157) (lf 1116987273641484332) (lf 8707800048277673082928) (lf 11879637157)) (node (lf 117111478853765) (lf 7822320294045380313118) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 1117015860944044110) (lf 1876163) (lf 1876163)) (node (lf 139104664527037) (lf 9002902895471056437256) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11208417415) (lf 3506485) (lf 9076734909961325903884) (lf 11208417415)) (node (lf 8781442908838841073806) (lf 1117004870861127756) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724033677) (lf 8265105209906579554348) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 936833944174329870) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023080049508360) (lf 3309929) (lf 7674638249566820237332) (lf 1225023080049508360)) (node (lf 31339772698647) (lf 918828887084204060) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 9297978767246163886132) (lf 1744981) (lf 1744981)) (node (lf 7584211025) (lf 828759092217905179) (lf 7584211025) (lf 7584211025))) (node (node (lf 10478164998020038606868) (lf 138546787147804) (lf 6789194542823244169252) (lf 10478164998020038606868)) (node (lf 8389107765) (lf 1135024762163740700) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 9298276005921082507318) (lf 1663131) (lf 1663131)) (node (lf 9298276040562678857908) (lf 1130534363923857512) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15637881009) (lf 1008913530592428078) (lf 114361557975096) (lf 15637881009)) (node (lf 127008023060679) (lf 1134993975838097438) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 9298167937122211463254) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 6051171644292049518604) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335435) (lf 3358995) (lf 6493929530858903093260) (lf 1335435)) (node (lf 59926403964965) (lf 1080962874132160564) (lf 135253084520516) (lf 59926403964965)) (node (lf 114912455614661) (lf 9150368781461153497132) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 10402988040) (lf 7047274535) (lf 7047274535))) (node (node (lf 3020005387) (lf 3211591) (lf 90169483231246) (lf 3020005387)) (node (lf 1466419) (lf 1117009263874179139) (lf 1466419) (lf 1466419)) (node (lf 61029271330887) (lf 7896026214343152943150) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104127639757) (lf 10403086356) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 98966046916740) (lf 3441021) (lf 8781587009179482718228) (lf 98966046916740)) (node (lf 9076626847213796245654) (lf 918833285130780700) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364884) (lf 7896161325630509187124) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132506789224625) (lf 1130512370469748792) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1368227) (lf 1008895937332641822) (lf 6789194543922755797030) (lf 1368227)) (node (lf 1564831) (lf 7527055295275178770462) (lf 1564831) (lf 1564831)) (node (lf 1826911) (lf 954875276826361932) (lf 1826911) (lf 1826911)) (node (lf 2039929) (lf 8707529810309797806088) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 6789194529629104635916) (lf 10000343173)) (node (lf 130304007577741) (lf 1080963977066709046) (lf 129756331606096) (lf 130304007577741)) (node (lf 5302231115) (lf 9150404810258172526636) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 1130504670935449612) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080497675) (lf 3391829) (lf 7674737325460087685134) (lf 2080497675)) (node (lf 29140480991253) (lf 1135030259721961539) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965263) (lf 9150503890549486485550) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368015970476) (lf 1130537656955863062) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 100615985488007) (lf 94568939094044) (lf 6494001593950499291158) (lf 100615985488007)) (node (lf 16711622837) (lf 918844280247222300) (lf 16711622837) (lf 16711622837)) (node (lf 135804116066455) (lf 7896107283534492270646) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306159701) (lf 1130534361507938372) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1368103) (lf 918841537910636588) (lf 8707691961886615994416) (lf 1368103)) (node (lf 1630403) (lf 9297969747952281223198) (lf 1630403) (lf 1630403)) (node (lf 15101305041) (lf 9298167931624653324364) (lf 15101305041) (lf 15101305041)) (node (lf 136905708437736) (lf 7674638242969750470664) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 2617368583) (lf 3506477) (lf 7674728317161321299980) (lf 2617368583)) (node (lf 61026049810471) (lf 1135017070347386952) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344237589254090412032012) (lf 9298077842039919706156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899593) (lf 698140415144149006) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 783713206178758790) (lf 3408225) (lf 6493929535256949604372) (lf 783713206178758790)) (node (lf 134702591025317) (lf 918821190502694940) (lf 134702591025317) (lf 134702591025317)) (node (lf 1080987069898653896) (lf 8855446057362144362542) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1080995317913796782) (lf 891803996086911014) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 153935386165256) (lf 117653516083228) (lf 8560172038198548529174) (lf 153935386165256)) (node (lf 1564827) (lf 117653516173340) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 1135007169977630774) (lf 1810643) (lf 1810643)) (node (lf 139104933028021) (lf 1071971070926241872) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11879637129) (lf 1135014320024813612) (lf 129754184122416) (lf 11879637129)) (node (lf 7822338331541218279556) (lf 9298059819944828796958) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 1135043453861691470) (lf 1892547) (lf 1892547)) (node (lf 1139548160517701820) (lf 8781587002582412951560) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 73735) (lf 3424567) (lf 134149814779916) (lf 73735)) (node (lf 1450033) (lf 117653516173379) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 8855446056262632734764) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 1071941932995690510) (lf 1941613) (lf 1941613))) (node (node (lf 5570224147) (lf 3195245) (lf 7305739396888977145876) (lf 5570224147)) (node (lf 65424633159703) (lf 1008900880973791260) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 8265042163909842763828) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 891809493645049904) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551816850382935736334) (lf 783715955963707422) (lf 8781442902787499622436) (lf 10551816850382935736334)) (node (lf 11658900734476825231388) (lf 1117024657037197340) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 6510321741) (lf 8855355999663247949896) (lf 6510321741) (lf 6510321741)) (node (lf 66528440148023) (lf 1130537662861443182) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1044936280432230564) (lf 1135002771931029550) (lf 127555697705016) (lf 1044936280432230564)) (node (lf 1035937878814244998) (lf 9150539910550412492830) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564517) (lf 9150666047623862812768) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 7305550241306580729868) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 9002650696090946486284) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 918841538447507508) (lf 108864805060676) (lf 1400875)) (node (lf 57729259987013) (lf 8855446048566051340318) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 137998641618964) (lf 15638241445) (lf 15638241445))) (node (node (lf 109960357789828) (lf 3473723) (lf 7674512145478718750734) (lf 109960357789828)) (node (lf 1369155862660497452) (lf 136352529055822) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 8707800064226900869260) (lf 9298276000423524368428) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722466349) (lf 1130485979774369812) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013723795) (lf 3457393) (lf 9002839851673342902292) (lf 12013723795)) (node (lf 105015777091751) (lf 819750793317302300) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726246480931749908) (lf 7896125296833490157620) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129454063665) (lf 16845766704) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671546511) (lf 900806791724818462) (lf 7305793448880598712356) (lf 10671546511)) (node (lf 16980091061) (lf 7379472335485979164702) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 1135017065582280776) (lf 6241820701) (lf 6241820701)) (node (lf 136905775440087) (lf 7674476113383164837896) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 1089541) (lf 3424537) (lf 6789140486433576091660) (lf 1089541)) (node (lf 90671650296583557193433100) (lf 1135014320561684532) (lf 8707800060372300988486) (lf 90671650296583557193433100)) (node (lf 128107132035269) (lf 7822230229749414133804) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 1130538755527983112) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167751181) (lf 3375437) (lf 7231916388498450808846) (lf 5167751181)) (node (lf 12282405043) (lf 1080981565829988419) (lf 12282405043) (lf 12282405043)) (node (lf 100949364581849158054887438) (lf 7527172397661583638574) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507057823917) (lf 1130500273559961622) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 116560313360516) (lf 3383707) (lf 134150351650836) (lf 116560313360516)) (node (lf 66524279136309) (lf 1080962874132037660) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426780905495) (lf 8855401024664405458996) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367650955440) (lf 1130534360702631992) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10773348923200854310916) (lf 1116979577060089886) (lf 107763280150566) (lf 10773348923200854310916)) (node (lf 1564849) (lf 8855220868584682405918) (lf 1564849) (lf 1564849)) (node (lf 778327) (lf 1135019264605536332) (lf 778327) (lf 778327)) (node (lf 8121147449) (lf 82472499068936) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 8707655913298387664908) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 918844288233209928) (lf 9003056057440805912656) (lf 8707655931444491223180)) (node (lf 15772246155) (lf 7896107278036934131756) (lf 15772246155) (lf 15772246155)) (node (lf 13282196222757368004680) (lf 10403020812) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5301854223) (lf 3424599) (lf 8781587005880947834894) (lf 5301854223)) (node (lf 64325255864341) (lf 1135039058432458864) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223433) (lf 1080959575597367342) (lf 6510223433) (lf 6510223433)) (node (lf 7584210991) (lf 1130500274499485732) (lf 7584210991) (lf 7584210991))) (node (node (lf 963870386419851410) (lf 107214463729692) (lf 6789194535126662774806) (lf 963870386419851410)) (node (lf 516147) (lf 1080973869248479260) (lf 516147) (lf 516147)) (node (lf 1108007568553853078) (lf 918834384776822838) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528305913909) (lf 13288824902) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10847144912192639614982) (lf 1008900880973791267) (lf 107763951239216) (lf 10847144912192639614982)) (node (lf 55531042086981) (lf 7896026205547059920926) (lf 55531042086981) (lf 55531042086981)) (node (lf 876647) (lf 1080980466318344270) (lf 876647) (lf 876647)) (node (lf 2072827) (lf 8707691939896383438856) (lf 2072827) (lf 2072827)))) (node (node (node (lf 9597689991) (lf 3522863) (lf 8560181039900245147660) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 963882476215304259) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082885) (lf 1116987273641574444) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145161) (lf 792718756098211854) (lf 16175145161) (lf 16175145161))) (node (node (lf 5435940873) (lf 3539297) (lf 90169885884436) (lf 5435940873)) (node (lf 9002857885867424759956) (lf 1080950779503951900) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 9298276001523035996206) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 16845684774) (lf 1974385) (lf 1974385))) (node (node (lf 221203) (lf 131952334995484) (lf 8781587010278994346006) (lf 221203)) (node (lf 1400987) (lf 963886874261880860) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 9150548930943806783542) (lf 1827019) (lf 1827019)) (node (lf 139104664330421) (lf 16846225512) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12416589989) (lf 95668451000366) (lf 9003056039848619868208) (lf 12416589989)) (node (lf 47834058006599) (lf 9150503881753393463326) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 9150593983432754987092) (lf 1990851) (lf 1990851)) (node (lf 1024113) (lf 130851011411976) (lf 1024113) (lf 1024113))))) (node (node (node (node (lf 1335429) (lf 3490059) (lf 6789068428839538032652) (lf 1335429)) (node (lf 15772000427) (lf 954862082686738484) (lf 8560226106682844512324) (lf 15772000427)) (node (lf 57729259986953) (lf 9298275992726942973982) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 2056219) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3350935) (lf 6493929531958414721038) (lf 11476770955)) (node (lf 1450159) (lf 963886874261880899) (lf 1450159) (lf 1450159)) (node (lf 44535523139655) (lf 8264952088618760306734) (lf 44535523139655) (lf 44535523139655)) (node (lf 110016824881924623630630956) (lf 792718756500865044) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3557007381) (lf 3252619) (lf 8560172037099036901396) (lf 3557007381)) (node (lf 135801968418983) (lf 963865983540641820) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470319253) (lf 9298077846437966217268) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507192107217) (lf 1130534360165761072) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1843359) (lf 918821190502998046) (lf 8560181053094384680996) (lf 1843359)) (node (lf 4228309023) (lf 7895981169550786134046) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 9298122893429356281928) (lf 15101305045) (lf 15101305045)) (node (lf 135805189939383) (lf 6789041405042750504968) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630585349) (lf 3391773) (lf 9002749775282748817420) (lf 4630585349)) (node (lf 90673421238057828838834188) (lf 100060793167926) (lf 129755660517446) (lf 90673421238057828838834188)) (node (lf 1044949476249747652) (lf 9150395803058917769260) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257831) (lf 698140415009931276) (lf 15638257831) (lf 15638257831))) (node (node (lf 94567463469188) (lf 3539277) (lf 8781442890692871716878) (lf 94567463469188)) (node (lf 16308953267) (lf 1135024762163740739) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 8855337970971087274030) (lf 1712209) (lf 1712209)) (node (lf 139104127590605) (lf 1130512368188047382) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5838725143) (lf 3506559) (lf 9076897043945958047764) (lf 5838725143)) (node (lf 12416639157) (lf 918834384642424860) (lf 12416639157) (lf 12416639157)) (node (lf 12618104419007622332438) (lf 9150593965840568942644) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443662547) (lf 1130512371275055172) (lf 16443662547) (lf 16443662547))) (node (node (lf 11611185285) (lf 783720904101576748) (lf 8707800042780114944038) (lf 11611185285)) (node (lf 104466222612656) (lf 7379508364282998194206) (lf 104466222612656) (lf 104466222612656)) (node (lf 778271) (lf 9150539935839179931724) (lf 778271) (lf 778271)) (node (lf 66528306077753) (lf 8781388844198808289288) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 7231862348606289805445) (lf 3162407) (lf 7674674273965792755724) (lf 7231862348606289805445)) (node (lf 1433647) (lf 963880277192015939) (lf 134155988795496) (lf 1433647)) (node (lf 44535388921869) (lf 9298059827641410191404) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789404873) (lf 1062926485121359884) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96217938911371) (lf 3391835) (lf 130851414065166) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 1135043453861691459) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178579145) (lf 8855392014166615818286) (lf 132505178579145) (lf 132505178579145)) (node (lf 61030076637231) (lf 11007123492) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1543675913) (lf 109964249595932) (lf 7674674279463350894614) (lf 1543675913)) (node (lf 1564861) (lf 954875276826345500) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 8855355989767643299894) (lf 761931) (lf 761931)) (node (lf 136905641320661) (lf 1071965573368102982) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 15503646887) (lf 1080958479508570156) (lf 8560181059691454447664) (lf 15503646887)) (node (lf 117111747322053) (lf 9297978755151535980574) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 1117010363385823310) (lf 1892581) (lf 1892581)) (node (lf 8389566573) (lf 9002893888271801679880) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 10134610055) (lf 3391797) (lf 8707800028486463782924) (lf 10134610055)) (node (lf 131403384938639) (lf 1080976073842098252) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 8855392013067104190508) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355938164705535279146) (lf 1130511268139532302) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 5436219405) (lf 3178857) (lf 6789194534027151147028) (lf 5436219405)) (node (lf 1499191) (lf 810742494416699420) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 7896026217641687826484) (lf 14430134419) (lf 14430134419)) (node (lf 7584211049) (lf 1130534359494672422) (lf 7584211049) (lf 7584211049))) (node (node (lf 1269899) (lf 136347495456796) (lf 6494001601647080685604) (lf 1269899)) (node (lf 1548349) (lf 1135023662652096540) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 9298167919530025418806) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618382004) (lf 16846323828) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15637880997) (lf 1008901980485435427) (lf 7674737348549831868472) (lf 15637880997)) (node (lf 98531217785703672605851654) (lf 1008893184392675358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 9298276022413756923988) (lf 7315726437) (lf 7315726437)) (node (lf 925793) (lf 9003074032256896827400) (lf 925793) (lf 925793))))) (node (node (node (node (lf 1335431) (lf 3457297) (lf 8559955859918876213260) (lf 1335431)) (node (lf 1417261) (lf 1008905283517022260) (lf 129755526299716) (lf 1417261)) (node (lf 57729796874249) (lf 7895990184446622285868) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 828747552714588168) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624500363) (lf 3293509) (lf 6493992582353198022670) (lf 13624500363)) (node (lf 16174686381) (lf 1080980466318344259) (lf 16174686381) (lf 16174686381)) (node (lf 61028331806735) (lf 7379517380278345973806) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091627) (lf 882790749048438804) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46732801187861) (lf 3219847) (lf 8560181044298291658772) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 1135002771930857500) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 1080962874132250676) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 1130538758212337712) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 352291) (lf 954849988058832926) (lf 127554355527716) (lf 352291)) (node (lf 516127) (lf 9297933719155262193694) (lf 516127) (lf 516127)) (node (lf 16980353237) (lf 9150666034429723279432) (lf 16980353237) (lf 16980353237)) (node (lf 9150697582724241866934) (lf 6493920521460625080328) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 4630683653) (lf 3522845) (lf 91268860657676) (lf 4630683653)) (node (lf 130303739125901) (lf 963870381587324982) (lf 8707908146763358076998) (lf 130303739125901)) (node (lf 1044949476249747592) (lf 7896026213243641315372) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577781959) (lf 792710503452598284) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891447050372) (lf 3490127) (lf 7674728318260832927758) (lf 918828891447050372)) (node (lf 31339638579237) (lf 1117015863829921888) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465225) (lf 7896125293534955274286) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007368016167116) (lf 1130531059885998102) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 100615985488019) (lf 86865915133980) (lf 7305649325995941199894) (lf 100615985488019)) (node (lf 16711622839) (lf 1080963973643681820) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 9298276004821570879540) (lf 118211661586583) (lf 118211661586583)) (node (lf 16309182643) (lf 1130531062973005892) (lf 16309182643) (lf 16309182643))) (node (node (lf 15369281669) (lf 900814494413422636) (lf 7674674293757002055728) (lf 15369281669)) (node (lf 614467) (lf 7896017198347805163550) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 9298122895628379537484) (lf 1843297) (lf 1843297)) (node (lf 136905775554745) (lf 91268592222216) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 2617319431) (lf 3375405) (lf 9002839847275296391180) (lf 2617319431)) (node (lf 61026184060967) (lf 1117002671837872200) (lf 135255768875116) (lf 61026184060967)) (node (lf 59928820162573) (lf 8265060173910305767468) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257865) (lf 1130537656284774412) (lf 15638257865) (lf 15638257865))) (node (node (lf 95667109314694) (lf 3539291) (lf 8781713106670514438158) (lf 95667109314694)) (node (lf 101716973740197) (lf 810734797835190300) (lf 101716973740197) (lf 101716973740197)) (node (lf 131955422757064) (lf 8855401021365870575662) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192090799) (lf 1130504672680280102) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1261038683465875464) (lf 13086867484) (lf 7305793441184017317910) (lf 1261038683465875464)) (node (lf 2056381) (lf 1117004865827602460) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 1008906378532208694) (lf 680011) (lf 680011)) (node (lf 134706483601589) (lf 13959913552) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12416508069) (lf 1116999921515298860) (lf 8781587024572645507120) (lf 12416508069)) (node (lf 125908377247941) (lf 7896107270340352737310) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 1135030259721961550) (lf 1876131) (lf 1876131)) (node (lf 1139548161054703836) (lf 114358336749576) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13355901063) (lf 3522869) (lf 127552744914956) (lf 13355901063)) (node (lf 8781505959783715651726) (lf 1135019264605519939) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510062301325) (lf 8855401020266358947884) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943819) (lf 10403037198) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023082331226124) (lf 3342697) (lf 96766955749396) (lf 1225023082331226124)) (node (lf 65424767508519) (lf 94563234840604) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158341) (lf 7527172400960118521908) (lf 64327135158341) (lf 64327135158341)) (node (lf 7584210993) (lf 1130504673351368752) (lf 7584210993) (lf 7584210993))) (node (node (lf 10478164998020038606860) (lf 138551552344092) (lf 7305703376888051138596) (lf 10478164998020038606860)) (node (lf 4094009373) (lf 1080987063388209180) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 918844280381472840) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2023543) (lf 1130538761970434152) (lf 2023543) (lf 2023543))) (node (node (lf 15637815433) (lf 1080959579020197934) (lf 8781587028970692018232) (lf 15637815433)) (node (lf 127008023044231) (lf 7896161313535881281566) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693637) (lf 9150666042126304673878) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 6124958620587021942796) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597579) (lf 3391763) (lf 82472767504396) (lf 1597579)) (node (lf 26941055082509) (lf 1080971125033140276) (lf 8707908145663846449220) (lf 26941055082509)) (node (lf 110514274869385) (lf 9297942734051098345516) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 16845438984) (lf 7449927751) (lf 7449927751))) (node (node (lf 5167489035) (lf 3293511) (lf 8560027918612425900046) (lf 5167489035)) (node (lf 3691421747) (lf 1117009268907638868) (lf 3691421747) (lf 3691421747)) (node (lf 52232104501263) (lf 8264961095818015064110) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104127639725) (lf 16845537300) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 116558232961156) (lf 3473789) (lf 9002947938064399990804) (lf 116558232961156)) (node (lf 9076653869361651826838) (lf 98961281417244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 8265096207105371308084) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1085498367919587536) (lf 12349300792) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1400995) (lf 1080953531370700830) (lf 96768163708966) (lf 1400995)) (node (lf 12819292335) (lf 783713201815928862) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 963882476215320652) (lf 6510338135) (lf 6510338135)) (node (lf 8121147509) (lf 6124994647185017716744) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 11074084997) (lf 3473695) (lf 7231916387398939181068) (lf 11074084997)) (node (lf 130304812884133) (lf 1116992774085738550) (lf 130855843250256) (lf 130304812884133)) (node (lf 7181279307) (lf 9297978762848117375020) (lf 7181279307) (lf 7181279307)) (node (lf 1908841) (lf 1130511268005314572) (lf 1908841) (lf 1908841))) (node (node (lf 3154239499) (lf 3424597) (lf 108861181181966) (lf 3154239499)) (node (lf 64324987412517) (lf 1117024657037197347) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448841) (lf 9298077843139431333934) (lf 5436448841) (lf 5436448841)) (node (lf 9298226494919463764140) (lf 1130538756467507222) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118208171532423) (lf 94562496643100) (lf 6789149499130388987926) (lf 118208171532423)) (node (lf 2039993) (lf 109956397858844) (lf 2039993) (lf 2039993)) (node (lf 1108007568553951430) (lf 8265042165009354391606) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329415253) (lf 1130537660042870852) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 30239724199943) (lf 954857689941966892) (lf 9002839867066505691184) (lf 30239724199943)) (node (lf 1663171) (lf 7379517371482252951582) (lf 1663171) (lf 1663171)) (node (lf 123709958095056) (lf 9150666036628746534988) (lf 123709958095056) (lf 123709958095056)) (node (lf 1121531563521933496) (lf 96766150443016) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4764852231) (lf 3359023) (lf 107761535320076) (lf 4764852231)) (node (lf 61027123585063) (lf 112155421147203) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827885064449117683724) (lf 954857684640317484) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16712016101) (lf 1130485979371716622) (lf 16712016101) (lf 16712016101))) (node (node (lf 1006739465) (lf 3440993) (lf 6789077440436839301140) (lf 1006739465)) (node (lf 134702591025301) (lf 86866653331484) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 9150593962542034059310) (lf 1728595) (lf 1728595)) (node (lf 1080995317913796782) (lf 1130512369261789222) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 153935386148872) (lf 123151745048604) (lf 7674737329858134196246) (lf 153935386148872)) (node (lf 2056383) (lf 123151745400860) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 8855392018564662329398) (lf 1810635) (lf 1810635)) (node (lf 136905641205973) (lf 1130534362313244752) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15637815463) (lf 810743601377476654) (lf 130853695766576) (lf 15637815463)) (node (lf 8412634141899923931268) (lf 918821190637289502) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 8855401042256591503444) (lf 1892515) (lf 1892515)) (node (lf 9335178535360133824700) (lf 9002947931467330224136) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 73733) (lf 3506487) (lf 135249326424076) (lf 73733)) (node (lf 3288719405) (lf 123151745400899) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 9150593961442522431532) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 1130534357884059662) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 82814444134824463330082835) (lf 3244397) (lf 7674674278363839266836) (lf 82814444134824463330082835)) (node (lf 93694038668630720082395158) (lf 1080958476085461020) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308438262509879364) (lf 8855337974269622157364) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7584194641) (lf 1130512369932877872) (lf 7584194641) (lf 7584194641))) (node (node (lf 10551960965571011592206) (lf 810737553727979550) (lf 9002803831672416895012) (lf 10551960965571011592206)) (node (lf 1548469) (lf 1135039055815114780) (lf 1548469) (lf 1548469)) (node (lf 8389402717) (lf 9150503904843137646664) (lf 8389402717) (lf 8389402717)) (node (lf 7986896983) (lf 1130538762373087342) (lf 7986896983) (lf 7986896983))) (node (node (lf 1044931881714614408) (lf 1135014320159031342) (lf 130854232637496) (lf 1044931881714614408)) (node (lf 8486466154191170060422) (lf 9298113863140357341214) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 9298240000213807661152) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 7674485122781442850828) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 1106053) (lf 3547567) (lf 9076437672385918910476) (lf 1106053)) (node (lf 3154485291) (lf 98966985883700) (lf 8707755023276515573828) (lf 3154485291)) (node (lf 40136939708425) (lf 9150593953745941037086) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 137998775836694) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033287691) (lf 3506491) (lf 81373390077966) (lf 5033287691)) (node (lf 11879702701) (lf 138549404860494) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898132620) (lf 7379508373079091216430) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792429613) (lf 1130493676355878932) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161207443) (lf 3482023) (lf 7305793440084505690132) (lf 14161207443)) (node (lf 101717107859607) (lf 900815587817930780) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509764628) (lf 8265060178308352278580) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7583965233) (lf 1130531061630828592) (lf 7583965233) (lf 7583965233))) (node (node (lf 14966579351) (lf 900806791725080606) (lf 107763145932836) (lf 14966579351)) (node (lf 16980091053) (lf 7527046288075924013086) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 8855392028460266979400) (lf 8389369933) (lf 8389369933)) (node (lf 136905775440055) (lf 76974940848136) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 872488965) (lf 3490073) (lf 7305649320498383061004) (lf 872488965)) (node (lf 90673421238059478307651620) (lf 900827140072210486) (lf 8781587036667273412678) (lf 90673421238059478307651620)) (node (lf 114912455598217) (lf 7896017206044386557996) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 698136016963354636) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217805837) (lf 3391821) (lf 7674638246268285353998) (lf 42334217805837)) (node (lf 12148170899) (lf 1117010366271782998) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929465358) (lf 900815588220796974) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091597) (lf 1130504671606538262) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1237015) (lf 3408255) (lf 135249863294996) (lf 1237015)) (node (lf 8120639543) (lf 1116991671687872540) (lf 8120639543) (lf 8120639543)) (node (lf 12618104422856248672326) (lf 9150548929844295155764) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1085497268139327664) (lf 1130537659237564472) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10773348927598900822020) (lf 1134996726899245086) (lf 7674737338654227218470) (lf 10773348927598900822020)) (node (lf 1548473) (lf 9150368773764572102686) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 7896161338824648720460) (lf 6376054815) (lf 6376054815)) (node (lf 66528440295481) (lf 8559964864919107715080) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 8781442889593360089100) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 109964249645128) (lf 8781713142954398154832) (lf 8707709976289488486540)) (node (lf 1053954476615417994) (lf 8265042159511796252716) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13282196226605860044872) (lf 16845471756) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 5301985295) (lf 3473751) (lf 9076734911060837531662) (lf 5301985295)) (node (lf 33538661720085) (lf 1135039055815114819) (lf 33538661720085) (lf 33538661720085)) (node (lf 7583965257) (lf 1116988373153202222) (lf 7583965257) (lf 7583965257)) (node (lf 62129856700463) (lf 1130504672546062372) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 963870385950048390) (lf 100066497314844) (lf 96767089967126) (lf 963870385950048390)) (node (lf 516139) (lf 1117002666804314140) (lf 516139) (lf 516139)) (node (lf 9076798001593970114710) (lf 7822338321638029361206) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329169461) (lf 16845946950) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282355879) (lf 1008900885470511148) (lf 8560172052492199690288) (lf 12282355879)) (node (lf 97926681079912863791333380) (lf 8264961087021922041886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 1117009263874179150) (lf 843843) (lf 843843)) (node (lf 2056435) (lf 8781478916191355863048) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10134560903) (lf 3178801) (lf 8707754992490189996044) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 1008918477656555596) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323595) (lf 1135001672419491884) (lf 130306155323595) (lf 130306155323595)) (node (lf 16712016073) (lf 828747553117241358) (lf 16712016073) (lf 16712016073))) (node (node (lf 5436219407) (lf 3162467) (lf 9002749779680795328532) (lf 5436219407)) (node (lf 9002839869819446395028) (lf 1116979577059786780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 7379517383576880857140) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946281) (lf 1130531060959739942) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 221195) (lf 131948912074780) (lf 9076734915458884042774) (lf 221195)) (node (lf 2056363) (lf 1008922871206674460) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 9298122883533751631926) (lf 2056415) (lf 2056415)) (node (lf 134705544077493) (lf 15838961772) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 11879620745) (lf 107214061289518) (lf 9003074054247129382960) (lf 11879620745)) (node (lf 43435608825863) (lf 9298077834343338311710) (lf 43435608825863) (lf 43435608825863)) (node (lf 1990819) (lf 9298167936022699835476) (lf 1990819) (lf 1990819)) (node (lf 1024097) (lf 134149546344456) (lf 1024097) (lf 1024097))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 7231790286609372577804) (lf 1597573)) (node (lf 11745452171) (lf 963869287243235380) (lf 8707800059272789360708) (lf 11745452171)) (node (lf 57729796874309) (lf 7379481350381815316524) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 1130485978969063432) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3547567) (lf 82472901722126) (lf 13624254603)) (node (lf 16174686383) (lf 1008922875703066708) (lf 16174686383) (lf 16174686383)) (node (lf 61028331806795) (lf 8855247898978539700270) (lf 61028331806795) (lf 61028331806795)) (node (lf 110016382146554406048989228) (lf 1130500273425743892) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5704491029) (lf 3424633) (lf 9002893894868871446548) (lf 5704491029)) (node (lf 135801968418967) (lf 1008901980485435420) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007206597) (lf 954862082686828596) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107185) (lf 1098975073886666779) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1835166) (lf 89620801503262) (lf 8707755005684329529380) (lf 1835166)) (node (lf 516151) (lf 8264916051025648255006) (lf 516151) (lf 516151)) (node (lf 15101305037) (lf 8855446071655795523656) (lf 15101305037) (lf 15101305037)) (node (lf 1117028513516142806) (lf 7674485120582419595272) (lf 1117028513516142806) (lf 1117028513516142806)))) (node (node (node (lf 2483134469) (lf 3440925) (lf 6494001588452941152268) (lf 2483134469)) (node (lf 90673421238059478307602444) (lf 954863187500105782) (lf 130855172161606) (lf 90673421238059478307602444)) (node (lf 936859236700815496) (lf 9297969755648862617644) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577847527) (lf 738675560435449868) (lf 16577847527) (lf 16577847527))) (node (node (lf 112159649513604) (lf 3359055) (lf 9076590795872761413646) (lf 112159649513604)) (node (lf 16308920467) (lf 1080987063388209187) (lf 16308920467) (lf 16308920467)) (node (lf 53331750412365) (lf 9150485876150976970798) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590573) (lf 1130517865746268182) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838921751) (lf 3539327) (lf 6125057705276382412822) (lf 5838921751)) (node (lf 136901614297269) (lf 100060793061404) (lf 136901614297269) (lf 136901614297269)) (node (lf 12618104422856248573974) (lf 9298167918430513791028) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443662515) (lf 936856485035114564) (lf 16443662515) (lf 16443662515))) (node (node (lf 15369347237) (lf 810742501865848876) (lf 134151559610406) (lf 15369347237)) (node (lf 1597507) (lf 7527082316872943042590) (lf 1597507) (lf 1597507)) (node (lf 15101321431) (lf 9298113888429124780108) (lf 15101321431) (lf 15101321431)) (node (lf 8121032761) (lf 9002749773083725561864) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1105927) (lf 3211559) (lf 101164465455116) (lf 1105927)) (node (lf 26941189349415) (lf 963880284506996808) (lf 135255500439656) (lf 26941189349415)) (node (lf 42336231399437) (lf 918828887218683948) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145191) (lf 1130533258238197772) (lf 16175145191) (lf 16175145191))) (node (node (lf 96217938911367) (lf 3440987) (lf 134149948997646) (lf 96217938911367)) (node (lf 93091568025198314593337364) (lf 1135043458626453624) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353741) (lf 9150539919346505515054) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449927759) (lf 1130533259848810532) (lf 7449927759) (lf 7449927759))) (node (node (lf 3825393685) (lf 112155286855708) (lf 101165136543766) (lf 3825393685)) (node (lf 1548467) (lf 963882476215304220) (lf 1548467) (lf 1548467)) (node (lf 761883) (lf 9150503894947532996662) (lf 761883) (lf 761883)) (node (lf 136905641320629) (lf 1130534361642156102) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15503515783) (lf 1080971124496269356) (lf 114361021104176) (lf 15503515783)) (node (lf 112713432342661) (lf 7527172388865490616350) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 1135024762163740750) (lf 1925349) (lf 1925349)) (node (lf 8389566525) (lf 7674737322161552801800) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 8781587004781436207116) (lf 11208351879)) (node (lf 7010555477762724118670) (lf 1117004868713644108) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886871693) (lf 9150539918246993887276) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 891797947900542990) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436219401) (lf 3211625) (lf 7231916391796985692180) (lf 5436219401)) (node (lf 31339772796967) (lf 819749693805658140) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309182611) (lf 8264961099116549947444) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913489) (lf 1130537658029604902) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10478020865789331144716) (lf 136352529055772) (lf 7305658340891777351716) (lf 10478020865789331144716)) (node (lf 4094074925) (lf 1080981565829988380) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 9150666024534118629430) (lf 1728667) (lf 1728667)) (node (lf 9150688575524852891828) (lf 16846340214) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 15637717129) (lf 1008901984982138926) (lf 108863999754296) (lf 15637717129)) (node (lf 98531217821732469624815622) (lf 1080950779504345118) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 8855446079352376918102) (lf 7852597349) (lf 7852597349)) (node (lf 8389599345) (lf 9003083039456151584776) (lf 8389599345) (lf 8389599345))))) (node (node (node (node (lf 1597575) (lf 3490065) (lf 9002677717688710758412) (lf 1597575)) (node (lf 26941055131685) (lf 1008905279020490804) (lf 130855037943876) (lf 26941055131685)) (node (lf 12101424440460528091144) (lf 8264925065921484406828) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7986815079) (lf 1130511267736879112) (lf 7986815079) (lf 7986815079))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 7231862345302922264590) (lf 7453250302387237781643)) (node (lf 16174686381) (lf 1080980471888609364) (lf 16174686381) (lf 16174686381)) (node (lf 61028197556295) (lf 7527091332868290822190) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057873101) (lf 1130511268542185492) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117110136283283) (lf 3391869) (lf 114359142055956) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 819754091852234780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 1116991671688085556) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507057856689) (lf 882806692436803640) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 417827) (lf 963859941058854942) (lf 129753378816036) (lf 417827)) (node (lf 1564855) (lf 6715398556030482104350) (lf 1564855) (lf 1564855)) (node (lf 16980353229) (lf 9298239987019668127816) (lf 16980353229) (lf 16980353229)) (node (lf 1117028512710705334) (lf 7674512142180183867400) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 8560036924712169029644) (lf 4630814725)) (node (lf 97318390243469) (lf 963877534855512118) (lf 9003056051943247773766) (lf 97318390243469)) (node (lf 1044949476249731208) (lf 8264961094718503436332) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577781927) (lf 1130500272888872972) (lf 16577781927) (lf 16577781927))) (node (node (lf 112161729912964) (lf 3539279) (lf 107761669537806) (lf 112161729912964)) (node (lf 31339638579221) (lf 1117015860944044099) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192783) (lf 8265060175009817395246) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167084) (lf 1130533258909286422) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118208171532435) (lf 107212987154460) (lf 90170020102166) (lf 118208171532435)) (node (lf 1515701) (lf 1116992771199516700) (lf 1515701) (lf 1515701)) (node (lf 135804116164759) (lf 7527172402059630149686) (lf 135804116164759) (lf 135804116164759)) (node (lf 9224480056519836713138) (lf 1130533261996294212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 125906229502117) (lf 900827139401121836) (lf 101166881374256) (lf 125906229502117)) (node (lf 680003) (lf 8855247890182446678046) (lf 680003) (lf 680003)) (node (lf 1585320401457348688) (lf 8855446073854818779212) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775456441) (lf 9002758780282980319240) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4764803079) (lf 3391789) (lf 9076626823570268815372) (lf 4764803079)) (node (lf 61026184060943) (lf 1135017068199903304) (lf 135256305746036) (lf 61026184060943)) (node (lf 59928551661581) (lf 8855355984270085161004) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803301) (lf 1130538755796418572) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 95668115988618) (lf 3318163) (lf 9003083042754686468110) (lf 95668115988618)) (node (lf 134702591025331) (lf 819741997224149020) (lf 134702591025331) (lf 134702591025331)) (node (lf 131956429430988) (lf 9150548926545760272430) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192058031) (lf 882796796832153638) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 153933104447496) (lf 116559171977244) (lf 7674728322658879438870) (lf 153933104447496)) (node (lf 1564851) (lf 1135019264605519900) (lf 1564851) (lf 1564851)) (node (lf 12765570287955020955674) (lf 1080963973643878454) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 139104933028069) (lf 16846028880) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11208532105) (lf 1135001675037114412) (lf 9002947953457562779696) (lf 11208532105)) (node (lf 117111747289221) (lf 8855337962174994251806) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 1117024657037197390) (lf 1925351) (lf 1925351)) (node (lf 1139548161054703804) (lf 8560226073697495678984) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 129751768203276) (lf 13356032135)) (node (lf 8781505959783715618958) (lf 1135019269370642508) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323533) (lf 9150548925446248644652) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 16845488142) (lf 16040943787) (lf 16040943787))) (node (node (lf 1225023082331226120) (lf 3506539) (lf 8707655917696434176020) (lf 1225023082331226120)) (node (lf 65424767508503) (lf 954857684640038940) (lf 65424767508503) (lf 65424767508503)) (node (lf 46734814781461) (lf 7822320306140008218676) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584194665) (lf 882802294390292528) (lf 7584194665) (lf 7584194665))) (node (node (lf 85837127663780156267462668) (lf 774708756708950046) (lf 96768029491236) (lf 85837127663780156267462668)) (node (lf 8389107757) (lf 1117015860944044060) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 7822338331533634011208) (lf 1810525) (lf 1810525)) (node (lf 8121147479) (lf 1130534364192292972) (lf 8121147479) (lf 8121147479))) (node (node (lf 15637880969) (lf 1116988376039227438) (lf 9002947957855609290808) (lf 15637880969)) (node (lf 1035945575462789314) (lf 8265096195010743402526) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693605) (lf 9298239994716249522262) (lf 7315693605) (lf 7315693605)) (node (lf 3195139) (lf 6493893502061884063756) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335443) (lf 3424531) (lf 8707538819708075819020) (lf 1335443)) (node (lf 59926672416805) (lf 1116991674574110772) (lf 9003056050843736145988) (lf 59926672416805)) (node (lf 128107132035271) (lf 7379508371979579588652) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 1130531058946473992) (lf 7449927719) (lf 7449927719))) (node (node (lf 5167489029) (lf 3342663) (lf 6494001589552452780046) (lf 5167489029)) (node (lf 3557187603) (lf 1135023665269669972) (lf 3557187603) (lf 3557187603)) (node (lf 61028197523471) (lf 8855256906177794457646) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307900154029) (lf 1130537656821645332) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 116560313360530) (lf 3506557) (lf 127553281785876) (lf 116560313360530)) (node (lf 9076653868811560468630) (lf 954862082686615580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 8855392017465150701620) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587504) (lf 16845832248) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1466531) (lf 1080950779504255006) (lf 8707655927592038826022) (lf 1466531)) (node (lf 12819292319) (lf 7822203200455068467230) (lf 12819292319) (lf 12819292319)) (node (lf 6510338127) (lf 1008918473160114252) (lf 6510338127) (lf 6510338127)) (node (lf 66528440393833) (lf 7231799291609604079624) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 7305703363693911605260) (lf 13221568645)) (node (lf 130303739076749) (lf 1116999922186387510) (lf 134154378182736) (lf 130303739076749)) (node (lf 5167996939) (lf 7527172396562072010796) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642313) (lf 1130512367516958732) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2080497671) (lf 3539285) (lf 114358739402766) (lf 2080497671)) (node (lf 64324987412501) (lf 1117024659922944112) (lf 64324987412501) (lf 64324987412501)) (node (lf 62128917192781) (lf 954858784151945262) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007367613317292) (lf 747687708499165220) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118209782210711) (lf 107213926793244) (lf 7305658333195195957270) (lf 118209782210711)) (node (lf 516157) (lf 954873077803057180) (lf 516157) (lf 516157)) (node (lf 999917328870719638) (lf 8855337975369133785142) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 64329148440629) (lf 1130538759554515012) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10846928735012479320070) (lf 954857684640227372) (lf 9076626843361478115376) (lf 10846928735012479320070)) (node (lf 1728707) (lf 7527091324072197799966) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 9298239989218691383372) (lf 843877) (lf 843877)) (node (lf 136905708437688) (lf 8560081958509419560968) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 2617434119) (lf 3408175) (lf 8707745985290935238668) (lf 2617434119)) (node (lf 61026049777679) (lf 112163272900684) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 963864884029276204) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241481) (lf 738675560569667598) (lf 15638241481) (lf 15638241481))) (node (node (lf 3288457229) (lf 3473761) (lf 7674521155976508391444) (lf 3288457229)) (node (lf 134702322458773) (lf 954849988058529820) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 9298167915131978907694) (lf 5839167571) (lf 5839167571)) (node (lf 131957436268718) (lf 936839992360697894) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1269787) (lf 123156241842204) (lf 108861718052886) (lf 1269787)) (node (lf 1466539) (lf 131948912164892) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 9150539923744552026166) (lf 2056413) (lf 2056413)) (node (lf 136905641205941) (lf 1130537660848177232) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12416508041) (lf 819750800632234030) (lf 134152230699056) (lf 12416508041)) (node (lf 8412670170696942895236) (lf 7822338308443889827870) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 9150548947436481200212) (lf 1990891) (lf 1990891)) (node (lf 974959) (lf 9076734907762302648328) (lf 974959) (lf 974959)))) (node (node (node (lf 598025) (lf 3359035) (lf 9076842996352382992396) (lf 598025)) (node (lf 62125695688749) (lf 131948912164931) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306960629901) (lf 9298167914032467279916) (lf 130306960629901) (lf 130306960629901)) (node (lf 59930564993069) (lf 1130537656418992142) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10134659219) (lf 3309933) (lf 101165002326036) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 1116987273641295900) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544200348022960848916) (lf 9298059832039456702516) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7584194609) (lf 936845489918836784) (lf 7584194609) (lf 7584194609))) (node (node (lf 10551960982613777399830) (lf 810734798842003486) (lf 9076590807967389319204) (lf 10551960982613777399830)) (node (lf 1548461) (lf 1135043453861691420) (lf 1548461) (lf 1548461)) (node (lf 6510321693) (lf 9298077857433082495048) (lf 6510321693) (lf 6510321693)) (node (lf 7986667575) (lf 1130538762775740532) (lf 7986667575) (lf 7986667575))) (node (node (lf 1044936279761125512) (lf 819754099167117364) (lf 134152767569976) (lf 1044936279761125512)) (node (lf 1035945575395639430) (lf 8855401012569777553438) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709733) (lf 9298276029010826690656) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 78074720927756) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1138821) (lf 3358987) (lf 6051198665889813790732) (lf 1138821)) (node (lf 11745468587) (lf 98961281540148) (lf 9002902928456405270596) (lf 11745468587)) (node (lf 57729796874311) (lf 9150666011339979096094) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 137999849668635) (lf 15906676933) (lf 15906676933))) (node (node (lf 80396297311661228071944203) (lf 3522875) (lf 8559955861018387841038) (lf 80396297311661228071944203)) (node (lf 11879702701) (lf 138546787237955) (lf 11879702701) (lf 11879702701)) (node (lf 8707854107422429315212) (lf 7527082325669036064814) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 747682760227078164) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7748434236364146507923) (lf 3195253) (lf 7674728321559367811092) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 918829986595848220) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319301) (lf 8855355988668131672116) (lf 134704470319301) (lf 134704470319301)) (node (lf 111225344864161882050265136) (lf 1130533260654116912) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14966579343) (lf 900827138461597726) (lf 8560172045895129923620) (lf 14966579343)) (node (lf 1564735) (lf 774706002561171486) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 9298113886230101524552) (lf 6241755165) (lf 6241755165)) (node (lf 136905775308983) (lf 5460875831733246869512) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1409359877) (lf 3522841) (lf 90169349013516) (lf 1409359877)) (node (lf 90673421184014633310388236) (lf 918834390481076278) (lf 9002947965552190685254) (lf 90673421184014633310388236)) (node (lf 128106595131529) (lf 8264952087519248678956) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 698139315498287116) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 3457357) (lf 96766553096206) (lf 112711552835723)) (node (lf 16308936883) (lf 1117010363385823299) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929432590) (lf 7896107279136445759534) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091565) (lf 882790749182656534) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3691175955) (lf 3441023) (lf 9003056024455457079316) (lf 3691175955)) (node (lf 8120639541) (lf 1135006070465789980) (lf 8120639541) (lf 8120639541)) (node (lf 12617996332616565440534) (lf 9298122882434240004148) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986913395) (lf 1130538758749208632) (lf 7986913395) (lf 7986913395))) (node (node (lf 88255274414894044026257412) (lf 1134993975838007326) (lf 108862791794726) (lf 88255274414894044026257412)) (node (lf 1548465) (lf 9297942726354516951070) (lf 1548465) (lf 1548465)) (node (lf 778319) (lf 8265096220299510841420) (lf 778319) (lf 778319)) (node (lf 8121131113) (lf 8707538817509052563464) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 13221666949) (lf 3309861) (lf 9002803818478277361676) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 954873077803057219) (lf 129757942218856) (lf 8707709974640019669132)) (node (lf 1679437) (lf 8855337969871575646252) (lf 1679437) (lf 1679437)) (node (lf 13282196226605860028488) (lf 1044920335097200652) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 43433863667727) (lf 3539287) (lf 127552879132686) (lf 43433863667727)) (node (lf 64324987297813) (lf 1135039060579942512) (lf 64324987297813) (lf 64324987297813)) (node (lf 7584096337) (lf 1135002771931119662) (lf 7584096337) (lf 7584096337)) (node (lf 7449960527) (lf 882795697320525860) (lf 7449960527) (lf 7449960527))) (node (node (lf 963870386419851398) (lf 100060054863900) (lf 8707655918795945803798) (lf 963870386419851398)) (node (lf 417835) (lf 1135017065582231580) (lf 417835) (lf 417835)) (node (lf 778333) (lf 7896125297933001785398) (lf 778333) (lf 778333)) (node (lf 112434676557187077582389300) (lf 1130531063107223622) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745419399) (lf 1008900880973979692) (lf 7674737344151785357360) (lf 11745419399)) (node (lf 97926681115941660810297348) (lf 8855256897381701435422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 1135023662652096590) (lf 942187) (lf 942187)) (node (lf 2056427) (lf 7674728314962298044424) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208302727) (lf 3244337) (lf 114358605185036) (lf 11208302727)) (node (lf 97318524510351) (lf 1008918473160097859) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724082829) (lf 7896161321232462676012) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063176) (lf 1130504671069667342) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3288440841) (lf 3195235) (lf 6789149498030877360148) (lf 3288440841)) (node (lf 9002857884217955877012) (lf 1134993975837704220) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 7527091336166825705524) (lf 14295916691) (lf 14295916691)) (node (lf 7584211053) (lf 1130533259983028262) (lf 7584211053) (lf 7584211053))) (node (node (lf 1302683) (lf 131954482479132) (lf 127553416003606) (lf 1302683)) (node (lf 2056347) (lf 1080980466318344220) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 8855446061760190873654) (lf 1826971) (lf 1826971)) (node (lf 9298276040563618513108) (lf 16846258284) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15637815461) (lf 954858789453594670) (lf 7674728341350577111096) (lf 15637815461)) (node (lf 56630687899719) (lf 954849988058923038) (lf 56630687899719) (lf 56630687899719)) (node (lf 8929278100447367282850) (lf 9150666041026793046100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 991345) (lf 135249057988616) (lf 991345) (lf 991345))))) (node (node (node (node (lf 1138823) (lf 3375377) (lf 7674512144379207122956) (lf 1138823)) (node (lf 15772016811) (lf 963869282075697204) (lf 9002947964452679057476) (lf 15772016811)) (node (lf 44535120437257) (lf 7527055302971760164908) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 1130494775062216712) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3178821) (lf 8781325797102559870990) (lf 11476787339)) (node (lf 16174686383) (lf 1008922871206674499) (lf 16174686383) (lf 16174686383)) (node (lf 61028331806791) (lf 9150395804158429397038) (lf 61028331806791) (lf 61028331806791)) (node (lf 110016824881924623630434348) (lf 828743699054944276) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 3556941829) (lf 3449251) (lf 7674737328758622568468) (lf 3556941829)) (node (lf 135802505322663) (lf 1080959575597105180) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510330671253) (lf 963869282075787316) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192074449) (lf 1130537658700693552) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 303139) (lf 86866653634590) (lf 9002902910864219226148) (lf 303139)) (node (lf 4228243487) (lf 8855211861385427648542) (lf 4228243487) (lf 4228243487)) (node (lf 16980386013) (lf 9150593976835685220424) (lf 16980386013) (lf 16980386013)) (node (lf 1117028513516142774) (lf 78074452492296) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 4630618117) (lf 3473693) (lf 7231871351402665394188) (lf 4630618117)) (node (lf 130304007577771) (lf 954863182198366262) (lf 134153707094086) (lf 130304007577771)) (node (lf 8560226109437932765320) (lf 7379517379178834346028) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 1130493675819008012) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891447050372) (lf 3408207) (lf 7674674275065304383502) (lf 918828891447050372)) (node (lf 8929043885775664726162) (lf 1080987063388209219) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843434573) (lf 9298059828740921819182) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307497500845) (lf 10403102742) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 30238650327059) (lf 138551552344099) (lf 6493992586751244533782) (lf 30238650327059)) (node (lf 1515703) (lf 963870381587218460) (lf 1515703) (lf 1515703)) (node (lf 103367511432038389123694614) (lf 9150666023434607001652) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880275) (lf 13154607172) (lf 16577880275) (lf 16577880275))) (node (node (lf 12148056197) (lf 878300894926897196) (lf 135251071254566) (lf 12148056197)) (node (lf 565315) (lf 810734799580200990) (lf 565315) (lf 565315)) (node (lf 15101321375) (lf 8855401037858544992332) (lf 15101321375) (lf 15101321375)) (node (lf 13872496543863466164280) (lf 7305658325498614562824) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1006706695) (lf 3309863) (lf 8560117989505461846028) (lf 1006706695)) (node (lf 26941189349391) (lf 1080973874818842696) (lf 130857722298476) (lf 26941189349391)) (node (lf 59928820162629) (lf 7822338316140471222316) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915977) (lf 1071941932861472780) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 783713206178758790) (lf 3473755) (lf 135249460641806) (lf 783713206178758790)) (node (lf 93091568025196665124454420) (lf 774706000279355420) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132506252353737) (lf 9298113871936450363438) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449927727) (lf 1130537657895387172) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825393673) (lf 112163272884252) (lf 8707691947592964833302) (lf 3825393673)) (node (lf 1548459) (lf 1008918473160097820) (lf 1548459) (lf 1548459)) (node (lf 778323) (lf 9298077847537477845046) (lf 778323) (lf 778323)) (node (lf 139104664576213) (lf 1130537660177088582) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8486322024707295297670) (lf 1116987276527599660) (lf 8560226095687728234544) (lf 8486322024707295297670)) (node (lf 125908377215173) (lf 900806792127774750) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 1080987063388209230) (lf 1990885) (lf 1990885)) (node (lf 14020088509751603462204) (lf 108860778528776) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 13355835527) (lf 3473717) (lf 9002947933666353479692) (lf 13355835527)) (node (lf 8781505959783715651750) (lf 1117004865827602499) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323589) (lf 9298113870836938735660) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 1130512367651176462) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225005487863463944) (lf 3260777) (lf 7305703368091958116372) (lf 1225005487863463944)) (node (lf 31339772796951) (lf 900814488306286620) (lf 31339772796951) (lf 31339772796951)) (node (lf 8929188018558074372242) (lf 8855256909476329340980) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856913457) (lf 1130538757541249062) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10478164980977407000588) (lf 138549404860444) (lf 91270471270436) (lf 10478164980977407000588)) (node (lf 4094074909) (lf 1117010363385823260) (lf 4094074909) (lf 4094074909)) (node (lf 2056395) (lf 9298239977124063477814) (lf 2056395) (lf 2056395)) (node (lf 9298262528114529304756) (lf 1130533264412213352) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12416589961) (lf 1008901980485607470) (lf 8781541992974418231352) (lf 12416589961)) (node (lf 98531217821735768159698950) (lf 1116979577060179998) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258181) (lf 9150593984532266614870) (lf 7047258181) (lf 7047258181)) (node (lf 8389533793) (lf 5460875833932270125068) (lf 8389533793) (lf 8389533793))))) (node (node (node (node (lf 1204363) (lf 3522833) (lf 9076464693983683182604) (lf 1204363)) (node (lf 26941055131661) (lf 1080962877555081268) (lf 134153572876356) (lf 26941055131661)) (node (lf 12101532530700077006856) (lf 8855220876281263800364) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047274567) (lf 1130512367248523272) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3162439) (lf 7305649321597894688782) (lf 1155085)) (node (lf 1974449) (lf 1117009266760155220) (lf 1974449) (lf 1974449)) (node (lf 43435743043599) (lf 819750794927980590) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057873069) (lf 1130512368053829652) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117110136283269) (lf 3416479) (lf 8560226080294565445652) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 900818886352863260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990909030104334484) (lf 1135006070466002996) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507057660081) (lf 1130511270958104632) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1351843) (lf 963857187447791646) (lf 135250937036836) (lf 1351843)) (node (lf 1564847) (lf 7379481342685233922078) (lf 1564847) (lf 1564847)) (node (lf 1135030266232471756) (lf 9298276015816687157320) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1112522164304265398) (lf 81372987424776) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 9463472261) (lf 3408159) (lf 8707610877302113878028) (lf 9463472261)) (node (lf 130304007577765) (lf 1008906383028650038) (lf 127557308317776) (lf 130304007577765)) (node (lf 1663051) (lf 8855256905078282829868) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 828747552983023628) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 3375445) (lf 8781532962685419290638) (lf 1171471)) (node (lf 64325255864371) (lf 1135030262339436640) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510223439) (lf 8855355985369596788782) (lf 6510223439) (lf 6510223439)) (node (lf 8855504637150434525356) (lf 1130534358420930582) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782145171) (lf 94560953065500) (lf 8560027923010472411158) (lf 118209782145171)) (node (lf 16711622837) (lf 1135007169977434140) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068487) (lf 900819986267308086) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007157) (lf 1071964473856475204) (lf 2007157) (lf 2007157))) (node (node (lf 8412526040113556504708) (lf 918828887084392492) (lf 8560118009296671146032) (lf 8412526040113556504708)) (node (lf 1614019) (lf 9150395795362336374814) (lf 1614019) (lf 1614019)) (node (lf 15101321425) (lf 9150593979034708475980) (lf 15101321425) (lf 15101321425)) (node (lf 136905641238713) (lf 6789194527430081380360) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1543626759) (lf 3457325) (lf 7305793435686459179020) (lf 1543626759)) (node (lf 25841409253391) (lf 1135017065582231619) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 9150503889449974857772) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145189) (lf 698139315632504846) (lf 16175145189) (lf 16175145189))) (node (node (lf 95668115988614) (lf 3375457) (lf 6124994653782087483412) (lf 95668115988614)) (node (lf 101716973625493) (lf 900806791724777500) (lf 101716973625493) (lf 101716973625493)) (node (lf 131956429430984) (lf 9298122879135705120814) (lf 131956429430984) (lf 131956429430984)) (node (lf 131957436268774) (lf 1130511269750145062) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 153935386165268) (lf 116553870237724) (lf 107762206408726) (lf 153935386165268)) (node (lf 1564843) (lf 116553870327836) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 1116992771199713334) (lf 1827037) (lf 1827037)) (node (lf 139104933028053) (lf 1130533262801600592) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15637733541) (lf 1135001672419401772) (lf 127555160834096) (lf 15637733541)) (node (lf 8412670172896167502018) (lf 9150485867354883948574) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 1135039055815114830) (lf 1990887) (lf 1990887)) (node (lf 1139548161054572732) (lf 8707800026287440527368) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1122313) (lf 3408183) (lf 130851279847436) (lf 1122313)) (node (lf 8781505959233624260750) (lf 116553870327875) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 9298122878036193493036) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 1130531059349127182) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225023082331209736) (lf 3178861) (lf 7231952420594004721684) (lf 1225023082331209736)) (node (lf 65424633258023) (lf 963864884028997660) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327672045637) (lf 7896107282434980642868) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129722695761) (lf 1130511270421233712) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302559) (lf 774706001822973982) (lf 8560081973902582349860) (lf 1302559)) (node (lf 8389107741) (lf 1135030259721961500) (lf 8389107741) (lf 8389107741)) (node (lf 6510321749) (lf 7896125307828606435400) (lf 6510321749) (lf 6510321749)) (node (lf 8121147447) (lf 1130537662727225452) (lf 8121147447) (lf 8121147447))) (node (node (lf 828759099600830600) (lf 1135002774548742190) (lf 9076734934150581715000) (lf 828759099600830600)) (node (lf 963880284776317062) (lf 8855392005370522796062) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564549) (lf 9298276023513268551766) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 6789041407241773760524) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597587) (lf 3375385) (lf 6125057699778824273932) (lf 1597587)) (node (lf 59926672416781) (lf 1135006073083625524) (lf 114362497499206) (lf 59926672416781)) (node (lf 114912455614601) (lf 7527082324569524437036) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798663) (lf 1130533257969762312) (lf 7986798663) (lf 7986798663))) (node (node (lf 3020136461) (lf 3408201) (lf 8707610878401625505806) (lf 3020136461)) (node (lf 3691405331) (lf 1135023662652096579) (lf 3691405331) (lf 3691405331)) (node (lf 100949364644900102929465414) (lf 9150404811357684154414) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091621) (lf 738675561106538518) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 954862087049461892) (lf 3539325) (lf 129752305074196) (lf 954862087049461892)) (node (lf 1515577) (lf 963869282075574300) (lf 1515577) (lf 1515577)) (node (lf 1098999269653250196) (lf 9150539922645040398388) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8892402629997261095088) (lf 1130531062167699512) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1351717) (lf 1080971123556745246) (lf 9076590809066900946982) (lf 1351717)) (node (lf 12819226783) (lf 7895990176750040891422) (lf 12819226783) (lf 12819226783)) (node (lf 794719) (lf 1080976068271784012) (lf 794719) (lf 794719)) (node (lf 66528440393785) (lf 7305586267904576503816) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 10000375941) (lf 3522847) (lf 7674638245168773726220) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 1135007172595253302) (lf 135253889826896) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 900814488709169196) (lf 15772262603) (lf 15772262603)) (node (lf 13282196226605860044900) (lf 1130517865075179532) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 3154239495) (lf 3359063) (lf 8560226076996030562318) (lf 3154239495)) (node (lf 31339638464533) (lf 1117024657037197379) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 963865983540903982) (lf 6510223437) (lf 6510223437)) (node (lf 1957999) (lf 792723697592205339) (lf 1957999) (lf 1957999))) (node (node (lf 819742003734659206) (lf 95668450738204) (lf 91269531746326) (lf 819742003734659206)) (node (lf 499763) (lf 963880277192015900) (lf 499763) (lf 499763)) (node (lf 1108007568553951382) (lf 9150485880549023481910) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727597867093) (lf 936857584546742342) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10847144912193109418018) (lf 954870334929666092) (lf 7305793455477668479024) (lf 10847144912193109418018)) (node (lf 1613893) (lf 819741998834958366) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 9298276018015710412876) (lf 876645) (lf 876645)) (node (lf 136905708339384) (lf 7674674271766769500168) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 4764917767) (lf 3457327) (lf 7674737324360576057356) (lf 4764917767)) (node (lf 91276186993368266130636814) (lf 954875282128011340) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939107644646129676) (lf 1008900880974069804) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803273) (lf 747682759824424974) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5435940877) (lf 3490145) (lf 82473304375316) (lf 5435940877)) (node (lf 6936804533563976614036) (lf 963857187447488540) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7718215763) (lf 9150666020136072118318) (lf 7718215763) (lf 7718215763)) (node (lf 131957436235950) (lf 1130517866820010022) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 237595) (lf 123151745310748) (lf 114359276273686) (lf 237595)) (node (lf 1466523) (lf 136347495546908) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 9298113876334496874550) (lf 1810587) (lf 1810587)) (node (lf 136905641074869) (lf 1130538760359821392) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15637880999) (lf 900827139535339566) (lf 135251742343216) (lf 15637880999)) (node (lf 8412670172895966150788) (lf 7896125284738862252062) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 9298122900026426048596) (lf 1925315) (lf 1925315)) (node (lf 1720439936224313406) (lf 127552476479496) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 13490004103) (lf 3391803) (lf 9003074034455920082956) (lf 13490004103)) (node (lf 7583703087) (lf 131954482479182) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898132676) (lf 9150666019036560490540) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930637) (lf 1130538755930636302) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013707411) (lf 3285391) (lf 8560117993903508357140) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1135001672419213340) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509879316) (lf 918833285265195060) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7584161873) (lf 1130517867491098672) (lf 7584161873) (lf 7584161873))) (node (node (lf 10551960982613777399822) (lf 819744752982736926) (lf 7305739405685070168100) (lf 10551960982613777399822)) (node (lf 2072765) (lf 6420241643651337650206) (lf 2072765) (lf 2072765)) (node (lf 6241820749) (lf 1080973869248528456) (lf 6241820749) (lf 6241820749)) (node (lf 136905775538391) (lf 5239505895649074839560) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1044936280432230536) (lf 900827139937992756) (lf 135252279214136) (lf 1044936280432230536)) (node (lf 1646665) (lf 9150548917749667250206) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 9298276037806919712880) (lf 16443580645) (lf 16443580645)) (node (lf 3449251) (lf 8707502790911056789516) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p36660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4499d47fb8ff6224a9b0c19100a618863109360a7a319b435b53cf875e00ac1e353cd8e12189436d53cb8a420bac0a253c98e521e3a9e3c5430d654f1640a8836a787083c1b453c18322188c0e148099012021a9dfc91711b216d29dec25103814eee44d93b703814ee601f80b491e723cc42853b791aa213a9dac56308fd4ece11c847b015d4ec62f58642a75f18b43cb93ad8bba1b829d5c64307d64ea69a388eaa74f094c0e045438bba1d9a2a0c5410ac2150a96cc07525b14e96271853ea7471ca430585e691cb0edc47253a1807e4daa9cac2f9272923ce44588f30c7d187e30f852307d90c6e319806907f50c6618c835506354e7e01b8794a66f063c99b539d8ece0a9c35e539583224e529cdc19105e6070c9a68644a7330024002813ea72f00140a053958c3201740e153938e521ecc3c943f587720fd2174c06f07f10b96174834d05c9051e21186010ccd050e0a3801102851dc607e81188ed71d143a08b688d7b1dc42e7876a8d731af42e686b89237246c42bc90510ad4e4630b8642a71f0814131538d8c1e06da284c5090ae54e2e04480aaa713028c835538787360c4a9c2c0fd02814e0e2e585cd0db14df625c937ca7031eb4863537f914a245c457537d818a1b148614d9d8972131c2608d9ca6f7028c5a741a3831e00b411081a2a6f303f408f53778e4a4dd633686ba8f2b022405747918f22175c3ca53738332073e31a81cea59f0e5c9675371876e162c2c683dea6df24b4443c349111a221a43cc90f10f14db61208249041202b29b5c08901594da60b580aca6cf139439a49079226241a9b2c08901a14d8e0cd820900414d8617981c2a6bf004c2f3535d8c460fae1d883eaa6b749543d591fea6b30ec403083eca6af0a8c1b453558f3e47e29a9c04702354d460cc86310bcd4cd61a885729217018c99a48679216219a9a7c64103824d3636e88ea90cb2444432531780224c5a9a5c20704d93a7679282bf1d39246648c88bb921e22ea9a4c5e70f8a1cbc2b9490d8006210448887f0834f063c95681a68fff1ffc48643c5875e0f129a3c911112d4d160c781a2a6870194041534184da1b6a99fc6250ccd4ce63e29338a67b0ebc2f7840d07894cee1178368a6731cac2b95337857e17c401881a4a66b081c04780cea6671d8c3eb40b581fa046a058c0b1000e02d2998c4bf01e54cbe2c883cb09014cb60b0838b025205f2995c161071e031c0bf53298cbe132c39244618ec21d3c2f3445b88b6152c23045298a524c9e9588838a64b1f8c3f08df88fb316543ec47f78f861f5c3ec87290c0a179a091c28f0e39047608e800902451fd600187f70fe94c8e339844487fb01cc1fe4823921e208a1fec3b90a7218cc1fe53218c020f5a98fc6ef0c261912286c5f10345141e283850d0ae54c7631a87bea637184c3758644a633060c0a09317802e034298ac2ab06d14c4e1dc841d0c520fea988c2a306294c360c1930d019d4c3e8f892370f4a48fa986c01702814c2e1c18385036d4c2648888eaa60f12f45a980a315f94c161db819700920082981c4e30ae54c06303847707bd2426237871709a51fee3fd8908a5ff39ec73c8572a5fb210c47652fb88324baa97cc60f00920f6a97bc8d511254bd60c1813f002e033a421c91310854bce0c180d4a5e31074936c62925d521260c1926c8ffb1ff4424409582d60252977c0a101462bea976c09101a10fde1dc83f6a5d70ee41fc52e98c5e18dc13752d987724b62973c7eb0fca3202972d2a11cc54b8e1cb83aaa5c3128496fc80110754b7630486b6a4db034400b813e916349b445852db8cda1b5a96cc63707f14b5e0cc81cea5ab0dec1d552d3820604fa968c0fd027d4b3e103828504e54b362c88516a5970c7c1d552c98c664b1e1dc83fca58b0ee431b83fca587066431b81cea58316342648480a57f0df41d548ad924622b247dc90b11f54af60c58be0a5771ca43b352b9a57237ec3548c7ca5731a943588c7890e716342404805900a21ca95bc58f07064ad63e187d89123244c44848bf924622fa959c81511b1200640088b090ab245c42a52b18ffe230a957c28b07554ab644988d5108d4aae1be9282a553199421a52a790da243c41652a5867619943df52a39122244c47652a182ce05ac06852618b92498447b529f8cda1ad294ec86d121e246294dc20704dd4a663138666a52f081c35781ad04814a562e5878ea527175c2ee86d6a523172c2e686d6a51f497c48e528d8c5a1e3a945c3931775240e4008902a5130cfc17f528786ba09da942c19b033a0da2941c20704894a064258911111d49fe1a7826e9057200440980f2902b245c41548039006205293ec1a9070208fa435c91710d549ee1dd83bd0ae549e62338572a4e7137429442d385a649ca93bc681045149d61519273840e0e041b4527182be16240b8526f85360bfa472c60b07b91b7e42086dd9222212a06bc6dd0baa1b7a06ac0d5001e035a431c80510c51fce3f988e50b9149b64828928a4d7098c494885f920a217a42dc92310b549a62718518922b245c48a4835924620d2933c92b107b238441e492192462482932c34d0629498e1c08240a4c32444472525f900620c292ec15f013e05cc92dc0f324b320ac48b8810897b027c0508c56896b12d46dd84ad1ba912d625a84bd1b41495e33b83630ae5) (ReplayFast.packedGroup 6 0x7cca1cc0e522e919163229431807a5092897c05b225e44b2a17c70307d64ea42de51978a46465aa06d12d00b244cc897d355225d4eee178935ca69b32fc0988c96a52f15842dd46478c4e1ec49f74645a52e01a492e9185081a464a2dec6470b7a191292bc51311c9460e03483f6a1371e9492b509780d2497204ac44101290c761ae831ca123019484d925d232207cc84890970922426284bd097212b03948b95091a13607849a1806500120514175909524ba00dc8c8918326ba50848485183a81a425a84ac065213649749a18037007a464484a81f32305425684b84012129460e07280df2041426e9a18037007a008c0048065232205141759183269a50bc84d90971fe2425430b93bb111e224436e88ed27824f5c848870303b2424aa17d34d232201949a1803d006e00240a282eb23065034248935d2843039406f902103b2407aa06c0df20494d3603283f6a30f4d349eb518387ee461c8c5840d230550069eb85ef006623b444883c6a31b19049eb85eb230611e48c653fd8c2e0faa9f5c05928014f7630c81c0a7af17bc320535da6ba4ede9db93c0a777114499e53a38f821ca43df5187880e10048c3539ba86242648ba916f26ab188c128885190a24d729a7c5ed0f56191a99fc60707b54ccea1a862304a22142986d2930f194bd6948933ea5b7189496d489da312101c8c94851913a21440e05297a31210048c252778c6e0fea92ec62907f51f4630287d08a1f49ec28752578c324e6a491c37324b9245e01f9420922318649a7490f8c324ff2482c619281923fe30d93ba91eb01ac97a48e980d64c32424c06b109123863e3925691bf0dd493b48d5876e50ba44bc071112d1ba637493dc91a70edc9d148d180c24f5a30fc3b10c3d233e03093ea919b1e749aa450d831e1432465c7c3266505c60af817082f305840bc417f82c205fa0d0c18f034106960c781a482e7057c0b9417582be05d20b6c15f02d905be0af816e87930ebc1e4418182c206020bec16102f905ee0b0817a837b06440de43ed87620fb20e0c191038106fe0c881be911b0a1494b43ef87620fba41fc88d107d20ce4468832904f22344134817911a205a440c8e111011fc647087f09193238446f48b391c222ca454c8e11151209647088248ff323543fc489b91aa226a453c905114d228648288a090272414409480b921e202a436c90f10d921fe48b887e9033245c40c4807922e201a404c9171011229648b88a49107248c44140fb924603ea043c923010d21d6491887486f323fc1bc40039222000a335c8f50cd5172647485c88aab234c2aa4889919a1552442c8cf0aa9220e4648554910323442aa487f919615521bcc88906f10d264428348903b22041a4481b91060d2240cc87f069103ee40c80fa9017207407d4807903603ea043c807010d1fc6405808680071fc400147f98ff2000aa1bc5dd0d6950d6311806109220faaa19c62f07e94f0603093c086370ee418d42e987720ba29c6c19727194d9e3e29366834717d40d1535d80c24d72991c3bb26451f663e187d8a65716a4995530b832e4c2a980c3b726014c861db9320820f05a408347358f8a1cd2108c19b042111161dd8444836f065c0db43d9876e0f621efc3b707bd19de3e386768faf1f0c3eb47d58f861f523e9c7c30fa50fee1dc83fa855f067415744ef877a13ba0c4c16703111f6e3e187da87b70edc1ed43d7876e0f5a9fac63327e9023e0cd808ea58701d496152f9876e4be2a18c05b00c24242a17c47107b550b61ae8357062950ae271853aa8531b8c36b540b80ca4fc2124c5390c660c249c941c38c320644a0581c28487090c1a78248a84f18cc975542580d2020aa11c06925d5508608c941f802e02aaa0ec069279718bc97553098cda1aca425c61710964c249c844798c0e11e293ac39b24e920c6418834911c2221244bc0fd2839222e0c180ce90a3222c428484b83220ec4425889703864f2c1f6541d86220512a0dc039268550661808368a82f018c0415415800e034a9a7c19104a61bbc9a75413a69a1902a08c7290f2d503e3b987baa81b1e94310940ba69a190a98cc065263150269d48640a80f10d497548b9922e22e2287d3390ae6041427745098a1e14221e3c3af078d50160c881c2a7bf064430c93de811f19c404753ed87060da29ddc19127da09749dd41cf80e2066418881cea80700fc08c53a783224e9a461c5250aaa230c48788cca80318649de53ff8bde184c3778640a7fb1c0432253bfa77e22e29fdc5ed0f4e4e429fcc66f0ae54fde03a92c4a7ab17ac37c86408a6f14dc9ea53f5877201cc29c83fa9227164428c48f9922623e2406c91110194f7610f85f308aa4f729f9c18302814fc601e808290fb248c43e8348a77b06449de53ef8e521e329f6c61b093a0faa9f5c2f127810fe61dc862908420fe228fc7870631146e28d85590a3d4fa601c8082a7cf0df411f43dd876e0f729f2c5690ac614ea432c86510954f8e1a7826ca7c300dc04153df85e2070a23cc3b7008611e2310c1910c414f76334868ca7b7060c06853d98bb2176c01053d787620be430f93c1276f4edc44d447988f60f6a235c47908d615ca9eac5310ae54f4e12580d2a67700fc05648e7830e0342047c267045e023c108430f8e5a0da2185c30b061e0da2449c91311ce17223e8c6b30d6e)) (q (ReplayFast.packedGroup 6 0x54261db83bb08fd541e2bc94c4aa0b1a7c34985e6aa07175c2e5876caa0310d42168629258d53fe3528486a9fb15f4a7d4817902e238a116c5690ac614fa113c22d0682089aa7bc28d29ed53ee1b9809f02e5482e9058fd5080a48829e8c70b27a153e610e82d0a9ef071413849198b021d143e7891929eb137427f54f38bba1dbaa78c60d036d53be33087be84eb154c22484fc84e309d41ab8270a9db19e495a54eb8d4a11faa74c4dd1105539e0e28318a9cb0714a16826ea9c71b4413154e1914e20eaa6fc58f256949ae368926b0fbd53763a282cca9b70dfc95a54d98ab214fa0c0c5ab07261df40c054d7a7ea49dc18a54d5872a0da2431c26310c61292a69c7d7256a51ae302946b0d6d060609887df24ce0602a67d4cf04c5534640c887705f5533e41e8860a99b0714137427d840a09f411454cb8d0e16143e754c9868e085416554c78cc20802a62c43908b9530e3ac87d6a9831fe42e454bf8d461a5c2f354bd8cda1814359549f870a527aa5dc3e10a7552e62b18484a96f181c1ee54b58ad21212a59c43908ad52c60dc82fca95f0bfca56c8791071527e2c7949ea957182c1ed54a9906622f2a53c1a905c15296271853ca9470d5417154a188721292a4fc6a72569527696f84a4a2db18b48b6536f8efa0a6c9b7549b87220e4c5cb54998c5a1e32a4bc63307e95236a46849ea92b1ddc3be8df2a927042c0b8529da53a0b32a48c3570481523e2a8845ca91b22c43ef548b8d0e2deaa44c8bb09f54dbe9b787dea90f0e5c1395485825a0bfa15dc2bb10f9520e14d887ca9030aec115547f86da15fc052811302e951f6a3d817490c7218c45a547b914e20baa3cc633284551de2228572a6632054410513d84161aca84bc1c504d93ebe05180c104f605fc9988f9b902620ea028c0511f5e018402f8f9a9f5f01447d7805d1f3d0146028805300aa44f2210c421212d51d631181c0a7db1db43b382a327d9140e44188b70a0551ce3cc85bca32f01b48cb547180de4f2a896c4f9225951be4008884a8db21f443482cca8d717743b6546990fa214c114545b8c1e516a0a3c70f028d519e1b494658e5a0abaa31c70127ad5186307804907bd42463719090a8bf17742e6876ca8bb17c430986ef277600b2a2dc04907b9516695183c4a8af118c2b9527988e649e2a2ac41911a951462f79450a813184c376848f28114f6e03593daa8a7180421188d4a4af011c92b48d580862352a28c3c7078a513e2bf84dd289b1174a25c8a711094e9e30e93a6a88b0b04a22544980e649b2a23c5fb078950fe314943ea88b17e40d24677887e19daa21c2a3062d51060359332911701ac445543f883a0ba2a0ad415010550e638184070c8150d620086f6a81350241f5402d805a086c9a2542f80660afc0d2542180ba0bc4a02540d8e0218fa9efc8bb11114f4e2ab853ea777210c4768640a767018431193a6a75700ec041539b8bf64d1495683c6a7270d5c12243f980d20fe2244c87705fd120e241855b09112146311806104a6123c42853338c46018436e93d30381465e13591938c624b5a89ad1972269462e30b88ed11d622449a3933d09620faa322c7490bcd015e84c805703c2015c0ee8644a2ef0e541d5481b90ae206a322d18b0c8a4ccc02d919109220ffc8bb9192a6bb0a8c16f518ba31646229aac20f0bcd4cce0ec8056a58b144c1ef5193a2ea4b148c9530d8c2e17bc9d552c58c2e50ba8c6c5d50d65462e02b80672589461e1bd8770a30318b4986517f8ebe14528bec515023d45e6227933ca2ef464c3d69180a2e716cc0c6516f97d204a46a8516da5261e5a8b5c58f0fa544de0329384a26718bc96340578c8a0ffc02b842103e645bc8c8909922ea1bdc8c4405780ae464a897c58b0a2d1bde02c933280af42648c8864500ae0ffc37b91330c8a0ffc8c89175225e4faa37bc3ff08361bdc8b75133a2da12449cd46f78c3245d48c293eb0e06461a02bd19321321bdc322919122de07bc89b918100ae0ffc1789133230944de0f783ff0836460402b93df225f213c44d943523111bde84c91350c8a44dc2159137225e19148c9916f00fe02041ff9191113a4624248943526ba4d1c17588eb028a005c9d991950bd61bdc3205137a25e07bc322807f01020ffc20d91812322464c8b780590c3246142f7913305d60c940a28643002e03f4476913721c62244019933ca26f111c22780af04724652899c5ef0f5a070a897d19101be409a322d099232219140ec9438a12b17b43d58642a1231eb42de46458c8a4262812c39511a30eac1a683128c8b234432290912322409484a512d8bee0f1a84ac1f5212a1244897912d01ca45aa896c05b26aa4eec8b85095a12e4252812c1f311a134e68128bd3025234e2812c12d02562eea47fc12d07d9234684c91830c8a42448c8902511a212448c448d1a25a015c0fc80e522ee45cc8b5861711fe4d74a1a88d122f20bac9a3917d11d618b49c9917b0bda1bfc320512da2661244a065025a3061914848919103de44b402b91370922462c8b6917f0c324f7c36e88eb01be12e48c69024a26f07bc3229191226e00dc041800f052202aa89bc0df284240949dd9022a25b07bc8c89133226e44b48988491286a4d749a388eb064a1bfc2de543d807a50ee30083da913b1864311918a8c8b42648c88645113a) (q (ReplayFast.packedGroup 6 0x4d7a309cf6502d602b40558447042608f476085fb2b0112662119534892b3c0401384950c26077c72b8151000a558c01f84989caf03847324613800a0574ab14495892a3d940138e6d000a548c0708e5e892b00140138f6503721254309952301c239ca309c71325b51256002956300861254aa581b900823d9401385fd00ee184c216866d0e121894aa78e569cdb1c2496d461383720014a9180e11cda39c44288e78892b009c03b8f650c2606e424a80ed1ea5395e35980a90d69184e0138ee10c26077c0a88f1a8f6b17eca174613800a558c01f8e98892b18a40029563008217f40b485670ada059c389841d2626199c0fb87b5066604fc29f40279eca559c01383ff08f255247b04305832e01040104027804e3d8206cc47b26d1009e01380d92ace125430983051d160ee4abd80431e5d0c16ab380d9092a0ee472b957b008600fc0208ef51e6e1bbc1824e57aace036401384950c263d940b4816b1d4e4c1474991911eb23bf476e85f11cad3a9e9508ef501c239a2749c60728a9184e7b2959f000a4da224ac02701b2559c7b28495000a01bc78888991df91256309802701b21254745ce931d164a8444c4e8b9eca0d8c1ac8e8a9d273d941b183591dfa3a2ea90958e892b184c2f780272ace01dc24a8efd1cb201040fd4e599e223d9224ad2a101c2397c24a8e5780a62442309c0d90772559cabd80410c2601d403b836306b24a8413992c3065e0802309c0752a4e184a44cc0e11ce1184e73980e11e01126674580e11cad12562b885670abe15b4aac430582ce3b1c74985f11e6e184c32088ed10864cdc0a58f15060a3a9a0aec16726c9009e013800501da038c9724027804e559c0ae8f6502d603b40558ec9255a3c220aed3692acd009e06c83b92ace01dc7b2816b004600ac01480272af6057423d80b3047a3b2a0aecec71d26182411e81b705ae07fa06cd567092a057406c8023005603b4ad08f6481b33d940b580d901da02b478880ab1132084c11e88950932464244cc4472b32567a286c23d015503667b28005007e1434058844701b22244acc80ed2b3d1436020803f000a084c06c88430a1a0384aa140d981b205a40b3889901c23be430b83ed0a424a840a08e570296396277cd2a11cd903660b5816700aa014c02780d882bb057477c4f09888e11d423d8efd267a3bd2764cf65042608f42868ec082bb01547b2816b2b3a3d940b5815d015a3c44055844708f63bf4109823d1dea4cf4760889509331ff4286415d8c2e025c0ae8043008254cc77a8ec1093202c4109850d1082211c9a392f707d60fb41e284390b4212c4a28449980863bd4a9986171eca111c23a83c51dfa223c8c5934727ae12e41f54495aace01dc7b284991df23c2402a8ec900461252764cf0902d602b478880ab08f655bc77e842f0d5255b224ac617012e3d940ae8043008254cc77a8ec128123bf423a80b1042614344208847268e4bdc24a44999eca15c42b3855f0ada03840768ec909324bfc7ac959b1e21126630b8f650dde1264acf93690162008c021804104263b1c2f8951e8933185c02a809702ba00ac9ff88ed11d622449a3849587d60fb424c849528a13b267b28f4b1e7e11d4788957f0162008c0208f2904263b249ff92fd0a1956869b4959f88ea11ec796559d804600ac0148ef51d8211ec11e80b2ab37001495048ff8dba4d1c47f93c0ab3317bc1e2559784961b82acac5cb27a1564e20c9534ab231064ac6558f8cda18bc38586daab1b11bc97c558b847211d4058556d8dda35fa788c47526d13b460b4816b0bbe17840104e638ace04942b6854506b20d8c1368efd1cc63be47688f091e2255b412e8523197d562601c811aab0f0f8421855858dbe4d12ac1c0352b03511c44a87fd268955fe021847126d155f61b1835102d602b40588041048155ee0b4816b033201d40105579806e02b2abbc235015555d62d5817eaae717ac32055719dfa3d649d38edcaadf3bf42478ef8aadb124c2488f4aaad7059c0c65569889a220aab3ce432ace3c040738e18aacf3c04ab180631c8603747395565973e03145f455639c863c0406e92a11ce555867978f6108063d0aaafc49d13c954c6303803d084a54c2aaec0a114d524660888918aab7106ca3853cd8cda4f32a91c36306b2548aaa7c3510abe199caa781f6aab34a8497f55579e5e103c7a955558e921f5aa91c26f2a45554e1a883590755554619a811caa9f1edc3eb550b808a542aaa6ce192a973cbc2028f42aa931044797554781b639caaa2c62f0dad54f6303953caa874a8472e55418bba1aeaa9fc0470ee154f623793d0aa7701541f6553982d2011408d55378cda4d42a9ac6072a6154ce2f785f11dea0124760553188de0f6aa97c7570fad4f660b4816b27b154b62ea86baaa572bbc0508c3c9db31c3c26940d99cda036476c552982163a62a93c16b02ce036613580d891fb23f497b83c4860b0c149cc552580a64e9aa91c16b02ce0362a90d2a104d9547e9dd850c927b26e4050893caa3b04ac0bd42f7840a08a4a3488531242216c3ef82f704c1232e2c983831195546e0528172aa331a5435085e6aa2f0ef41dc853caa0f12b42bc80a502e651eca8355158c0e181428a46738f8e19cc2b955138afa524aa88c13502760082a87c59f02be15f443f550d89c6145aa85c2dd29e1) (ReplayFast.packedGroup 6 0x57c615282e085cf0d7417355ef90ae20eaa67c6c3299d57b65c69523182957ae390866309a157a61c195c8abcf2e3479b8bf48d231a9c76e468f812e05b22dfc6910b7e1a3aaf2c09f02be5794111819f05be0b9414c875f10fa37944148f36abcb057c429885910fa497c14c8f3705c61d7c6f255e38c5a1e5aaf0c7730d7e1f7aaefc293035257763548242abb712e46e955d78972575aaecc4b11b9d575ea6480c310553b26260857f1d9157569e28ec0aba749ec3fb55d1833e0b82ae7cc791e6e3782ae6c4e30ce5572e25c80f2ab931a943ec55c78d520902ae2cb751d8236daae1c6650f8157062ac8569090d56fe330871cab7b067c17255bb824a0c5aadcc557297156de1aa82deab6b1f1c1058368836b0e040da875d05c12fae5f59574aa4716aca9155b395c20304586482b905620eaad8c80310b156beab783e30aa614baad6cc1528722c32ad3d5a7186955be25983e30941530614c887c8d970d1c12c82fc8c3b0e3c0bf448d819a55ba0ddc0c50712081413d837502be162404f8923287220a4417885b10fa204c42b825f04c60a7c15080ef0452088c30e81bb0d9612343428029010e5302ad5c06d01a556a642b882eab4f50e459855a5961a3b0465a55a3a3721f2c8dd554faa9e20daad0c76705c5567e42d8828ab3b16a499654cb8b22532aa53c5850d0e529aac7c66d048154e617182e12a720da2ac1c12d02ad560601f811aaaf7025c76a557384060da29aac35d069e0d8c9aa557186ba0d3c170556f81960082153c2a70e6955b61528020aac34cac1c794ceaaaf555c4145559816e03baaabc83502fd553e40a9438aa97537c002803d258e10caaa4c04308694d56942935506d1550e6a980c5193554d63318724aa67197c3915527876e0ee42155523818205faa90c13102f1547e5b28ec11b4d547666d80c11809546e47d8844aa0f0da4942820b0bcd2fae5f58cc101862e825f5c0c1018a2faaa7fc60729bf10d42158069258d0b4e1038381004a0b4c11f54cb879611faa64c0c30b5205faa53c0a3292712c4a62542f8d0e50baa3ac0a301e551461058676a88f0e741b4543d826216940be54398b1253eaa1ac7810f0a179aa17c0a30451504e255807701ed5026084829905c54fce32f87bea7bb06a410053c78da61b542f34faf871e3eba8c5c40123154a062ca92809dfb0e5c77e53bd8c3255ca13ac54b04e94e6e1b99506a71b0db4a64535f8c2e50e2986c40326193ca61448f28913317b444c46f78bf21bda48cc37112314d6e2d2951ca6831654a7f533d86de524a99bc381294d4cd603593f2a62700d49cd530580b24ef2405c163101503ee0b180fa900f058c40347f182ca1fc2043c165010d20260b28808a5fb0dcc93f4edd87063b7276ac3771da94b9601a9446a25b0184a3a4033806644b296dc3752995187e02f861ea3fb4d6c3ce87a523f911de30484769cf3182c73c52c586fe537a956c427287949de03a9276a51701249c652818f8611bc2319335256949fe2c3951aa12f4be423c823e9eb31604086837702e13d4e0e293869e971e043c295189e7f163426685ba9e6f160ca7d4ec18b0e3b02796c75f0a313ca60e486d525353c567228e430ae514a6294817c9e2305fc7cd80f49e131694095817c9e030a044914efd851e3be693f83aa9deb0e349454ee98736425a770c4390afe155276ec7590fa93b562c481729d9713040794ec981e6203c4088835114a523c0bf4ec780da4dca358c6b10fb13b0605081729d4f1afc3904477808208f40db446988d211dc2b94e938b524b840bd4e8b80a64f7273cc047258939a6095812d1791398e86687a7218d0c160b4816b0609397633695449cb318149e348998c2a1e7432146f7858e069236dc00525d5184ea0981c08a1b261c0618a4481b30bc40e1405788de1aca012c0251c320364ab1816726ca0364ab18e5d1eca143402b83ff26d211ec309816b0156084c2238f111132057436d40d980fe015eab38e5d1eca159c2b6816b1e2202ac2868479042603649ec804d00d2019c03180650a7a015c37b95610c4a189c72c8e631d5d1bde0b580ab04264da42238f650a1a184c0ae86f681b33d9472e84791cd20364041415d8bf6560a06cce5d26d23d940b580ab0d3a084c286815d1e220134034806700c6558406c8e590c2539a60fa95529cbf18b43704e5d800a00dcab146f79e523cb476a86f71cd1184e7608ef5006a184a72cce5d1eca05ac055823d1cb139762b885670abe15b47748f371eb23d2ca1a92fe9cb31b6c44c849510821b749d3957101ca397a44ccf2d01ca39a236dd19101ca397224ac0350bf64d120aec16b0156009e35480ac804b559c01283ff1eca11e4aab8f65092a3c42012c495004a3964ab34025804a3c0401380ed1e7d03661b183592681009eab3802702ba226478040279e0201bc44c4025804e00947218f65092a009c014802b0db6036476346db9eca1254286c16b0a19009e24a8f652ace3c4401395671e021b6c44c81671ce701b49b246db86c60d640b3826f01aa2262013d5671e023d9401385fd0cda1c2473986b30d6a11d411e8e791eca11d431287090cda1b6c1258e8b04d6226607688989d173d9423a844700aa03b476e959f28ea4a04a234e7981da4642739cf652ace12540b580ad1ce31ac40554e57802a)))) (q (q (ReplayFast.packedGroup 6 0x63c17683830fae15d43ea86792b92595c1c895b3106e0bbcaf655b3acae314c05088a52926317aad6c18f05da0e0c3eb85750faa19e4ae488cb2cae305465a809f17d620bc4539493198140b60dc831485db0bb48168684aa3f0a7c5ad54c19bfa1f9c6fd42eda9820bb25d0c06b027d0bb6a8f837b02be063cb2b82ed18fa59bc1b9827b040a56cc14c95ad17424b5663e820525a956b61b9882910a605b4ad68222ab670dcc17082e3033e0424ad942edaa3e0dec0af818f06ee0bb404f827b040a50e4414882f10ae088c0cf82e105320e4443e42edacae0bb2a60d51f06f6063cb2b902d2cee530415182e105c6067c08495cf18fa59bc1b995bcab9f59dc1bb9271105e215cb3c809f040a088aa60d6572a3e40b4b3b837b031e573c10294c11ad60e2404f837302be5794084816d105220bc43e88570532574411154c1840a027c1b996572cee057ca1c8829105e215c11188df033e359c17083892981573eb2b902d2cf518ae31592d6988b01dc03e81fd0cca3112adec2052b6759cc0b655ad821256f2132c38910b6099462f551fa05a588aa71c5b103110bbe1cc82eea5ab0e2443e50058cbe1f025c6cc7d05db1f8463d429f87220314a71418f853e1d64176818f16ea401427ac7e716e5063e14f82ed07321d8c3ac837b0e6e595c15892d5031e13d41778b8d013e0dcc102827b105220bc416885b1026215c45d80f301de08a4111802900fa17d40d2884725ee56b4a8e951f1bc154762c1951cab5b113c972551f87221b0c131551d821a141227acc7b05de13d20c7c37b2cae0ac405b80bf018a02ec601827b040a063c6e0cdcf0fce37420c7c09f06e60e64ae48beb105e20b442b8823117608a411186790bea4ad42ab8575031204946e0818f021a055427f807b076a138448652d5853e0bb41cc875906f6336c177963e9bdb164423f4d8d898a03da5d0c2a31ad52ab6416882302a90a7e816829f0d0b59f45bb429facae2e84816967725aa081404f829f1bf60e44361868504c6216caed4685853e580c5d0429f831a0e645d0902d25aa027c1b9820502be595cb3b837b0e6e0ac42c49439264a20a4417882d0ebe216c42b88bb11be08a41118aaf155a3784b238685033e0e44a7a887d1bda0a6416f829f04be58940dc807700fa07f43328d8c853f16c405b80bf0176062409e80b52c42008c14f890d921a069296ad6572cf540ee3f08b7492370dd496d891b285d40b614b902ca06b1f846e8502f8b6204f40c4502d831a0e6496a50198c661e3a802c39906f60bba601c0c518bd2e860c6839906f61cdcb2b82ef2b591126362956085db11245d087630eb20decb2b839105da300c7639523106e20545c64ec796e62f163f38b74971b3cdcae787e71bc50bb6ae482ed05df0a5c1d542ed8722081413d82ed15c256cc5a79523014620ec409885f01e603bc12f84bb00ee06e414b81ff0cc62d02176c39501620e44102827b02be0dcc04f8b8d05de2fac414885b04be59945e282ed10f92fae1b98f372a3d0bbe0af8391018254745e295e70eee20a443e829705da0bbc8169049039e40625d0c4490ec633245868f37105220d45d0839317d52e361d1903888931d64b2b8c7b089213d63f38c788893595c57c837b2b9202c4b2b837b2b92314c050876318d2160c60a8b8d071e03040af875918f61d442d59523106e20ec41c883d102a204c43c892b1d8258ec19f8109052e0eac1aa839505be30d4a3087770fbe3b1c12980f32076112427a4ec798f630d43bb80a105fa1eb4802902f1d8e075c83e502f814240bc81a8663188940168028ff32cff18d43c755db901e576c079567d8fc62dcab3dcc7d2cf31f8c63c567784fe09ec63c56758cc21c92b39d5a9044556b666e8b0d182a3364ad6858906ee1a047fac8331fe9588eb118cdcace3027cb12566f98fa027c5bb566d82be20c2b35c56b0aba145ab34c82f10ae089ab33c8290722599641a9522acc722e427f45298b4a14a2b30c2072cbf0a14120565da4b203da998d33102b5596e2c1810d02e113d627a887eacb3018c033826cacaf0e04b2ac2912ca70cd4b065491a9220eaab28ccc9161a3344b27c10d29e959361cb82870755592e2ec85df0dad5926006801f0235584e3ac8edd0cf21c1c22e863b0aa2584c3dd564796e604346f0564587320eaab21cd670fce35a2602c7e719b5300e60187e718095906353871cac7f1f9c66c563d96e61b0c586563b814205bab1cc3771d8142968528838ac6f0ddc938502f81420f04817474d8c921efa153c4e90efe1d34153563589ba14a2b19c4031f9958c619a83aaac5f0a8c189562d8fc2336ab15c83900fa429641181589feb247c3e74027804e08fa7c4cf891fea03a48524f819f123e0406f8fb8ac53019409f5627800e033ab12ced524b203bab11c7e319b158863f18d66ac3f1b446e7561d898a03d2b0dc62f0a8158660328144ac2f00dc11f5615862a584e3b987deac2322e4410560f852258361d583990319582e8208fbb01b6429ab04c20103f2019c9b95193840207e40339192ac0f072c18a560590ea207aaddd5bb02a909963688264ac0703146e956018f0e04f418b55ff82520bfaafec07700fa07ec3318d90abf716ac99655f9818a57de25980f484cb0314132468f82121a3aafac20b048157ce06185a91e21) (ReplayFast.packedGroup 6 0xc840858829105a21d443682cd05921cdc0cf96790cc21eec0fc838d0ee652c20c7c04f184e30d463d832321e9061ea42804f0432061c676839905160eac1a7804f164250e441788a7102620a4490809f2d7a0e343308d110b4e529c68282ed009e09cc39180b70956132c078807d19f1061e10c94852c422cc4b3e86612b66063c145839907560d3c5ad85a706a60c841c6829b12ba25841ba81671dfa21a445182cd0596529c088819f169e2d940fc85910372072417e8879124e1f7c35f82730e3a1c8c0c3951908ca5762b10c219290a5b24b7383212c415b9e19094390516354c2d3810b0cc220a4490809f2dce3fd433c96e902460d0c17656e9813e3fd4a1c882d10da0dd4b34821d059d5b9e33095b2acd350e4416886d105e204c04f83752cd23fd416794138cf2067c3929413040159a61609668ad930864a42828b2dce50e492f809f02be0dd4027810b2dae0a046b3829b071a5b2410a8348adcf0a2ca1c882d10da20bc42b809f009e19840858e8d2dae5206a4094f986ea53e47fa5481868e0dd43e594809dfb0e3443a892105fa1f7c0dc86bf1df93a36a1c882d10da0dd408595b3059908660278e8d05160864b58c321064e35a2a42c04f065e52140dd9485063e0cec19790f52b9e0e44102903b2ce70dd40af9439105221f414d87e11ad15216145831f06760cbc10c90f5809e2be461a8c2718f60dbcb69810b05361d04b5f4219809e0864746c7e11a55086610c903a9bdf042c1664219a87220b4436882f114e20a443a809f02be0dd40b3804f0fc235a4b39829b10fa042ca6e96c9059a085410c8e8d1bc61cdc6e894a7025e16446f785b109c615cc87a904308d2145287ac91708da43d26f7cdef2d625212746ce35122e3a32b72c7370f755b8e155874b26cd5b867a587be9be31dcc6f896df8b461f7ab6ec60304855b6e085816cac070e3cb0156d9842a5b5e81c891721d5537608994dcadab17fc3b756d38b124cf2b68c75b0f815b3e1b78583022605c2b66c039023150f61c5943cad97172c3b456c986e25b24a1c5669813e50e43e59668ad93042cb63c82d10da0b22a56c1310b4a0bfca56817cad8b0a3c97156c390da20e2508c20506ea50e41c4966c837734b45088a15164233b46458c2703763442b60c20310f95afe95382cc923b247492f933cad7b013c3f18d28ad771d6c2f34ff58b120ddc7fa8ed4ad73107c29e56b78032002c05656b5877a0edc28a56b3808200fc16f56b18eee1df46f756af95f2596c63456ad8cda18c436b4fbd9f721bfc7de56aba6ca01bc031842ead53001408d56a785c6011417056a584da09ccb259350ad4713546ce903eabb313942b94d9d9b3a57646da5647801e001405752af872e4aba95cc01b001a02aa83ed64725721f9c83e56a18b560e4c0be5575872655d295cd26b2571045e1ea811725995a7e9cc8082ad3b1f2c1155685a7324d0a027d6850516013ab4dd32529815a1619a9684ad33138cb4bc3cb25991e4e31a8792ad2b01c413856938caa1f02b48d1b922e2088481c4e7384e639cc137568f80c64d92b46c6090d695a2e3be87dea7871f1c9e1426984d24e1ab44c59107961452b43c0c3097220acace41398baa1ad2099c13902660082b42c04f2d070dec9715681827a31c283ec09f16e5413e82790550f5641f2827c79f0f3a413ab3dc0e520dd59ce1c68d68accb2dd43bb8b30ac8f31ec04f8b74ac7f0e0ca6153038b224c0a7c4d37b15f202846294f819f023e2406d80e3207d4dee04f937aac6b58b46b4404f866a013ab16c7e11ad558963bc9484ac2713ac2b95603906a216c0bc825f024a06e418956018cca020aaf6c8392bcf208c0ab55e581463b2aaedc39d2c01574663e827b19b9573eb168cdcab7b0b7c30682e2ab671cdc3e055ad8722031436885a7096210e443154478546511aacac205089154e63d190b0a8eb12c4a3a54cf98f249ae3f38c7aa0a31694b1a4ec987220304a6795229b9f0a7c6e74beb91da18fa4f7c6610f8124362d3926a82a720e44118152920324ac3ef480d878213ec2a98456901707e4100806725ad0f0e38e82ed8d7e1f7c0c7c7730f7d04be3f08db6819320d405fc393299102ee7cd80ee809f013c176818f07061f5c2ca8b4f025e2dcc260965715f2028c05885750faa19e44658b65161a09ec3e183910d8603245708399101a0a6405d9051209619b4aca86d88177595c57c80a30fce2dd413d88cb16ca0e4436184c112be256c15889ef101e214c451890101e603dc113845d08b6584c05f80bb00f6053c0a885530786249c405890c93df595c57c820504f627ae42d951e915322a422e480d85c254e40d886710d6d04be14b82ed07065832027d6572b5a013cb3b82ed0706063c46587d50fae19e42ba859517d631e462980a10982595c4658c6907221b0c3f38c7b021a58ec414882f1242229c48196128193030476440858cf21a0c3ed85951969013eb2b8c152b5a3364140809f06e627bc4f582ed0706063c15888cb0faa1f5c66486790aea165479b8cb5105220bc260881310ae229c780845d01ee116c11482272926154c042804f00520f0c1a3819f05ca0b8408482a319360694420880d0006032409780faab5b0bb41c1818f11961f54ae486792b5a56cc5f5c373013e09ec1028beb2b5356a411455b3ab5a)) (q (ReplayFast.packedGroup 6 0x896b1e8b0d07222dcc1bf822b040a51a406b8f20830b02140278003044a4dec2ca81670f860dfc1cc92850f921f643eb907d0d3218142ca963d16e62c844b081670f861d243ab94350bce2d9408e81cb02220c640c2813d0a1e11945ad80d709724462112c08516e62c34027800306fe08ac102827b16420db41128228845719e434187d9169d021604f8003009e021432982b91006326c66c828104560cec602422b8456322a401c653013e013c342833b1006217669488598fce34aa401c20506e60bdc3f3818f82be063c6b4468586fe5912329c391071a326a15cc2b90752194a17bc15f1ace063e085829b031d0ae613c837f009e34a46458ced0d860ae4102809f06e6057c11482f710b2151c92f94fa8ca7027c1b9804f0ca6326c14d837f0642042c0b6882d10da0b3439b87d70b2a1a12329c27910050216001837f07320cbc1d5809f009e021432983911915194e13c834506e60dfc1c88cd9021605b44178857045219e434187d91969021613c832f013e0dcc0af837f0732013c0428d2919161b0c10282b9045251a442988590532248442d925f04c253ec0dc85472c290ae633c86830fb23412042c399065e0dfc04f837302be059c3e19285009e200c66c810b02da20bc41682b91026215c43688bb04060d1c1b482ab0ca602dc81780850e6e2174166832719b502163eb80850aea16542c9822701620474b2882c12015217639b87571992160cb28465393e203cc07795e5098a01dc65a8ca90fb219e434c86ab044e179c0cf8653039607f2401c09f06e6057c02782052db60ae61bf8829105e21f442b8a110452088c33c82b90fb2536c342c0b10b26047480543c38572088a176c3930b560a2c1cb81c5065e0bb441e892b07560d341a783152bc209ba176c32f05160e4c2d5957502fa02dc092821984323ba2167c38b10ea20d417d8179037202dc13642bd81864d6a10cc35d1ea5000e001818c821f579c4164003800659bc5bb810f1bfa0af46b58219052e013c696832305360dbc0af8c7d0732042c0b68829105e20b443a881310da0b240cf82cf19ba1ddc1c682fd10fa06e4101821504da57f4aac42cf809e34b414d92d4857b043c6fe804f16ee59bc10c8297065e34b417695d102160c9cb6b4219a982043e5bb966f021e35ac0278d2d05360cec1b7815f18fa08646fd82970642042c0b696d7105220b4436838d056f0b24159c21510f908660278d2d18fa0a0410c8cdd051608ae190810b2dad0866027838918fa0814696829b06de057c085818f906205b2087cb772cde0cec0278d2d06de057c63e82ed19ba57441028391021e37ec14b810b2dae05b40c3c829105e21f442b8a10821f08140278d2d06de057c1cc86c3021e20a4b6d410f8722248442d887d04c20a640dc95db1be20c5204cc7732dbd000e0c380032076063ca1c882d10da027ca42804f05da4c9414b809919b6322c3a08327021653e4b6b4099a87220bc42b8813013e0dd4027827b11be198c04c8cf900fa57e46884099840a09eca1c882f10ae027c1ba804f02165b5c50883910431000e0c3818f06ea521402782ed04562c34590868504f6081414b83910006026408782c302a20afca8f885d10323c3475f8e11053b00eca78410f8cc20264ad9810e844b27ac429410f87221984102827b009e2c841ba951f10ba218442a886b122a206440188df059e153411087ce8133081413d804f16420dd415982b712362d3ca8f885d10c2215440182250cf24ca45a08b5b00fa57e203cc31503720982001c3910cc2081413d804f164225744af895b12c20dd48db8ef107863bf40878111053a0ae415e9171123646ec94594f1236200ec02085ef07923edc81c888f00f2026400143c3adae43ac04b937b0786568c7a587ba8787542cb70969085db0e64176422b830e063ca1c882f10ae204c04f8375290a013c1e182970cc2237c645810b171a08ac1a283431d1a50e44178857013e0dd4b7482c12d3908ae14b8375013e50e4417881310ae198446f810b07320eac1a695db19a220b4436882902be249c115887d042a56cc167422b8216168ca1c8833123e20b4411882f10ae20a4490809f06ea0d1c15982b704564b6c33c8cb50e3a1c9426586bf19521f7c03e87732b75249e0859439105a21b44178857013e52044934b8da87220bc42b809f06ea5b5cb348a11868e0acc11148df84f60814111941304510f0e0c3818f287220bc42b882910b6027cb11827b040a237c6e7418fa90a063c5c641bb838a50b40dd94e6831f0e640c78c1505db0a2c1d5834d069e3d4c0ddc1831dd1063e0278c2715f20dbc2c48399072259e414b866107560d34b6995db105220cc6388921123e56cc2d187cf0cf20f0a0c3d485030e06ec0c78af92cf2013c6138c3505360dbc14b86612da60c84085882d10da0b341648737033e58243dd418f831e06ee0c3804f03760bb40c3948514220dd464d8b312b4e09ec102809f105e215c46f82290446359c33c819f0cc20a5c8c9871c94230dd40c3948505362844586827b040a0c843428389052e3bc477ec81910ba547a508c29b05da061ca428a110642588c493c6611d190bb60c382ed19362cc410283912ce50bb614d81872b9e0e44102903b04330dd40af88312871061ea428187186a063c0278c2705362be41b7828b2da6) (q (ReplayFast.packedGroup 6 0x2a412149c3938633643608cc093871b0cb0f424980060df41488399009e09244b0cd2d0fc20eac19d8d2a90df000c42cc29106fa0bba17ec15f012e00fc0b68119105203fcab9887c856f042c938424980060a441cc837d07560cec124903b16ed0926001829106fa0bbc329839907560cec18f969b04920dbc0af8dfd1ad237442c4829b02164cf4414882f105a21f4453886d04060b3416487cb033e090411f86a9012e524c6db424986de194cae7962d02160a6c3f08249105221a4760816d059236e404b819f2bb9092643a89210536042c1b7815f0fc21ddc43e82fd0d9606e43ef8547267a20b4411886d0592067cafe815a810b1a943e94003809e09246138003010a21bc61a837f06422be414d828b072e0dbc4e389c3117a31ec3bb885918be169c3f38c792b923e2462996db087212c415b4859809e309c61a832115f2042c14d836f299e57247c480b12db64a9c42c486f85161a161bf82ee8a9b0edc1dd92b926810f0e00c800b01550bde2ca86848597132ca9a429d83f20a740ff4249810a0e5c001837f009e09244b0895d16420a2c45e82ef06da0eac5ba8b31063e0a6c76395c92cca3e240588b4f16b6169c258843905ee19e4349869f0786153416682cb021204440cf8b650b261f5c3a78461278e19340e4872303f61344a98841f2a1a1e4431c454d8e6e1d0c3eb859316c90f0e1c6886910de248443a88a70fbe0bf422e86bf03721534b60826e85ef5994590837f29b61f542c98b652a06047408893c9202d0ade1c68829105e248443a88130fbe0bf417f86bf03720174093827104de4e9c05b8203109a03c4043807b0fe909260c6809f06e6000c1bf8085009e0bdc14795c904920adc68288bd05de49fc2c38d2b19da20a44178777071a24844538d110b4e524c3ef86790d7e57ac09142b786fe5b1418f95c9051e027c1b996db105e20b4453886d05de0adc085809f06e60f0c1c689c8856f0a3c1bf82ef06e6027cae496db105a21b441788a710525b1418f810b013e0dcc0af83c313920a6c15b49c99a92354c48dc58729250f0e33c821d0faa1cdc168424980060dfc17b95c901620214b62828f013e0dcc1cb804f0786341445e82ef24fe161c6958ced105220bc3bb838d1242204c45390490f2216c468885a7292651d43ef8679016e12743ea8189049240f21e1c37f051e027c1b9804f2db60f0c1a2891a87870dfcb62831f051e027c1b9804f105a21b41e18347021621624adc67929b5216616690090e6e047440ec5930fad0f0e417885710520dcc0af881d078621f217bc373010a0e5c001837f009e0bdc42c827905020bbc1d58d291b6a359c45e831f24fe0a6c6fc882d021621b416687370e861f5c2c98de090b3000c04282f70162027c14596a285ef0e5c1bf809f06e6013c2ca87d70e6e216413c828105de0eac6948d67063e0e3417b810b271a4a9c0b6485986fe013c4ad8d29117a21624adc09f06e65b6c1bf85950fae1cdc3ec8679013e0dcc417882d10ae21b4114834705160e5c1d5831f1bdd249e1bf88bd872e0a2c40dc33b0755200e1bf87d68d0b1aac3aa87d28c8b16543ec87d70d321aac3224085810a0632177c395065e0eaa15ac7430599099636284a484c70d3418b42618eae1f4a12bc00501a5061e1ce902e830b0afc15a881b044502661b68186810b000c1bf839902ce1f0c027808515f2309c60a815f06de0e4404c82972b920eac7c48c5301620c7c19d832f1d8231ec61a882905361ddc43a887d05fa080c12c824d06d2411482487312519026663c80990d0a0cec93540998752305463c8af9009e309c1b7837f0216026461a829b064206147c485950fae1cdc166887124be1f9cb57875718f506160278c2706420a6c085967718f20e441b7815f02da20a4417882d04ca1f9c43e881310da06e412b8c7b059203bc0cf8c448133013c6138af907320dfc0858c790d8659dc1b7815f02ce1f0c3e482611f1216543ec87d704c602641018369055641f41bf85950fae2be40c28757117a20ccb5742639f12013c6138af906de1f2441488032d5d09860278c2715f20e640858c790d8659dc1b7815f02da20a404c926b02ce1f0c1cc837f04060da4155804f184e2be4085836f02da20b445d882f102659dc63c818518a6130460180f2830b0e641bf89c902ce1f0c94285950fb21f5c34c86ab0e6e1d5c2f3943518d2072c2c194f52d020c6204cc85b12420e4443e826304c20a6405b81b9205e0c5404c8c70810b000c1bf8399009e0214ae4937b016206145908b0d052e0db413d820507220eac719833b065e2cc4b32829b209251a433c94db0faa164c15cc7292a061e3a0c2c00306fe0214ae480b1009e0dcc0c2831f05720bbc64595a506760cbc416810b19b6326c436829b059a1cdc3a187d70b263322177c37326f60dfc027827b040a20744938d05021a49fc68d82ef105d249e027837f26f609ec102891b8216207246fc29b106249fa40ec37302da4024417811d05df215c2c994ed04510ae61d48184844b164c3b6418580060dfc1778085800602145b981850d0a0cec5e2418587520214586820504f6013c590836d00060614598829b064208949bd8b0d06fe013c2ca8b2116620a6c1c887c90fb21f5c39b82b910071d5c83e42b996422d9408e81111d1e51b2115c86d1039) (ReplayFast.packedGroup 6 0x3e0407080dd01ca3e0a7bfc0ed01d63dfaa97c07307f554b600780050155548e31b85e6aa3f03ac07280ed1efd546e02183daaa0f541c8e6550dac1653e6a7c8f8f01ce3ff281dd03b2a0e03b47c75507a07642f2a42d485295b3f24a568fdea9f303740708f84a9bb0d541a582e08203040408d54af832e52baa67c07d02b153062089208a88f059ca2349238afa248aa58d51b0d155216a429211080a48a2a57c19b048152b62018fcea90b102c2089202a90319e40125475a7ae4a8cacc546d843a086c83554699c8a039c70d45438c0a150c35d546581d63e12a16c60107b9504e3bc9168a8230e541cb92c2a70315f42bc857716954dee3bb8b2ea693173caa05341832e06640fe51b1832e46c2992c0a1159d4b6e1ed800b0bcd4b562e985e10d754a9e2e5952ca53b00f41ed527f8af615f42bc8b54a4e3545435d526b800e001406751e38702541a8dbc57b0afa15dc5b551b1833207da8c9c81525f945d690f923708163f4a87ac60707ad41f6051809f15b141b6035806d2c5d41162618d7ca07b4a14ab68368a07703840728fd2a06b175c2e58766a05f41041109174a05b46d47dd815121e5405eade95a09f1345147dd814b21e53c868588fc101b64132786d6cf278a50f277ec74b2d753bc62f185d10ed909862c982609bf7059c6fd818888c3164c23087d69d970a6c1b7810b2bf65b0c1644ec9825657b47844ec78e862722180c369060209b275fc12b2149322e1c58c8a9a5b0c940ac4d1b8c1a1da24f8cd1b13e234b268dc7411a353a3e85887a921993a369c090b09caf0cbc19a82ae9ba72d3c6e985e69c67018cb1380829c2318240db4dfb82060da26fccde1174137c686886f521a5040e18681029bdf00dc9b54257800e095a6f2c007000a03426f0c0170022033a6e9ce570036033a6e8c6ad0eaa1f52081c1031b9f1cc41574dc1871652b26dbc6f50f96478a638c5a7018a31c2570c593256906160af816115c105d6302876e8133057c04c818502e90b3e09482ce9b4f0284b2e8ec092530e344944d9d81823c426b5c3912a4535a696f82fc9acf16c49d24d1b8e7e346a6a9c38d0b5604a40a9c15302f935263c381409a230dfc329c3950ca5341614d89c899f30dfc1684c538552314a2fcc5f9268933b694e8c6899b71dfc66d4cdd8efe13a429d4cdb8f06546217dc24d05f5041e275810706c215ca66cc633269133463c287be999300ec9a14cc183961b8265ac4bb01ed32a608894f480f31f7c3b98078993757ec3bb8c8b907221e463d4c7d840a0db440c4c7b85360c84aff4c718da20bf2634c3710f9d317e2eb93ac98a70ccc7a94c458eee04a4a574c35ab6208a2613c3210599305632887be980b20dc41d881910be0a64816825e98074ce43b74bc583a608fa396c1ab0e592e36aea94c896ef0e14aaa4b75870a0da25b9c33306292d960d6824296b7168417e49c986de2724b674b4f8032004c06740d3802e00440694b3186420bfa4f8c7431bc925861c4948284570dbc0af822a90bb4a9c99e473386de042cb63933c8e5b02a411f44f586de5b3c95394dc89db1ccc27582ae86870aac18a42b789da1cd215ac7bf28221f02124d60103ed08963e282ad06d1063e00b8009015904be00b80ac80070634001837d04920e5c103804f02ce04bc5908b750fc22ddc3e18369031e13d2097c24900060df40b38397050a081c027812f0f86206c1b4818f10ba013c0018249025e0df40b38397040e1f0c1b4818f13d60a1440d836f044a3b044f895c4844b013c0018249025e27ac112418f850a0df41cb881b0d4e063a112c82d10da0a141be839710362d6cb588167040e1f0c1b48299031e19e434d86ad056a1a9c0cf823f044a370215ac36f02160b22112c82d10da20bc45396b106de0a6404b82250fae15d42c994930216369c15a8db6844b1cb4a3296a500124daa0c7d6610faa4ad40d6872d044904be1be8397050a013c4b0818f06fa2c845ad96b1056e20b4436882f114e0dbc142820702162d3cb1a829b0592067cb30823f0cf2025c097891b1b7104be2c49493025d0ade1b78ec1056e36e20c7c37d072e0a14027896106fa0a140c78343012e4a0c3548b3086870dbcb6d418f86fa0e5c142882d10da2cc440d86a92506598404b819f16b65ac41b7810b05920d1c1a1829b2c5a063a5adc37d050a0bba5a7d0351ba52cc6b4d8b2186fa22f2586c27f1d952846abf851693e31f9c6da49c384fe3b22494c5a32d151b2e36587de849309240c6486f832e06640fc46b18f0e1efa329c33107550b462c9952e80f30d1c14c807884930e64001837d0522092440d82d110b2013c6958ced0eee2c841be885d0d4e536c3ea85931a360474a81810d27924492168c00306fa0e641488249103621bc32982d1161a59945ad80c50da2169c3ef892910020bf43588b4e85fb10e425884a485a3000c1be829110de0e64124881b02ce27c41be96b106de0b4464d8cdb2b4a0a6c08587e7105a336443686a7059a1cdc3ea42d186de5ac43e1837d009e0bf435394db0faa15d42c98737023a540c085933d105a21b416682d105320a6c0cf95b506d2354caa1936d0dc20824368825721110bf61b78653009e035c6ce84d51386474c085964304fe446414d8db505fa028483649f1800627ae1be86b09393044cb5f49c78356))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4c476889106ca0d6c813826f0c5a391476b95990c5a391476b8edb00b6398403287c70f8a065c0c1936501a21b5c718801b278e11543048ee6a04f3b6c02d92f31cc139ee0ea81e503d23cec78186dd1cf6409c8198edb00b63982819d3eb00c239ba813c36106b6409a73dce7b20630d841ad81d503d2409e18a88489cf739ec0ea81e503d23cec78186dd0076409c9f58e7f05e6399a813ce6101ca3b7c20f93429cf70d841ad81d503d20c5400081e51e763c0c36e87c706ca409c136903120664fac12990291cf540ce3e38e6104aa40a47755031837e324c730841f01ca3b7a813c3b906c20d6c0ea81e9062a079479d8f030fa623b444886dd0f8e0d943e28197204e06fc47a826f0c5e51c4aad85e7083e3b5c3048edf22f23b9a814c62f0dc1409e125836106b607540f4831511e93cee0f28f3b1e05407e3768efb0c5e3c2a79dc1d503d223ac3e988509e6b03f48be4e458f8e1f140cb83b70c1e179a428c1ed1ec51f4e01d87c70ade1f141b385650aba065c3e983b910a2183c66c85e70c2218bc78e93d51c8a392e3d28f6c9c8b16f498f87031eea564c7ad48518f8e21447698f170c324ffc9eb8f230dc65512428c3b90f8e15bc3e283670aca15740cb885119b2179c308862f1c8a3ce479e87a5263d39162f793ff0c861e947bd489d9eea4ffc79a48518c12183442886191dce3bb437c934e90a34f5484a8f768fa71f1c3e988511e6639141258e4b1e763b5c44e93d70c5a50a279dcf3b28c63caa79dc7c500c244b4427889b26b21484a3187010b7a426c3cc94991e79392e79994631e2d39167998e4b1e2e39149eb4f338c2e186476d4e4b8f8e392c31690910db1392e72594631e79392e3d285bd1c8b1b8c06b489d9db63b5c77787a52c8121463e387c5032e0edc30785e70c2218b44288ed31dde4f543d28ee70b7a54c43818ede90a33d140308f1d27aa184c7b6870321351f4e7a28f690c2e4c7c37793ff0c8217ac3e987ad1e2d1f4e77188510c273d9ca988f548be33d1c79984051c39126e2f785ed1e75068631193050dbe1252018c70f00621334b3440319c8a591426680b10e16133c371941d034200c403193f10936184c832903720ba185c2f786410be223aa309c5eb0162126c81986190c8223ac83085f180c64ccc00380828937018c9f885f0892f08749a240318342133ca0e84cd01625004387870b0dc600c47fe85f1007a0f6c30584970bd241fc83290370f4e185c47993ea892f50742f8803d07b6182c97c85eb0936407c44e93eb092e40aa2f8d0610806416a24dc5eb283a08742f890310c324fac4268843092a126c82b45f18c2e100c82d849b807a0f6c305903320f24fac24bc7a711e500c626680b1099e12ac371849b0be2184c30c84970c823ffc476821d108600c2309c5f1206e40c410e8617277600c224dc4cd099e1b8c24d90371ffe40a424b92f90bde417224dc6e30bd6126c8188ff9092f016424b449b9ffa17ac371805b2066125e12886128343133ca0e84cd01625004387870b0dc64c8c0ea87d320c2409c30b80b1095617c432088ed11d622444219347006208747258fff00b64ff41f684970936068401a83c7289e4b920d0c06727e24172018cc3d15de30fc0d09345092a10e42c3836f006251f422c47d383aa4184201907520b600f41ed83d90c1607742c587d30f8241e43e587a71906505610e9026a8031c44820532380ce09aca0a4e45899a02c438890412cca1334058870f0e16133c25586bf0dc6391499196770162038430b805520ea40cc2f593bd0c2623ac13d9347187e50049ac5677899a1c3cb34c0b120e54c8e20590729c8b1334058870f099e59a4830862f27960fd40078005264641cc20885ad20b6391472183d907b61424b39c60b2a2959a6b3284cd01621c3c38584cf0dc659a2b37c8ab10664bf2b34c0e12cd24194a388ffeacd301dcb34947129f159a6070903120c63fe402985eb0c26092cb285665899a1c440589041099a02c403b94f904d659460c580d4a803168461e8aef0872161c17e815f115e2054452887f2a42116426e9400ac8b13340588f84ac870cdcb6256418bde100c9c8563d8c4a18c40fd43ef8c32190a02fc05f0a460fba309c6190c2558ee2d5839126561b4441e8900ac6b0434087965aab2b031caca54c38706163ca61562d82524cb419095ec834f17ec0d3562786be0d64189486580c2094c9d388650505588e3c3813ea6b3188c9ac48fd88aa00bc47e86e8ac43053c8af51f5a32247d4b0fc2c721f5585663586871b51582e2d694a4a9bb0deca6e83aaac03164428a41a7834e0f22affc0112d5152461be9490abfb0d5c1d555f9a42e1f2c90955eb9fc21f2c7f255e782de579695985b4abbb16349da85baabb30dfc3ea55d58aee166c9df94f4aa2b162c93453f9aa2a1acc3e393f8aba358dc9e2817cab9f4cf49e28f08ab8b0dfcae455bb8c520fd2ad9c0c7293911260638448ab631dd429655a7852a5902a90c5872c7537461c28dd0aa270e2ca9046f780621bda15bc36f2a250ab615682b6ab4b0d8c012867906a20912ad1c0292321212e030884aa9a7163ca69536f871a4dbaa6bc07329ad08960b48224ab433f242068fdeaae70dcc0b9556d86960c5aaacd1c11f7210148e355558c160f7aaa1c07127091876060861caa83) (ReplayFast.packedGroup 6 0x35c2308c35307550fb63f18a5882cb4edc9ac416383ce01461a9835b0755011602280d88093058c0b28e0703221fe2022c0491e620fb478e80510bde10443088045112223b432183ef1e660ff477740459e3a09642f78411279e13c402880450169184620885ef0c2a190c47586dd26c23b8a1f6c7ad1e39017e1dc8cd880933c7406c83ed00921eac7b540499e3a017c06c83ed00a2096407e8ee300921844309c5ed1ed51846205884b01b601ac73a43ed84b2144c1f640499e3a000431d81ff00be036412c8ee300a203f420580490ade15942ae856b0c22212c78a800f2aed184672287c30bd617b47298f77046a11ec95343ed8c1e1f143e1876f04bb0b7412cc1511d35017e000805f1c2e39143178e210aca183c0cb83b70aba1f1c2b7836719b21f74711405f9c8a000431d81ff0f860fb412c8f49046e017c953871708f63d040748e3c84b30fb478e80010c7607fc12c8e450c1e0efc1db87c70ade0d9c2b2855d0f86065c66c8f67046e4a9c23d825d0c223db212ec25d01d238c2308c05300fa426a1f6cf1d000218ec0ff82591e8a39142b2860f032e0edc2ae87c70ade0d9c66c85eb0c223db477187a511e64d8212cc6e300be0efc0e086e51ecd01460288f1c80b3186402988ff11d5014602c81e701b2096c02887dd04b1097676f8ed71db65644773425980a2016406c825907da0974029909b0826053c75b87111d590fb612e805f07da17ac0a78eb487db1e9430a863f11d61b741f693610c263baa1f6c25900a6241212ec7a50c2a1b8c02f83ed1dce3a8477585eb0c26190c47593470c3e0972309c40b04bb097476d43ed8dc6017c3d2861500a6188436e88eb029e3adc75a93b108160974755405f8f8e1f0c02f425d8f8e55120e0cf451e623da43178e4481b3000470d405f846e5a32028c05903ce0d841ad83130002014470d825900be18cc0e0405f80a60ee43e387c5032e39142f385e90c1a017c12d80d904ba1e5a06ccebb1efa1eac06c425d80a61f142b2856b0a7e1e3c3cc80d91d61096e0a78eb280bf3d8c2088f3080a301640f3836106b60c4c000805f1c8a017402841c388161044795405180a21f1412d825d1c3a383c7118e1505e21e3c2f78799038509760a7825b8f8a3acc75d8eab1d523ccc3cb878f0a421e641f693a92c81017e000805f1c1e09660a78ea080bf000402f862d1c4607060a78eba80bf0004028805903ce0d841ad83130c72017c1788eb080bf15942b5853d0c22501436e88eb0b96079c00087c70f861e443cc82590382017c142828d0d6a053c70e8e211c3e17ac372863e84b30004755814f1c2d06f63e585be80bf1e443cc8611280a1b7447581e704f200040e081bd0dc6017c00085bd0c2507063cc8e0d1d663adc205931a837b06f40e0814f1c41070612e825904b60702309c14f1c390706361890d1aa906f63e18c9d0fc6328202fcf630816386a02cc36106b60c4c00083650aca1f0c2b5819703fe180c02c81bd0c22194432686250c5209bc2a2805f1e4e3bbc7898ebb1ef60bc41298c9f0fc2328202fc05106b60d8418981c100be0d941ad826f1df63b6c7a682f304a6184a02fc36506b609bc02f8ea11dd60bd429186130d86358202fc62105e6213c44d805f1d6e184c1298ea28c27327c3ba8c9880bf0bcc291805f1ac21b047b441c186ca0d6c137836106263bcc7698ea51e323c8c17c8523038106f60cb836106b60c4c00081ff0c0601643e387c51c8a179c1dc836106b60c4c02e81bd0cca3c7477183b90aca15ac2a28eb105e228d451e87751ed906f62b2856b077215141b0835b06262894526877d1e4e3bbc1788eba80bb386c7a284051e6101663e387c50aca189c3cb95170bcd00060ea81e503d200041ff885100b20174a3c836106b60c4c3e285650ad63ccc29e81bd0f221e5c3cc862d1e3a3d142038ee31e063da430987d30dde17ac47947d380c2233c75193a71d6d06fe3cc940c80bb214400081e903ca075402e8f33037a06fc7a241c184a632620dfc4071dc63c0c78e8f6d0c2601843d286210bd61be447941bd9e8a100c798405d800201a41ff93aa80b71f1c814405980020ffc664400183da000402d80591e8d016e00081ed1e761b740f48f1f03aa3b940f28f0500b63acc9a380610c4644b49e09359274e4c1412582eb11d214849d78f7080b300040f68f3b0dba07a478f81d51dca0794782805b1d661f1402e8e7704a2016498281bd0c4218441758eed1ee501760f681d503ca07a40008f051e761b7478f8ee500b63acc1fe903080b71f1c02e942105e24e9c30881bd2b2e3dc2000cf3b0dba07a40f287c71e0600040df86191d620174a10939503824e9c7918f270496397a000c1d503ca07a478187d311da224400086110c32016c799400183ca3cec78186dd0f8a00040df93eb0382501412582eb11d239ec3198eed8a721e5a73dd3470dba4e9ca0282eb0382092c9f5856f0f8a15942ae856b1cf61e5c31688f525fd39ee29083ed11ea39ba474c2eb03d223a447a8e6691d33cec36e862111ea39fa0dfc1d51dc5016e0ea83b900761f1c3e2855d0ad6065c72285e71dae18340d88eed00663cd4744400183aa079479d8f030dba1f1473d80010c6614e43cb82eb1dc64fac0df824b11d239d2000c00100c23d12000c1d503d239ec00081e51e06)) (q (ReplayFast.packedGroup 6 0x15742b581918a2a06420d7c6e30df21bbc36b8f7483233c749bc825882cb3cc402dc055008a065c02d4163808a075c00081270c6e3914255863700ea501a093c0551e89016e3078f4500af1f1c3e283b92a4501560008e1b00aa01140eb8f6280ab01140e887c70f8a185c2058055076e183c72293510c6a016c0938e4b0f8e1f0c9d885bd0dc6058c0b2931f1eb6015c7ba41658f8e1f0c78380571dfd058e38186ed1e15049e02d804500aa391431a81cd0396102c30b88eb268e54ec2908127028a03f412c41279d62187c7b6405b808a074c78e40558816185c02281d303a201540938ef31e2e3c9402d81af0352518c01588ed1122566422380e701c238e43ca8e66824f01547988f6b04ba016e30687c50f86346c3b7879909e2590495180fa80ab102c30b8055008a074c0e8805b1e2e425447593472a760fac2908f170f8e05440a78e951d52225c03880fd270a051499a81bb039639ac370849d1e71016e02281d300b6102c30b805503a2075c01580fb2b3200cc279844727f623ac9a3953b07d6462c09381631de63a4407380e11c724e847334163808a074c0e881d71e06053c27880e702c6380c70293b91c01058e21c85a10afe1cdc44492b1281e49ca093c40b0c2e01549a383eb087254ec2d085210afe17b41d88087024e1eac0a78e0b11124ac478192730e4e039c0708439110621fc45188d7115e11742da82fd0cf21be435f86690fe62aec5588a51099e1c7a093ce091e4e3b8430f882702ad021e3e2805880b717b420586170f8a223c448934711da54ec44c9391212a1484793879900b318d43c64045808a3b8a024c7c52031011606c8165008a01244268891010e049c0b280490dba23ac02d840b008a078c043805910a2039c30c87c70f86126c32086e302c6226472981911eed058e0b280490dba23ac02d840b0c32190437193910f32014c02281e3010e01644888851109e039c44d93590a42058c0df87910c5a0cac44e84771ca106fe3e387c324a639540c8c23d2d19058e3e386d702c63dea02cc40b1dee01640df408782ca016c20580490dba23ac02281e3010e06440dfd3fb1e1d064602281e302ca012442786dd11d6016c205808711364d6429080e710a215bc2b2855d0ad606440df8f6708ee3c520dfc7991c8a0f840b2804503d60cac0d4888b0f2217b43ce863926be494ca9e8f5e832305943099390810f1f143e182d91a363c0c3cc890e80b7012436e88eb02ca186402281e30f8a1f0c0438191077e016c16c8d1b1e061e647aa81c108264c7a02dce450c1e0edc0cb861300b5021e04381919e061864798841127ae4ffc42886e31ed23d1472e8f66824f1f143e182d90c1a1dbc2788f3101f717bc20893ce810f12ac3e287c301f617ac04382d91a363c0c3cc87010b7a0ffcac68f6681f718643e287c301f60b6468d81bf1e0503ee0c880fb024e106477d4191ab223d12093c0fb07fe10644288f4881f7183c1b283530aba15aca2d88d50a32091416b405b80b6104c3208703203d016e3e3856f06ce15942ae8eff1e823d7466c862f1ebe3d6c3ce86ef0c7d01260298165008a078c02484110816016a043c5eb0bda3ddc7ae95911e9d016e78193a7038101260b2804503c61f143e18f0300920b6468d879900b2021c487405980560f1a024c053008a078c0b287d31e064e9c9f58619280a0bac745824b07de021c0248f791cfa016c7a788f500b23ae2043c053008a078c0b287d31e06039c47593a727d63a2c1258f391cd638ec0448087272a3aa4035805b26663caa043cf390f8e397c79e404980a601140f181650fa63c0c1f788f101ce23b444888f911de126c745824d27d61864a02838903220c7c1d7802b2b324f3c01984f709e60124076827f04f6021c44982a10e4e1cec39e868b01f610f43fa8127100e122207dc66b08ba0d244558379106605ba043c04503c605943e98f0307de00ac07688ed1122014c24d93cf09e613dc0199599075e1e9c07389071d1609349d393eb0c3250140c8831f0b8e10ec321866b0cf621ec3a3829b0fe24e540ab881f010e03ec3fa47f182ca3a2c02281e31e06093418f861900a650141c4802b053603b41d780e711da4e9c9f5819105fe049c02c87f5101222bc251833b0f863762335c8250fe2055c09387f48c8710ec454866a87df126c30c86410fce190a1e3c5ef0f8a1f0c16c860d0ede346c2788799078e4a8c1f747d3808a078c7818053274e212c3e980ed1eb51f4e42581651c8a01143e287c30c5a039c46787d310a2226444588f308ee38fc4748e5291e71f143e18f571eee23a638194731a35222e30787c70f860b640d48f771ca611ec35d47d382ca1864029940510963914316888b119e23ac9a387d2919f03b47af488b9c8a18bc0768f409097014c9d3816527d63914745824b01ce3da4317862d109639bc7a88e3d272a02244458eaa909739140b28053274e212c4758f690c5a00049f58f6d28d239d49ca808928823ac2425c053274e39140b2804503d6212c3168f689097214402993a71c8a183c3e387c3119e18bc42592530e16015a467ce450c7256447ba48518df24ef2425ce451d16092c31c80d70dc61e842de42d785ae4a2a3e9c77d26b1059602281eb1ec5058e3e2878d0f1e14841758164808b01140b18f628f4b4c5c99a46158fc6) (q (ReplayFast.packedGroup 6 0xa8c1948489872a0c4a1f6c65f0e490f1e25b8a88877b0bf44568828860f12dc53f4303821a579a11ec1250296062405b80f0802b126c11e801483af0eec1db94ea802b075c1f6830309120c1c214849d00290c0e2c787c307760ef41e3401583ae0c1c2648a6b14fe0fb43e18015001a006c068899f01860c0c9b48e250142259a24ec3ed03ae0c1c264858f0bbe17642e8801507760ef436b856f0b7a159c1a892a1093a4ad435b8e190bda4bfc06d8e4e8bdb1b04361828713c916f63e183028adf1f0c006936906050c1e0eb83ed091201742ec85d1149e134c33389eb136a0a04522837f117a277c0c59595130d075e1f6858f001a0eec1db801b03ae0c1c7388480893b005400693692ac5075e2ef85d907da1b5c2c7805d0b7616bc0eb856f149e291452189870d8212bc24e456f801a006c05683b9076e10b41f684890bbe17442b786b7070a07cc0fa81ed2bfa08fa2b7d2c507d913de14392aa87db017427b83ed09ee12243f187e70cca2b3227bc05d0912293c56387e10cca2b0224ec0c32185122624e83b70772126c21584310bda132402e85df0bb2174400a800d0036183c18187c306a60d9400086d70d66122412080af031603442b784f70b7915be0008ecd1ede3dd4726945d1e0d12261db83b9093610c40f7818b093617b42ef85d1076e0ee421584c90862127430783030f861acc000836506a60d8400a85e3003603447b385bd09ee091c99d848905be1dbc3e087e10add16f62ef85d10d66176436b85bc8c1f12ac03b8015001a059c9b49563126a254c13c85a901860e4c788449d876e0ee424d842b0b7210c42f684c90bbe174400a801b2af212743e1830306a2558c95a850d85221ada24ec3b70772126c21584c90862006cabc85ed0bbe17642e886b3093a1434181835306ca000436b824709ee3dbc7ba8e4d0dd65572286c3b70772126c21584c90bda10c400d9579093a177c2e886b3002a0d441b195631eca13dc0f28246893b177c2e886b3158e29d4050849d06063d9437a8e46893b393437a8e488937126c24e85bb00ba252c006801b0b1616345249649148602b408680a120211276286805d0316261c00a801f0b5a075c52681410256423224dc50d00ba252c0c5898709360c0c3e18a592aea0ddc2c48837102a127224dc50d03160d441ac805d1296005400d849b07560a2c14880cf136a4ae404f8e248a1b01740c5850c893b01740b8965b021212722fac5ad0a750f1e0b383c68bdb0ee41db84cf0855171e3b787c08b7b26a45638a890d82030c6f8456f958219fc53844f789ee29ac34389cc89ef19fc34089b8838307048e444f38b5a14f224ec4891491126e02e894b003e003419d833514a627fc08c810b09123bc452487432245125e1cb934a89130edc1de912e887b163c21dc5ad0b750fae10e8494878f16bc2b941d7802a006c473405d80ba0ffc12d41b1843641d202ec07d00ba1f241dc83b707d61b8c1e385d1001a006c7e48fcf08761c4c38c870f1fc23eec7f18669034e3ea40eb930b1f6657240d888f70dd202b47c241a78be600d410e94b1092d01761e3805d07fe069c26843ad8fd2078e3f28acc834f111c1f586e30ba20ee400683bb0bc60edc1de801b087a3f247e7843b0e261c3c7f08fe30c3619a424482b103c61d9c2788591259a121c16e80ab1f52084c01a81a683c70edc7e48fe10be6111c1d681e32bd63f94566892f15421a2439c9260891317442f1876903c657ac7f28acd15421d0c511443d87d6198421dc3b9076e52b21f7c7eb0fca2b1a1f5c05d07fe135c1e34379952a1fac548405d876e0ee402e8379078e0c0e1dd83bd06050f1e1dc83b7078e3f247e784011fa50f1e1dc83b7078e10242079202878f0ee41db9209080a487a1bcc3b9076e55321b3c29710350c1e2c69508860716e42db857285cf4f0416bc6df28890a86208963284bb0e040d482e724f9096e00a800d010509661bd9642847b0ee41db84cf0cc610aa0f1c5912d69073653884ad1505070e01b95488383477c2919144837f0c0ca0c41bb8cda19c413941b38b96175435b41b18dba4eca0d7c03d11c9064628b94ab0a3105962fa849682c7163c40141278fca365a07dce611cb60be473f40d98a7a1e4202dc4b71b41015e31886e080ab197ca9340458f8a18d4183878e8067070c70b84031c290006022800107fe4b64093400182c601540198f41008a074477d81d71e8e03643e387c301ce38f400086e30df23d2430484750d6500060198055008a074477d80d901ce38f40eb8f4703a63c640b280010f8a1f0c02b805b27ba06442de88ed112203ec0a784f11d561dbc9dc8f4f09f23a5a0c8c7c50f861e643d58d1b1e9d016e019805501b201140e88efb01ce38f402080e1271639ba02bc03300aa036402281d11df6039c71e804101c239bc0b281d71e8e17bc0e98f19005618340d68f4f0f2a1eac22394590b7900ce0cb804500ae06c40d9860d0c1218dc0b2805b01b2074c0e881d70aba15ac0d78f051de63c3c78381bb032200ca0ddc7c70dc61b9436b8f0a835f065c0228057036206cc30686090c6e059402d80d903a61f1c0dd81c1035e06fa0e0c04503ae074c06c819700ae183402d81b3036206ec12d8f1e837f3c74019814f1d7100ce3d585bd11da224407d8033029e13c408e8e828377) (ReplayFast.packedGroup 6 0x34a5f47f7801a4f1a3f8c00d28691ede00695108f3b0034a82473b801a5462393c00d26c51c6600693508e1b00343fb45e7801a179a010c00d00411a261bd868889231c34865849124591c36247849321751be619693108dbf00f41ec40d98aca15ac02480d88c1f1f142ae87c30ad61da435e860b0a2d0b1e3e387c30bfa1aca161c001058e3b1476782c31d090b1e74e82c1058e3a421f7c00107de3b0c71a82211e0d17ce60880c316fd178e1638e2888a709ac37043ef8002114c1f78ecc88a7087410d8e4c889f00041b28353047e11e40e643ef843e38ba1ddc3bb0da21b0466943bb997e1b0c6e443b98c4e1e321d6c5cb0f190de62718514860f04340b742a186ba0d3c16f405580124e5a00dc01b00aa419c227905a80ab114c22a9208803748e483a8451242500563c387f0801b0a84006801b002a000c1f7805519f227ac37c83bb06f10b662cf85b48543003400a83070005075e1ca82a080bb0ca4988401f872e0a1c94d400d802a000c00d829506fa007c00681d70676198440d95a7073201743b987e513f626a4b1d8a8883af2c8400d400d802a000c1d6801b052a005400686a72b8a57643ce837d26da0b64b06401b802a000c00d83b903ad153614b82ee87730ee42a680150bbf0dfc44c45d1902e16d200dc0150006006c25583b90a9a571437c85d10b6a236440a94fb127a1c9c181873b119626fa2e8c59f0005153600a800300aa005400185d10afa006c255854d0fd6224c50d45d18fd6259a2a6c3b91dba2024b1f43b9803612ac00a8003077225cc4ec857d29f60eee2cf95e4877300541dbc7e500050a86194944284eb0e4c784425b852e0ceca6341d78fd225b202ec05d07de4fcc44b40af86fe206a02ac7e90fd62b0200dc01500060edc00d92b903ae0eec240859500aa02ba108c65f03c70a5c39140af815e08420ebc3bb076e12044048482815f02bc12d80150006130c00d95c5075a198415040af802a000c00d95c5112d006e00a800303c6226c1db827503ae48341dc9223015e078c2a681e10035153613a81d7076e48342a691910bf6007c92283b9244602bc8d580610ba207cc8e88253274e2134421802d20d64e7c86082712abd17461db827503ae48341dc922303c6006a2a6c27503ae0ee491183b7241a02bc0f181ed00373f5c202801a83af005400185df0ba21adc05781e300ba1fa43308a52815f177c2e880af03ae1ada057c27503c60ee41db9223241a4904201801b948626d4006801b015e4e2213ac679003e09d439081e304230054108800284eb078c00a8003052e084602e880683c70edc1dc842b03c608441db83b9085a177c2e886b707fe003400d81f3015e09d216ac2210436474213ac01f076e482491c91cd247609d483341d7852e075a13ac5f311f9084614b866303ad078e00a87190005075e00f8722839b0d94427401f803e005400141a789ba043413a8882803f16cc0c687e50fd207342cf81a703ae592c006801b02ce0e6405681e30f86007c108927b0b26592416a896d097a214454d42d58c1e0dfc1cc881a84230dfc2d9855729b619e444c8a7112da274c9cd8a82803f075c00d800d015a592c14a86a72556536c2ab801e83c71be42d981e312e61c9c2a68a23052a0df419b960c803f16ccb2585df003e178c00d87c306fe49ec2c982d50e1a1a9cb0682110dbd0b561bf87c3034e075c2d9964b001a576416a829526da583439282d90f6e1e7216ac1a70b66592c2ef801b04220da4307960d0e4a0b543db8ef08cfb0d5480b41cd83ae592c2d987e90fca19f41bf88990399226e25f84c31485226614b87118676583233ec4bf14e9183e14b964a8bb30dec307457b81420c0a0d3c5df0bb21b840d3964b0e16536c2c9837f2bb25b1419d83351de1069e3f285d90bbe592c370871103ae1b8c5448a750fd2078c2e8801f001a0edc00d88bd06fa0dec05989d912e6046451181b7014a4e6c085867d2012401c0d3900c8a9b15ec53a897313b2167c1e3d5e525f9075eb2585df0bb2075c38784cb0e221b842a687e903c61744006833b117a0df41bd825b036e08020ebd64b03ae1fa40f183c70cc2015444b825b0541225e3f28a5880ab1fa402a81e29127167c39343c7ac9612ac0eb87e5078d20262ef85d110121ada447c59d0b69222e14893dc90a30434807484f800209022f8c109012e05ba1bcc00306f21fac5358967021a5482019c0330be1212e000836506a6597a40fc37f0755125e14384969013165435a48078fd6293a401c15121bd1fd62be87268fe30ccca73471f86f61c7a183c4c7060d0a861dc83b70542482c201840b1f8d0a861dc83b724020a8491047d3acb6043499847aba32623623cec3850cd61a9c5708ef08f2b0e1495a473d8b6a4accb2d473b940626bc97e89428e73198c041457b8af615e453a47278b6a4acc15b426384c6194a38fc33707551c6625f84b714b91c0e08581568df315f42bc894e8ddf0e2c64d46ed871e3672374c8350c391b961d083688dbf395c1b44689ab6e0eaa33dc1190a3919ae1c286a70fa915364f5854c83af16540eb4643ad9e52a427f463f840a031cab04639895e531230fc5930c371a9ca6d422b840608aa30cc1190a35184e09490da8c1f0ca48bb45ed86f612722dec5952c7d15be2c98516893b0a8c19482e28937)))) (q (q (ReplayFast.packedGroup 6 0x4a124ffc387074209344a28a3f14621624ae740fb80260064068801d130e050407d49d98016004c041801906fa02aca8640fb8016004c04185db0332179432989ff250a3cfc3cb89d9025203ea501c56d1422559a4ffc5e10bb6174c00580130bca0064056800d2ac659ac94249b3803a004c0c58987028226ca07dc0fb1d46038470649fb899e54ca4f2c199033a12224ecca3f0fc628e24d9c5db033217940ce866506764a9443783a306261e5a4cdc01d0026261c0a0801912f6283409580d1140a030c84649878b1616b4271899b0b76261c28b499b8b5a004c00e94a52c4622a24c3c5db00264bea365c77d130d0b4639b82cc858b162c2dd4253821a04444a0411f823e002c00e811904a60b1416886cb02161f0c0cd819d0c26266c713837f06d20e541d0824d1459266e04f80a1137627ac52f46cb86de1f0c0cd819d0226596c4148e99106a0dfc1b4839507420e5c1268d6b13b90b162c787570a320b1494b42d1803a002c08c811f19f2255408887c30336067474c837f06d20e541d0824d1289094e129818b12610b164cd82d084a700740058119023e094c16286130336065c365837f052208fa365c31f0bc2174c0cc92c502c61adc330829705390b1612981970c2627ac36582c50f86066c0ce818b06420dfca6a897e8d97027c0c5897484a7184c1b7858f00161b2c129810b2016027c05089d913d625d44d985af13bf13242dd42d18b1e174c00587570a320b4428d856107b6272626785ba8d971b2c4e480a113b3062c4c449c98216184c80846cb8c260dbc2c789eb09ea1b2c2d785bb0992266c4d9810b202126ce04f89b3137601f43e9499b84c21d5c237851a8d9725d44cd810b013e0a041d490088c27002c00c80ab13d65ada168c5e10ba60b4413083850d6d13d62c78f3f099a1a94a5c42f3a26a4622178c1252d410b1671382bf1c59047e1bf811f063e1f0c0cd819d058a0da41ca824d13f90b1608f831f135d047e0c5897b058a2834095801d0026050400581630eae282408f90df021a2502162c00b003a058c1628757023d0b162c782c51412250408690fd05e227ac1c2800b0336065c00c80ad075208fa178c941021a1f0c0058019135a02ac04f83a106fe389c94242c58eae49a2129c58f04c21d5c28d87c10a32126494b424d93a609344a08253003a002c08c89af0336004c0ce82c506d20e6409f897b0252436c08683a314120b444378a1f0cc21f8c50b42c5858a1f0c17842c58026007409f897b02523a92126c253003a002c4e98119135e0bcc12692850f8625bc3f287e312ba258c0c596c5169e24c449f80c11ccd093614d8199002600740cb838707320e5c09f8931127e058409495fb21b644ec8988837058a0e8c40c824d22850bce085801d0016274c08c8253033626bc0ce8e9106d20dbc14d85db0bca184c17984f52c6e1f94414882d106a21b4afd82cd0e6e0e644c889992a2a1e5c3de461384a6007400589d30232042c0cd89af033a3a441b4838706de057c14d82d10c261cdc3eb85750b1e4cf44148835124221d443e95fb07320e1c0cc90e70026007409f899921b60e5c2cf82f90d9625e2309c36f02160a6c16689c910d220d41cc95fb13210bce009801d073204fc30989a484a700744e989af0026094c09f8399250a1f0c19082f1943e062c3f28a1284a7007400589d3023226bc0cc819b033a27641788369070e0c841cb839913b625ec09485ab2bf6435c41e82f3074624ac86c82530fbd0bc674482f11d0527660a68199227e0c84179801d0016274c08c89af128204345048cf9143e176c0cd85e5033a3ac48b48369074621bc3cb87e30cc21ec4a8a87e51a5126be0058013003a059c4e98119135e04fc4ec89df12f604a475749df803a004c0b389af027e3c6c0cc819713be0afc74f82f11d79277e74382f11d01276600e89af0016274c08c89452a5227f24d7c35902ce0664009801d033a26ba4e9c00b003a06740cb82e105be1d7c08d49cd80fa056a4dfc9cf137326b43a089d4936b26b40858938935f0c4c6a4831493530d2c189499f92d2027c4e7498785362cc2257c4af294125ce7c095411efe3e340738ffa92db25b47d0914b02a243724b6c96d1f2a053c87d496d829a052c7df4967919221ea404c273101209b24a9c7370cf23fd24a7c00f000a02b23bcc13106461de41c5926e9297162c1e592c10ad2145a4a1c58110fd0ef61de8ec0927b168425983e3094d24d621c84b11026229c40080f108b2128403b83bf2b0d20362bf880c925f0444488c74500a5243e2ff92ba921b58640049342920f027cad494fc80a753d40298f08920b1464a9f851491ff163c2d685bb04c21d5ca8a8379294a011cac948fdabda05f247cc3830fad23dead9932a8c87160c0898642847704ac8284053917620e2014c02900a65614a024231846208ec1b442f585ea0bc48cf48f5a2920bcc89c48f3870a2ddc6e892b50d36179a478c62d256a19b438648ef8cda18bc2f348eda672141c3b748e981de49640b948e78cbe1ee246ac6610e45233e061843909623a4a454c5ad28552276337808d0889003600692da913700348f14897801a40f2230c00d08c121460068efc82670034099484f801a336a322c00d0c891236006848c903700349aa4817801a3d2a182c00d060920260069536900f) (q (ReplayFast.packedGroup 6 0xc94564412192ea09ec4bc4113801a065c07d834b033a0b7c170800b003a1d8c08d40cf801a03ec1cb83951362277419a89b504f646c400580130e7227742f085db0db228e436191da801b03ec1cc80cf072e25e44ba800d12f60e5400e8013027e09ec1cc839512fe0c840cc83a12332176c437914323760be48de87b12791033e00680fb072e033c09089aa819f092400e80fb072a004c1cc813f072e006406783870bb617943c78113136228ec4fe827b01820c9c1d090a082270664060814904f6044c4d64149a13a42b417c908a82430e541cb89dd13b605841cc8013003a04fc0948121106e5a82090c395072e2774190829b06da0e1c4358819271a0e848a141139936273a059c6d1018e0602006c0fb072e0e541cc8387016600344ea8a1f134a28fc16189f6801b1f9400680d101f60e5c1ca8399070e27144cc8a3713da0b0c50940b3801a034439b80fb072e0e541cc8387069633e43eb85950166271451b89ed142625740c28a8d14ca0a6c102836d106251fa059c737001a002c00c80fb06961f5c2ca80b319f20e5c1ca8399070e052400e800b0242167c089897b13b63ebc500411386da044c4c4899112fe25e4498947f05360814b36411386da0584089895513ce28b452f820511bd044e0b0836d032e0acc4ee8a27128a0814a3f80a5022620a415d9006856705841b6819705360b0c49f89e12d9e044c0528829200e0acc804414981f60e5c1cc89ad12ea26ac4dd89392cce5b3a006c737001a058c0a489cf0fd227120a4c00d01f60e541cb8399070e052450e89a1147627d4161c161053631f441b8d6a82931cdc0b1834b0fd21cdc5098743103a2a32006c73701f60e5c1ca8399070e26fc33d800d25aa05245648a1f134a28fc4fb829b02c231f443b87e90ef2266c1618aa8829300341ca839707321f8423f81610c2219ec2f285db0f1e1cdc1c381990026007450e89f5053631f441b87e513360b0c0a48aa502621df4a89914104a24522161c59106b60d6427183790b5a11a2006c00d135e1f8c3f38ac8801b0e641ca8397070e003416185e30fca266a308ca3b0e8227f22f1c5e10bb61334370872088ff26843a0897a85872b242f184cd0fd2266a006c2c308fe19ec39b85e10bb6174c2f2800d06f2184450f89a5147e27dc554836d02c216ac102936f0da22a12308c5e50bb61e3c308868724a6221c51d877d15490b0e33d858b058511fe33d8737125a132c23f492d925a133c161c99b0fca0b0a496c5e50bb61e3c2f186110d0e494c4438a3b0efa2a943f2843b1335221e3a0877713f918464b18a008bc72b2450f89a5147e27dc1b681610b560a6c3bb8205110e24b475387de87df2b243f48ab685871fa456440fb933e26e407d86110016006416180ab07de19e44e585e30fc228722f1c19713b2027c7fa85e31c5d27663f0896893971f0c50f896f013e042c714499f81f61f0c4cf86118676184407d49b981f60d4cb1849b5866a21ba4cfc9d50fc2273a07dc00b0336004c0ce801901f60dfc1b480252ac619e43ec80b28787109428d40fb81f6066c009819d074a0f0a07dc99f01f627644e589d506f626d44e780d10fde27124dac37b0ba617943cc89b90ed226d24ecc86f06f6174c2f286610ed2273c4df89b586f626b416189b5064e440a07dc0fb133d258e3a08a6c87870da41e1956281f70dec4ec807701f606640ce8197078627fc068886f0cc2199450189e50f622dcc502896312de2adc5618a55013e53f426182812cb9258e1bd800b003a1a0450b89630232042c19090fc940b28fc3408a3894070dec4ff886f0cc2280c3e5809f12dd280e33c819714065a4481087cb0582287a501c7cb0dfa2b0a4ffc5d30bca065c3b489e51406281410e89ff2045281633c819713fe5a42501c1970442087c8b889ff8f961ea456449e593ca088410f917a93cb40ac10e904693b328144cfc19b033a27641b4467b933e2b2450f8743153911fe005801d0b220f2c23f85690cf5267e4cf8a090e7e28724cfc7410e8a2a5a07dc025250a03ec502421b81ca555a07dc0fb074a21ba07dc1f513ca27fc1bd8197140603ac8c8821b0ba6002c00e85e501f604644da8769133e26e488d4a038016006405585e10ba6004c04186630d6a41d24f2c00b00260e944f2886e93ff27fc5018a05874a46c2501c3a50bc2174c35a800b00261ce443749ff80160064055837b0ba6179482183a5237203ec3b4899f0f5247924f2c429010527660058013003202acab149b3833606741be94af29020da24d7ca17157a1d04561499b9566284c3a08ab6932b0e641bf9284930f0cecae142478bc2174c0cd81972d6e1acc123402786fa002c0cd819700320a5401394ae9283042c4aa448992de1f8c4b142c38016007408c424d8186572a08fc77d1b81034608f85d30016066c00e85e5033a062c08c80d10ede09241d483a7074626bc1b482c31412287c4a0897b072616ac12995d1024a04a44f289fc84930cec07dc1990016004c0cb824910dd034600e800b0232062c08f8199002606744c3814113360344498899501f625fc198848881f7042c190812d0676436a068c01d0026062c4c3814101a20ea41d383a313ca09344d78945250a042c74d40d1802600640c580d11366261c2c589d90ca627fc07d8567140616ea07dc0fb0aca) (ReplayFast.packedGroup 6 0xecc2aa883f02f912a62548aab0b5a23cc2dd843b0b1a2a7c539892312e125a62d587de924704342ba83af07660284a90882f114e11642588a8691e70ec41d984ab150e16a4478c0c311df128445a883f2ae912a609585a5076a0ec41d983931e1220ec41c8801256214bc3ee8a87018612a2469c83925621c32444c889096212e4534488994b6130453e4851929a5a244ab484f8b1a277a40ec161076a0ecc2aa883f106605fc06f8172900f201c40bc5890b0a2532403c161076a0ecc2aa8885106620044038a5b2c722542403c3b10766030c25047f7821a13f23f8c5a50e1a1ede463883f04e91e762d485a514f11cee1d783b507661cfca4488888e1b0ed41d8812b0a4d1b661d985a9018e0ec4995883b10021b44254467b8b625292282c37b26ad140628085490a09191632280c501822fb2322ccc301862e8a31fc2f9005118668228db88c27028430e80c104fe20aa308c293035258222f3c37d06cd17961d983b510fd178e34c80268bc3197c26584348bb701bc92e45d38b1e1f6a16ad46d05a909ae4f88d2b1bc61d146fe403f807e04bc08d408984d60224ad5451d88de43d2285c39b05160cbca72448d8d5213da244c20504f656b223ec355250d11ee3f587e31b2111a6234810b02222cf2234cb17021a33d2230c6050cde009a005c00b1311033600580cc87df002c4ba43b7801623ba1d0c00b11e10e1e00588f286b3002c230430f8016214202fc00b00bd04ce00581328567002c427425380161912124c00b0919091e0058922833b002c40b419b8016201a0ccc00b0fed065e00587f082bb002c3db412180161e72089c00b0e7503ee00588d281a3002c38640278016179a010c00b0041007618787d6802710e440e400d8da218fa005c3870492004c1c3800d0336065c00583850c2608fa00cc5ad258d002e1c3800d004e03441c3800d0426176c2e98199001600742f281970c2203ec0fb81fb0cce0ffc08987690031044e0cc8197070e03ec19a81f681f7048419a85d30bca03443b483870c22044c1ff8121001a084c005801d003300640568119088e16341be83a1295e11a423d856b0a3a03ea090c0d1070e176c2e98199032e07e433384270c2203442ed85d3070e06640cb81f90cce0ffc09096b70ba617943b48387001a084c005801d088e186407d412181a2176c2e983870332065c0fc866707fe048400682130bc2066c2f292630d66111c0c596831ba60d64849815d214503461c3800d033600740ce80d104a64cdc159927d0ebe5602090c121070e0922090c387001a18441be94af0026184c013824708fa11d409084690aca16ea090c387001a0df4a5786110026184c013824708ea11f433c84890316025c1778197072e0e8428585e31fea3b542dd873710521664a6e8835076d004e009812107dd03ee2e985e50ed2002c00e8119032e03ec33d90e502ba4432308c3870336065c9f3800c88ff16b479f438785160a441c343b788fe4cb4308438780260ea41d38995074617842ed800b003202ac14b84890db20edc942838713aa2b0c04f86c31ca10ede00985d30bc2002c00c80ab0bb617940b38dd312de0e1e1c383b682431f84090438787520e9c0c5898d0fc2273c1c3954f12d126564fb87e50fc227b44c689f492df27dc4ea896f134a027c0608e249323162c4e4498d93a603420d6c1ad2cc126261bf864492ff1c8c3368724819b033406580210266314a4bdc661051a00ee0ff803b03f1051e312814692f31e0415583168d1f158c2b0932f0d1e5a5a4bac5930eae098434f86930fae1ee41a6864926ce179a4b1c65b2da125762c284390aa925561449282928b13246f64145801200140a24941a1fa052c7e042d585aa40fa49fc5a32b610aee25b82ba8463000411843078b060c1a21dc58b087524e61be964c80bb0e5402e43798b160de244ec03f0ee105ee2d5817a8e730d5c39c446d88da22720e6c353039924c634e9450925b107ca0e409986e60262491c7c32ba50c061cd830091eb1684ad748df86fe534a447c3211d95221e37e8db690ef0c94b12486f864a560a40ec5a12add0dd61ba942e90370e2c63d473986ca206a35ac2ab0e69178e013827f158514463e18b748a1727dc3f189f288d326cc006435986b20314061897886b3278c060898c857709ec06289228027004c15d818c85eb0dbc76042c3a07e1bec82140138a16184c16184690a220bd42ed85d30016004c1ac84c90cce020c9a0451183361f0c1bf819d0c260b0c1d183690ace14362c785ba8a17184c14b82c288d30ea4161438793ea35ac4d0435b8216402a1acc5e10ba6143496242f5a9860342161c19b032e0dfc11f800c8577059c3e18994856706740cb838105bd094e19c80d0830b53642dd418189ba190a042c5950109052604f816c8227176c2e981990016004c0cb80830cce07ea07dc25312822822067c4b7111d0036124800d066a179407d83950bb61e3c06783990332044c0a48181030a23d48a1418585f20bd48cc4181a37a0bd48a441498026007409f4113801a002c00989b523621ce4089412195921f94559411381f60d2c006819d032e0b8416f85d30bca044c3b385110a26142c8d88077136a0424067839707320e1c1ad83590bc2176c00580190d6a199c21480ab090611142b98599024212240948d532ba2))) (q (ReplayFast.packedGroup 6 0x1f443f898f113e12cc20a42f982360ed41d985ab10fe20dc1c994c91e1229e20bfc2f902fe0bc40c5849f0fc21dd42d183b50762149446288c7114220fc25489a72b8a11644c284c511a512a62d183b507621dd43db8524893f1dd41da898b072604ac294445984ea267217cc17f0236298c17c818b132d0be608d82f1149616ac1c9807d05f22aacae287e715450be60af83af076a0ec41d9858906ee21fc40e889f082905fe0af858705f2062c0bf42f9876a0ec41d985a30eea230a0bfc11b05e2292c0bf89968443025caef41a381822c320bfc4bb0b56161c0d1411b823616b4178817f095616ec2ba858f0316088425d898514ae16ac1c983771039088625d894882ff046c0c5817e83470ebc1da83b302be02842f0417f8346111c40b83af076a0ecc0bf815f0142116445188ab110620cc2d58ed5134d068e9628679093e12a40bfc503072624ca08dc5ad05e20ed41d9818b023629044a6898b02be05fc2ac84e30b7629842d584ab0b0622120bfc11b0316262c0bf8129145204942d6853f0a7a18cc3c3878914de1f9c3f08a6914e60484962417f8236062c4c582f1148216b42d583932d4223cc41d8575114216ec25588d2823716b42c685bb05e2046c271897704424b6403b81a30a7e01cca2492eb27960be423183d527b215cc000817e85f30ebc31f41a389c625dc11083af0c660ba49758011000a068c79885171e5e145408c85730eca1ca421f80268347138c4bb847108c60f4c78a95470ae61f1c02f417f83fa0ea40fd411b8b5a16342dd82f1075e17142e083b1023608840bf853124063f3c238846f28b600f4830922b23120f743058601034648bc91488430f4e1bd45f5417f82360bc41d783b102fe480c7e7940b0a8105fe17885ad0b1a16ec08d822109d612ac0c592d90a6625f4a1893531fce3e8c7d98f9705f205340bf8981865e3f024bec3af234648648ab82f902fe0cbc18c4221875e25dc1109431125a51e431fd2190fba4852110ce1b1f923864a2b411b8b5a16342dd82f1044225dc31f83fd023518fe17885ad0b1a25f44bb92d903160ebc29f805d00e64b4431f497d875e047431f4977875e0ec47a28f4328ae480a08dc3af0a7e14f431992eb0022001408d863f92ee3a6c8848e9928ad08862d6858d0b7612ac0c582f1075e0ec4110920325b214cc29891a322ae486417c817f03ae04744bb910882ff28ac0bf8980844313ac2d6858d0b760bc42e285c1076211c4237945b26a625dc80890e3223e444411092d90a6614c487490df0c7e44924bbc07d12920434523417f872605fa40bc81712e2161c53949758b5a4e924b7d2b10a4d248e49184b3150d23fe47f87571209221644288a111a50fde1fa83f70b9600141ed494787b60de24a1c07325d524ce0bf8950893f16ac24f4923934e05fc54348f18c660ba20bfc0c302fd23be3b9852491a70ebc1d8807d082922769ef84fc911307c40f7843490a31d0c3214807902a55ea386c2a32bb51b66a54965a88b72054b1c42f18e1a0bc422d86d90316269a36cc6d903160bc440389930b1616ec1bb858902be0ed41d98599110620a434796391315201e178858902be0ed41d98f591052220c24fc5a7131d116e17883af258a062c33c898f093e527cae289771316028c258845b115620cc97e8932893f062c178898f133a12e424f473b917e22da24fc18b05e226742c783b10766169c360849f115e20543f389a32c7e33e44be89932d9e24ca386c2f109561324267870d258a19e40c5898b131e169c36c84a982be12a2386c3b507620ecc386873b14e629a42d386c1129a127c0af858928dd1cee0c583af07620ecc4d3899d0b0a19fc36085a708ae4dfc24f470d950e1f8c53e46d985e2140e0c5893282ff0ec41d985a925c205fa178c5030b560ec41d982f1095613244788a5a85e30bc42c785030b7616b436c87f114c51b66178858f0b7616b43f88a792b8a16ac1c983b10766030ca64883b1072200495884a109721c3455145e591a63c22281c2f10b1e140c26785bb0b5a17940618a790b560e4c09588f30b0e25422f2c5ab02c255d441b883b0bca20042c3895107620ecc25884a08a07111c2d583b10766222436c88ef0a051b6606185038a0629f22f0d44b08b1140e2d582f10b1e05841d783b507661f9c54081632c7e33e439b8a0714ee04442bf850289530ed41d9858701425132178c4a905e212ac26485ab100d0bc617884a902c20ed41d985ab0bc204ac36c8a8b128620dcaba80c314f11b6617885e1025204ac51985ab095205842c585bb14f21b644f489590ace15941da83b30b120ddc4418829267a1a3c5078a6324ea4bf44e045e18b560e4c17884a9076a0ec4b5088f3107215d42c485850b024ac42dd85610ac6227439d89590fc214bc3b987e3129a21444b589650796532c3ad874b0cbe17841db872303de1efa44ec4a90b560e4c47985810b0a16241d783b1113a454c4ab83cb1299227625485ab072623cc2ba85bb0ac615842c285890e7625343f083cb2d2e4cbc4b5917f11391cee25485ab072623cc2c0858912ad0bc62d685bb0aea156421d84a905e216ac0b0873b0fc22a6239dc3b50766220c4148f590e7625aa178c5ad095205841da83b30b56220c2aa8829107e4cb4491878705e214fa491c9471eb228ba479c161076a) (q (ReplayFast.packedGroup 6 0x244a499c4cd126525365cf8be917a62e2c30880c500fa59c23eac2950fa924ce14a86a92ce91ede3f8845b042e1edc499894c930b0a2c4b8c32f05de0d347a949338b1a0ddc0c58971099216ec49987e31b9202fc41b88151eb21a3c6ed497183160e5c2c489330fc637246c483930b5602fc061807d09663c4441b8279102a1c7c99e8d228f6f1edc3f8492380fa58723dbc18b01aa035c1dd89331292432a22dc7b712e2116c3f882170f6e248cb1c8829106a062c4c2898b8fc22ffa491c92312e31f846d84923ac7220a441a88ad031626344b8898b12452636b1c882f10ae0dd4461498b8f3a26261be829505dd230e3f08cd48f6f1fc422d82170b121edc12c88c30316340c5ef933d105220d405f8d9a9187116c3f882170f6e58e4414818b106a230c4c2c2ed12fb57ec05f8d50918758e441788a711862e2ca538be8918709645d99639105e229c050828f0b120df449c8207075e0c7c5e1829b0e66067c1208be90cf2524a3dbc5890f6e32cc0c58bdf018255d441b8815267a3d64b1b88c31a063694084837d102e0cdc3af94a28f6f58e4414883503161edc4be43af86fa0eba4bed639105222b44b8cb9f18e22fa2491cd6b1825116e22d821712d6248cb1c8829106a1f8c5fe95fb05da358222dc21712d624cc3f1845b19a5248e3f18dae922b16a406183bc88b735ac3f1883708b636ba21bc10b021a346210bc7f112e225f40c58adf16b210dc14787e1017e2dbc41b8259122a2c7c1b8888315ee085c59f865f265222dc33c8b63069316043a28c68842f02fc41e8393018616a40b0807d09663c4449d821706920bb414d8b2e91070e5c2f3443792fa2d640c58adf099a1634585932b1076204c40087e116de10dc4918af6886f111c14a86a9110601f4259843692fb2d345ac84b10872062c56f85a901861f8405f8b6f106e20ec41c88a5100221e4a538c71094a2bdc58587dd06fa0a541d88653163e206c5974977840a09ec11449718fc62db24b5c18b0fe110de2d380c50da203c42528097086e12124b2c4cf07d90dd613d820506e9257e03e8cb492b30e2c0948957821a57424a8c07d1b1925363f187e11be5252606080c3197d24eeaba8f9b01e120ae415957492671f8c5fe492384f60032479c42b0c66537a469c0c101e6203c4088835114a523c30e48c5a67a497c085815f071a0a6c19087332db20d223f8c7f100050ec614383b0918750e4b1c8c50916f132c1e587230daa537a445c33511151fc63f287f0913f1fa46d848858732179a441cb4d0faa2cfa440c7eb18e5206614894908fef0cd469347f18fee1fc45b88819096e373240cc8191a4e20762be88929033096432a47f18fe2063240bc2950e3d1fc632a83990bce1fc23fbc7eb1be91fc65b88cd718ee0aec6e647d58d524ca23dbcd6b017e32fa3cecd6b2bf63262362c7eb0fca37d2348c1291ac519563f487e51bed18fe5ff8777178518465c5827b173d17960eb954300b90bee41b8839103221e417d40c78b52031a2aac6610c221efa27dd6e50f9d031e36280c726564b7c25744a987320d9a24fc59f095a115e21c932b018e1b44a4e43b586f60d9a1d9cc8b26590ec619b9682875f0a5432942f98c160f5a08dc2f9076215f41d983b5023612a42cf815f110622dc2aa883308ae127cae28a6f075e4bf44e8861b0cd6164c39b84fb153112a63f483b0893f046c25483b088af046c1d884570fd22b2a22bc7e507610d661bf835882ff1d7c2f6411b88ae0ec424f817f0fca1fac562855510660be40af83b3076a0ec42be859f11020adc510837b066e1d7c12c89f90722046c4eb8373040a05c4a0483488237155441983b105f20adc510837b02360a54b06449f85f20ec42be815f076a0ecc2cf8883116e127a22bc4571066155617c83b10afa057c1da83b30b3e155222bccf905f20ec422b87eb1526571453092fd137a1a4417a8a0a893f043424f445785f25b3c1d8857d02be0ebc1da83b30b3e1fac44188a30bca286476e963f0cf2165453484bf08ad1796ae282f9076215f41d983b50b3e057c44188b72a1e23641d785b509f61cdc33585e529f626da2f2c4bf07610fbe18787bb0caa5b8c013426184c20fbc34f86930aeb1e0c3bf8026882b083409943b18236179454782f9076216242c38ab9082a299a1d8c3b3076a0be40af83b1110620a417c811b009e15d21d8c11b0761179608d82f902be0ed41d98583009e2854b6788290762220a2f0c2470ae6171633792b48b830a6c1918ec68aeb4cf450a45338b6205740c445258cbe1efc15993288a073f1c85980e1238112a63f487eb157d127e1d783b50aee13f222cc2970bb1105667c95c5156a1f9c55743b18b4e29ea17cc11b12be25442ce83af076a0ecc3f487e50fd625ac4b8896519f20dfcae289572702253425682f909f61cdc33587d5127602c433c80a31c82513217cc11b277e257a0bfc7e5153d046e08d817f0a061fc44ac417f82fe160c0af82f9075e0ed41d98883116e1fda17cc11b0f3a062c08d85a3132d0bc614385d882ff05fc281839305f205fc17885e485f305fc08d895885e3046c2d1895882ff05fc08d82f905e22a2c3f8818b13250be608d8aa70fe2062c4d142f199f20bc40c582f90b12295c4d3839312450be60af811b05e20ebc1da83b107660be44cb89850b46) (ReplayFast.packedGroup 6 0x7da517c1fb2c7a4b5a485c90b047d279e0f489e7048504be9cc894f025d276627b89d9048128b61be833b2c1d14ce25b84c30fca360a004c0170012034c2994a2b942614fa388c37d052216cc3884a27943e1f0223dc5b308f6289a514cfd320ce039c8e64a278fca3652512c36909da373c29f412f825e04fa511c4b7098e28863f28dd68d5f1f1435781cc943f10ac50c8432943b15d418787bc94371f946de4a19807a555250bc7eb142b1f946f44a13a89214ea508c3711645283e2d881890276020c299808d12e528362e5918c941706340c18d669413253c9f04a0786763052502c72312fe1b82501c0c517cd171e9d185c694031f9465749ffa1e646d40a6914493fb44547e9814b22bd27e62ba87be848b0914304823e93ef4ce4b6a456b8fe61aba276c56b09da0da24fac4e909da56d401349f3818a03045f749998da22662471c29b0216309a39ec57d0e79155619c8554900b04442da82c9100a238a256c3e1095927c6215803d086527b63ae969293d34e6405a49e7806e4db24f2c6330c4e10ca4f1c1152d2d26f63b289bc93c3138c29d8073274917163f48de6895b167421c84ad0941091e2e28246937f1e0c4df49df8c06199a4eec4b70986131c6bf49db8ede1ee24ecc04126d5275e01e933e82df05bc5a140a782d2584a04ac095014e00824eac433085a18041ef49d38182030c65e49b393662fe24e8c1fd28c210c24e7ccc701862e9a386c32d0e19272e2ac93d28d5f1abc34e8026812b02540104285840e0a1411f49c9898e12dc25f8d9e8cb3193c32c8026938b13a429f49c18bae172c3b7422f88ca08bc4b949318ce624c24dfc4e3061e15d44dec3d32c01025639380949377130c25b84bf1ae526e696c947125351cd6274873489d7005c27594768513081c144823e936f12dc25f8da0936b066c42549b38e8a1cfc5db49af8fca1fac60449ad8e4e0da24cdc23f048617f489e489f80de0082356c5b3135e085c1bf89eb0d5a26b444f9655097e266c16c49b186de2e324d7d173042e0e644d049ad8fd22dba4cdc8d9102a0bd44cd478d8bba17543c641bf837e1fcc0cc826e93571dcc1d949a78fd6376a4d2c7e90fd637ca4d1d067239a037485e49a1852202ba4cfd06f20b213e480748eb813e575a3dbc7b711d5267606185a9017e1b046b4499b8fd234924ccc0c5077b0dbc1de41578222055a397c72f020a13ba356c57d0af22d3234dc6ad0d36009a4cbc39b2999265631a8796932752546b047938f26334c1408c128f2709fc13d8c7286170c2c3988792931f0dbc0b9498d8b9e50da4c5c94f26c9070e0e1936a82371e7408d496b8fd62db24a4cc750eee30ca489d37b16dd220e4a49564900f36c43bb8d468fef599cb1c47f18fe2028c0508af68fe3314404f8b4c842f1fc410b87f7100e244c6fa896b19ae13340c58b711802373405f8837102a220c6fb867518ee0dcc04f816d02160bb46938d6502861e4419a81290eee0c948a8488384b2220c6938c7712fb042c1b7814892d7244c6fa84cd04f209ec63b818b06fa1aa41778c010e4a35941c780c10cc2198c0948df71b1605e4192962a92270a0413f8c7719ae1f9c5908df6900f1fc410b88070fee244c14784cd031630046e683930b56030c05f8837107620f440a8813125617246c5896b1bee25f435f87df0eee0bb46b2497d8cc61c8a4b5cb71051e096432f8d27116e5b3c6ef49138fe2085c4038df5031630043f38df707262dc46e68b212bae027c63b4807842e335c3fb87f112d630040608d6b1076204c40384cd1b9a00342e48c771b161aa414a9534900f085c4b58c0119ae35ac41d881301821fdc3f88df51b9a035406b85c926fa13246c547f7842e36cc403896b18022dc405085871226335c3fb8c7729f620a441a82ed2bf635923fbc393127237345c6836f0fed25369bf9492922709e41c780c104f631dc1be82ef1aca04a40bc8837102a05bc99e81091a4e0cd4415c1a90d11201e10b8db312d630045b880a11b9a12c4061882a8ff3025c03e84b301e11fce3e293148b9301f4afb411b823617223dbc11b0fe51e7608d87f88d435384a5346118eee354222dc0a111a5085e3f8821708b61edc0c584cd0c221e744898807051e197c99489fb0d42066419d93a292270a3c35495348f3b1edc3f8861108b613340c582170cea1e74403c98b100e50e441488350fc202fc6e548c3838a3d4c774931903fd1e763f8845b0f6e184414784cd0cea062c10b83770b1209643ce8829105e20cc41a8813123e230c4be83310cc213ea462d41f028113ee3928679033a13ea461c259051e2f4c5c58bb317d201f404f84b301e202dc45e833b069e3ba44628bc28f3b162499e9439184919d6147837d0d5224e4103872503d60902308c45b0fe21edc0c5821706ee057c48986110cea262c40388c328720e3c060820504f620a443e883505321e741ca832f2c0519d633a8611899a062c1bb87d51e7e18444a49575106e2054a1c8f590d1e319a308cb9f17d22e2c30882052872567c14f49138fe2085c22d87b70316244c33a898b100e50e441488351ad6230a403c7e118e919d6266818b06fa0a5435487210e4a18944c586e1129219d4aba8245100e20da489c18b0b1224cc4a689492aea20dc40a933d28723d64b1b8c2518ce04243af8f3f0ac2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31b2049c37f0f8616c41cc816709c6232c2c992b50fae15cc34984450122024c0c394668cf737642448c828ceb028c0508afc8c3f187c6d1460f8c1e49fa130d27f04c24e02320c7372bb117ae3c385ea8c3f33e46cc460f99f24e022f5c33127e5165e3db86408b23028c992450586ee2842281c67f0d062e4a276ca350a7511ee325872288e70c9c38144678142028c57443cd96ba1b4458743bd8d822e6a1b2c0470fb5041e0b48106812b0a4c04a430386de238a165c3950a090b1e1e5894484af0e3412b42af803e1ab2153c7b1121d0a1614396828507182c4764257825a1b2a12ac373120d092608595d0823717ac08d41cd8af20732117c773297508961b9873c839b029418141c7812e0c1a0cdc2a70eba009a0c1c03d03f505760fc93ab03fd04ee0128a472b4904d6314853a819747f492540458f120d0a019d2f9212e090200fc01f000e24e41cb8287040e0df42d98f290066123439680450d5e063433a82490b62119c23980a6806716cc0c6837d000e24e419a828705de081c1cb85b32ad613b400f8f290e2216c401980cb0306276434b819b088a1f141b485730276272a019c37d12720a1c967849703ba074cb30870b136e541a00fc033000e24e414382070e220df42d982ef0e5a0cd4ab58045031a0df4103839709da16c40c18249044a14fc946967f003d01161be8287040e1cb44468397259e125c0e3863103a608943f98026806716cc26a8007050e292449c837d026a00cc0ae80cb008a55e40d5c1e9050905761cb820706fa4c5c0ae93c306d21444000884b058e1acc14286072d55057649c833506fa0a1c1778a4c808b0df40038207050e0bbc49c8335026a2124524839709da1c444ec815d02760da411882c7008a07ea0aec5b10a7d00ce1be8007072e0a1c10380332cb228dc041403386fa001c103828705de24e409a8849072e26e452487110a82276484b813b06d21444163803308f504ee19a837d0e62373c0c7828503a64a3400f413586fa0a1c49c92cf092e18c40e987f30dad049e3f481268097429c0718fba800f001c1488135012a16cc025818c81531fa452840958d520b2a025c00713d604d42d9837d2caa0e6400482910096095c08c9699236e1c4451182d8809716c40b381890276025439689c7015206ac04083cd06ca08bc0259303023904d68b9837d05220bbc00387110b66059c2d88399075659540ae81350d52073438e87210cae19340f589f524f2090a09ac5b30e22001c1be965505220bbc4f589dd04aa0a0c42481348507001c38889eb05220df42d9965509ae277412a859109c60e6400485b1031204ec04a80a9007225ca12ad1b705b105761be9655073200240b3829105de035c52a8c5f0d520abc0e689c72b6a0da437082090c5e05742a042338fd6337a105cdd50da2337a003c5b3000e0632069c7e519c500de3f48a52800f16cc1be9655000e02dc01b80d30e2208cc33195a70b3e1fa43f28a511a66338c5be820b1b7d08ce01b8007030616cc1be965505220bbc2d88711137626b430d866b0c3e156415c853e800f00dc1be829101a61c442d99655000e198c39195a724fe12ac16c40078b660df4b2a83990b6206240c386e305220eac52480d3042626ec26887230e42195c0f5864d03ea512434b86a7232227d401389730f8a001c23c85970a0613c424a9313108a556403e88671fb23e3412a8282806f16cc388837d2caa00dc05b87eb0b3e1fa46ea8d2f19be36ec5bc820b8da20ef209ac67b11e2282a01bc5b306fa595414882ef0732002426a8711046616c45248189027600dc10584e32a0e020439381190c1e241428d855d083604d201bc3990b62062409d85b309aa1c44119829113ce020c01b89a293cf16cc14884d50e2208cca8349ada4fe0b62496c9f3198a030c5d2420b8466293a069c20b01aa0a441be839905de21241d5816701a61c444968c5f1cae56d4b0d86e0925b0df414882ef14a9224e32b802685b31fa43f28b7d112634ca119c7e90969082e1198625279a0a44370820b06fa09042d981eb2c1908ce148837d05de0a44388837d0b6658344d680d713ce1a9c52a892d031a0df42d9960d13ce595452485b1073200240c4812502760b641198a3285b349fc0f48077063e0df411f8727010226ec0ac882311b60b624d6c5b306fa0a44b068a4918be06341be85b1073200240c48e57027628bc00081ab135924b64968a578c5e281252ad28d0c5a4eb2529c7e51b7d29463f28dd8949f1fa43f5857a8fe7082cac7479d8142416205ec3950fe502e605e80b90f3915ee9c08dbb16f215ec6f342c18582587a526c397050e081c1be82af2526292e00f8e7317892766143820706fa27620e3c497038e0252524c0252ace291e33c957c948b1d0c5fd457b8b3e15ea521c57d060515be271856e948317f4b6e4a3f8aae4ed24dbc7e9136d1ad685780dd209511b62e792948083030c86340078b621ad42b98007008211b4afa8444947b42bc8d980e11f7d28ee8e78fd501c242fa51cc43f0dc128de0d59616854306a4150927c941f138c01c8a0f0105183e30794668fb74cfc92b87da807300f401c8516941f019403494a48d6b16c4507857289d313a435a41358b6204d251ac1cf0a7904d609a87271bf628ce276853a946318a40ff46b58f121ad24efc1ff13be) (ReplayFast.packedGroup 6 0x2c4a144c7e50af20e743574157ac0a055a0e6c007031210dc25e8007086e16cc1bf81cd000e10dc1bf87e90b3e0a242cf8579164a12fc2da88d710ea095c2a68b34851315e41ce8288897b1fa42cf8c7516de0dfc1b992fd105a12fc39e886d1bba164c465854d0fae34946b18737060512b61ca92ca886f1c3432a859b086d11363f286ac886f15e43f286ad082b4bf41cec81511b20e721e3c34f07550b663a28ca8831306242d9837d1131062615782d90fd216cc30d85930cd61cdcb2b84bf0b3615e42da83c716d2062459243c791b222e440a88d7267a06d468f42d98af212fc2d9965705b10e7e41e892b12510e7625f85b487031d7c3e0432b8fd234ca15cc32b2c5d098e194935c84c30cf4760423d825a055a104c437163e04445b141b582be1374183810d0369024e151839d02ce144410483812b6a024a112d447065a19c496e9570819b0ccc14681c512f603347748415043108561bf8366839b0a5cb2941b5aad213f20c4c1112ba904ce22684fc81e7347467c8d2e81270cb43ac81b52d4e065c0999442803f1dd47344007800e03cc049801f0b3e1fac3f28c551b7a33e46d48b5113920892049c00701e6016e3f487eb1b75001e02d8261000e0964147839701e645cc3ae801f0fca062202dc09301e61fa402d4093800e024c12c828f072e03cc3f291730eba098400f8189815e02c45aa8c591a9e342c1b9809f071a0c8414d82630e660cec10a90388127007c079859f0fca1fa46df917301262d4c6d584bd1485061e5a9933d1a1103ce25f8007030e249c0c380f30b66001c8b984d5003e4b9c05186b9073e02c483586830d0e0a2c00a833b0e3e35bc82583211a61061e079801f0fca1fa43f581870e3a37542bd867b0b26256c9cd413d8cc20cec3e040f3831245cc003828f073e167c3f480f3012602bc1bf83ab0af207345af8b69014616d446b88d911b622b44528823292619e4a6d95d905de0cd42ac82b9166a2c9409e812502ad07361bf92fd039a20b46e2886d273619e4aec82ef066a1cdc6ae83031a3d03ce3f2859f051e0e7c256875d04b20f1c59b8b27071a1fcc05b875d166e0a6c190836d01462d842d885790b6a134446c88dd10d62294409949301e608f410e82c88fe70a3c3ae8b3704b22c9c14d8321073e538c09284d181462d842bc85b30b6a235c46c8875114a0bfca4987730cf24a9426843c78b3e15e41e344d189a259d23edc773254912b63f2859f0af20f1c3564189803e45cc003828f073e167c3f287e90312024c057857918da117457e4189803e2bfc64182590fea30b20abc32102ad04f62d881890a8a02dc2564015827a00523dbcafb25de290c63540938f8616c40b385930126536c34984ea8ebb0cc4329834d2bb51cb61bd8335255d1c9e98b8e568e3b1fa43f58c7e8e1b1f943f48c828e072e3c3438c088d97028c576447b8daa11ea18ec1c5063a3ba2359c7eb16f51abe99e92fd18591ab63f48b7c830f1fa40c34289a67a4bf4615424582520e2c12441bf840e0a24ad28245000206fa33dc7e90fd62de233ac7e90fca061e3f58dfe800f001c2d98675030e1f943f58cbb0bbe32da0c3c675000e19ec0c38cf90af21fac665845d161d061e33a81870cf51a9e1bf854c8d2f1f943f58ce08cf7001c3f284bf003e306c2cf8579078e2c4a33ac0070cea1fa465c4675800e08cc06987e9003e30642cf8b11097e0dfc97e81cd105a333443688cb0b26323c3eb8737052e0bbc1818c9e84671fa411940d38fd2034a003c0070c1e001c320c5790afa17463f48b5288bb12fc050810d14860c1c2a8854f105e20b445388bb08b912d6341948a88bb117425a84fe89b304a419288fc896b19e432044a9a5fa0294ad4425f8b3a1fd20b7c1252ba1001e3f58007003e05bc62a8b510576367a0b7c16f030e097a24fc3730fa50d6e0bb917284bf007c00387e918ae2d4c15d8da082df007c00383910fd21f946df8c59040a05bc6a7825f17ca0e641ad83b51a150d6e00f8c5906da0a6c5aa826382be20c4a7d425f8fca001c00f8c5904f600346d1416f840a0e443c3833102de2f94aed8b550532057ca7d8373106105be1ca820504f60e440b08d6b018220ec602885f06da097c68581b900b900261ca878704c5001e003801f093e0dfc8b984a9073202bc13c8cf90676272400f80b10b3e1fac2d984b50012570c3ac811d02de2d9c5918b3315f60c8408880a3201505be9778a431ab63474190835a801302c42d984d90b6a236446e881510264bbc07b8009209605440b744b586761e1c386813d254a047428f84d903b225b2254c7e90fd612d463f8b790af609ec102859329da095224fc01f07221fa42cf87eb0fca37fc64084bf014609ec10280091b2a4a944c3878716f635bc0af92fd06e60734414887d142a0a6c3af8d30801317444af4007800e00240c3c37f095245ca004c009000e1f942cf801f088a0a5c1cc871f030e1e1c09e82638662098a222cb6109122bfa0c3c39102be061c10292fd06e612244148d592906345a0c3cc65133230b2004c0070fca007c0048ae717e20aec5c940098722058424f8c6516c2081497e8373105220d443e95fb2d420a646ac8125072a1e1c1988316800f1fa40038675097e167c3f285b3031a0e64004867b0126061c5218b5f09122bf20c3cdc50912)) (q (ReplayFast.packedGroup 6 0x1940a0496781860304662495f8b361fd2228c59b096e1fd210fc451043d1fa63f587e88fdf1fac3f7495b864234120c3c57d030d1fa63f48d6c928b0d34ab641cb862e0c641a681cb04a522de32f88b6921f1f9459b45bd8fca2ee20c3c12d030d12fe26e84be877b16f41de8ba291ef15dc362430b8b5223da123c563048d021e043830a8c27130430949078b06593a2bcd49f0af10b662c082d8900b0dfcb62455b8aee2012123c55b048d0c2e1ae830a89d705a4275401d8f8a007216ac2d523211b2e1a79486877b16f41de42f786fe002c17b87d90d32193c4fc421f8d962caa0d8c1b1205e087ca0a41b1a32a06c48ec44f9a426447c27c925091fb0424ae848ed8186004a180c28d0601238e3a287431b7d237602195b887071df41c148d7898635022c8c59120fa2e12464c06b2d2911460508450918f0dccad495729183139c4f1489d839219440ff4899881248a2025d03b0096541a442c55929691ce6138826d0c4a1ce2433d15f0a46487a431c1d505c12146158872d06cd212e90c852322ad045e2718116906304c4a0948038b9e172c3cb47ef8fca35ba359c8031f4510de35987ef086d1ac63f287e91bd51ab613d938e8b7b1b442de459d87221b442ce45bd8d862fb2276d2c309d90cb619686b086cf45cc1b385bd0d5a1fac64645bd8d5a0d9c01b82330b7a1a5a356c3670d5a00dcae287e519211ab601b95c501a6571435687e51626306c2be94fd102a2364413c0cf198d20262eb96ca8c5718ac0fb47598142027c60f43678eb20d9c40484d18fd61342404c75906ce1eac19547f38e7e2c72195c7e506551d661b387590fe61edc4f580368fe71d641b387eb1a262c8c15d8c288f6f1fac3f28d308eb322143ac87abab8a00da3aec1f9007638423acc3670daa1c4415d87338fca2c9a388c7e518591b563f28d16836b06d4b2d42e3866a0b8a2cec27b040a167406284b7271e218c430854b1192033a1c1c77516690d9e1c1837b006e0d9c2ca95c92c7e19ea1b3c37b07321fa43f286b306ce2df21c1c711006e0aec1c182bb0e661b543ac4383870627ac2de95c90e391d662d996570e191cce2d9965725cd1c4601b87e90fd61c441c1859513d61f64ae4963f18fe1c9e33c825584f60952388c28901521b561cc83b48d8b130c2da46af80fa130c07b46ad8732205a17dc4b71ab109561028254849f058409482fb02f2094412794d08cd70c9c1664655902a5b4a324d5a11fa5190602383da8c7301cc0a046198c0a53cc35d460fa3f644840a88fe28bbf18b40134145828a1dc22e8c005023107362d181cc8b8b0e4c3ba823a844b08949754593869a26a2254c3730951055e12b812d02ad0c061c98835124255d4b5080b7024a53dcaf0830088af16ac22b431d89c62412180c39b0639065626e88508327064c0ca887c837f154cb31413b8b4253a205ec2950276081c1cb837d037e02f44c58e7306021b544da457ba78a18722bcd2c502c61d24090864929860cec14b829d0c6a281a288c373040a09ec25444d58b1614621cfc39f287912fe3a28642897b133ca9a445d9bca505a22dc7510241116687a93210e49047e14d811e8897048495a43759ad657bc1ba44458b0e1a0c05292fd28f618e220ac163258a18141bf858f0f860e5c1438207127204ec288801d03161c9c404439d8ca2077498e42258c5e4b6413841898b0e116a0c3c321088a4cf2087c10f2679024e096812b1779016e02d8b1902222d2a02dc10b021a340201bc007031200dc0c38093073a016c67c87eb0c1e167c6a58b511b5204b43be810d24e6230446392b1102a209c46d830702aa03a42da405b831200dc02d4093882a45cc1cc818706fe1f0c01b818900b61fac3298cf904f236a45a884dd044a024c683422599f236a41bf836f056e190c417873710ae576433c88bd134232dc62a8205013e08a2049c0930eb2089476e4415800e00dc0c4839d8fd636ba0c3c189006e1fac50d4037806e49fc9c08cf90c8100de2259173006e061a0dac1b5105100de0c48037073a10541cc881704b21f9465d8c590576368a01bc007031200dc46585d10fd236ac08684590f223534096877d22d244940a280b4830f112c8b981890732061c10a8187082a166c2d987e51a160dbc15b87f5105220bc255887510ae095c6a783af18b2186404f865f052e03343928cbb0cf225da0c3c03706fe1fa40c38d09105221d412b854d1a99114604f8c308897062400385b30fd21f946d885df1b6510563f28b54821f042c193810e834f069c1838451089622720dac8bf24e506260038189097a45cc0da84150fd633e41cc845d097e2bec057828b161e12245ae44bf8b3615e425f85b50f561eda22ec57912d611744d344158af2269438e867b0b3610520dac189097a45cc3f58399134206d20d3c829034e20b20dac2af0b3615e425f85b511ae236440a88b90cf64cf40da84d111961712268c7e91a5d12f63f58189097e001c362859b086e12f42bc85b511b2205497e92e6897b06243888674888b042c08744378fca2dea144c7eb14410736096877d24e5069e45d81a6831306240e6828922e5069e0af81a685130a241cec39904290a2600382170b360e6414483b50fca166c2bc839d0d5e2c9c59b84bf0b6a259c12b439d8b3615e41ce428988b21f9414480cd088a) (q (ReplayFast.packedGroup 6 0x9433c83510ace15b40b3952d129e090444681a902320634962859f065e0cec0f5859d05121514949928c8513085c01286790b3a4a4c3b482888a3304ac0968bc68513009433c859d0ace157c2b681670b763e2428c957f09921bf4a428cfb17aa0a245a1459f86a24b8a2cec4cd0e4916561b0800105bd15f641a96a08aef0c8414d874519d915be1be82952b8d12b60508587098225ea1fac27f0dd9089e30086070e49064e1fa9277146103e6213803d07b902e61c9816106e6160c0868f37105220bc41688350326215c43688bb017e55d4b50951d09fe03e405c827901c21f4c2568d548173027c1b988c7044e0d1c2fd80350172211c33581a48ad70a8c1ca83290f16581a292c52501e6062c5da426b8b4a04ac4ab4007800e09aa2adc0071a7514ce0038bf48a4b001c69444d1800e31e2265c00715f1131e0038b408987001c6da4283800e363a079cd13000e34a42638d2f07262c8c06194c9106e20ec41c88151026200495884c30212043468e80f31a6258e4a1c8ed51a0e30a404b837d129633ec2e482790ca6559c67781290506348c227c77d11e90a0e2c585ad0876138ca8a8517089e118c14144c787262c8c68994c9106e205445284c30212043468e84c709961f8469844cb800e138c69485ad258a19e421d856f09560efc9408d070b0e52ca263cd130f3205dc69187752c7632341768cef0f22050c41844c3ac6e54846988d0713d630a40a4c373029112de5818c71165510be0398065085d11f623e8b3909662d2223ec4bb09622cea228c6a316c90e668af83992229113629e94270a7d10de33986d6834f04342c184dd0b4a05840d34399abfe4e121c3c23b00a61e7c7644367907a16ac480435b82224452195c5fd26110bee3e287c7004d0aee2c78386856f0d2c9c942b3929a31c2157c06907f50a266c28f0d1a79097e12f8bb10e7e2ee212fc7411489032e0658737119a47f4926425b8c92096c91b840f2421096e20994c084ab038c850423d947a03940768f8a846726cc60542238eea34ca0ccc7a72499013e003804e830f5854340867f189d000e003800282471b0c3688dd681a74ba417440cf96f21b045af40cd85160cbc10c40a9968a33e45a34087810e2b4204ac207050e0df427b95a50ad5021e0628ada806f1d0c6af4023939e03140608bf0802b021c23e400790a2008c00a837f117a001c1b34015802a001c2684023802a001c3db40158f562144003832b06b600541cc80230bce1c42011c00700461ccc2be94fd102a23640674023800e1b5200ac5bd000f008c00385b3145a02540918023002a33e42d98a2d012a03341bf80370b2a1f5c39b833b000e0dbc15b81810c862054440854f11b20bdc39e88f7098e311a04ac01506fe008c45e80950fd6001c587859d16b90256011801519f20dfc45e80370fb219e404a85950fae1cdc2d9833b2c1a09e404f94fd04aa060441780a910261aba04ac0d304aa025200ac007006e008c21b836f056e20b4436835b135e059c19d81870d2e22f41a9819912be085c2d880150fde0c0c39b8223142e167c39e4223a6061ef421f89be8333001c5114187800e10dc2d98023145a4b9c15d82888047001c33d8023000e19d41bf80370b2a1f5c39b82b7105a21b4145830305de1fa2011c0070cea00dc1bf8233004619ea091c7eb15f5034e00387eb16cd033600387eb18d502a600387eb19560bdc6694095800e1fac6654023800e1f644f5867904aa1c72003c7ab015202542d9828f01a60cec330818d019a008c00382170b3e066425584b70e4a048c33c891916c2061c17d4199a36e06642da88d911b6205441182b7047a243a0ccc95f0331001e29280068047025406988bd0b660634066836b015214cc12f8023033e088c487859f05360c842ad42238a662072011c0a901a6025445e834f051e16cc0c6833b019a14cc12f8111056219841118007088e04741cb86e304b607e4b2c808325b2008c01e881d121e0c8487c90ff21ee185c201947484bf048c12f81988447171c40187be83331f945b541238fca371a069c0a90d6215dc22696cf102a236411140a9812a034c10b80070152048c22640a9812a001c05481238676198409140a981520adc40a88d90afa033a091c7c10f7e4e8c3ad82b30332048a069c0370a42025414780d3089a22dc3f2844d012a2d1c8b982af0642095c096887b104a533a157c0cd121d034e04a87e50a420a3c2be82b7102a23640698223116e11446c14223819e02a2093c4cb1331025604a803681330e0c4894095ab8a025409395c5044602541578694812b57141118217055e025404c82970676149450084c310390266ae282b7105e215c3f2859f07220a5c19d80990a4a312c26187f4844757141118127012a16cc51695c504461a563f28aff0b3a2d82111c2230afa571415b881511b21f944134223ab8a025411183af0faa061c4af87e511ad088e2be95c5056e20bc40a885711b21f941c88099019e319204cc33b052e0dbc2be827b040a027c12a8223013219e40cf96912652166e12d83efaa5a4f82093c7e51625034e2cd86c4812b571422680d3012a0abc38682bb01510256ae2895f0956130c09382970cc6025439287270e19067634a819d0e9a0fba4ccc65f079623cc9f9498f852e56fa4c3ca03173925ee92d898e92d7) (ReplayFast.packedGroup 6 0x113e36186c119610f96261844f099636eca618dbd066e0f946d784a117c204ac1c985a316a209acae88da902121d7c0bf851b0f82050c956836287cb130c95e84d11a960e341f28dbd0986113c2d581290fc236ec5a889592ba236a4084821489a30f946de844f09860ca40c58be1072616ac2658dbb0f0e2d440eb87bd024a1d7cae8810d1b51132e26583e58986113c1bd858f2c7e062c0b194db119636ec5f087370cf236a41c985ab16a2043426c8d4b01720f92265c7e11b7912860c584c2889f130c227818b17c204a46a5832f098612846de8525089e04940c58be1025636bc0948d4b070636ec19384cb1e360ce2265c5250986113c092818b17c204ac6d784a11b7a2d4408581291a960e0c6dd8327023a43f21c1c3310f0e0e0c68844a18986113c092818b17c204ac6d785ad0252352c3e487e11b760cc43c387bf12ea272c29f822d0f7a17fc2b68c02889f1494261818b17c22d441c985ab2d42042c1b78249106e20e46de881510d6208c2c7816329b6596c0b687371b52027c1818cf90e9e31546a58dbb0d360c9c4e68ec91af236bc1f8878b1151105e1938ec887eb1cec93943e598aa0a442ec43b58a4a04445b343838a3e076c3df43398876058c3a784e30b5a163ca6d87c30ae61194230878b11520fc42694317865e0c5a199c58f11f108563af951482af0ce43df412783c21ce208dc7750c21026e268809b03162e3a04dc39309a2026c29294c319020cdc639812b002616940bb95d104d60424635817f0ebe050c17287c103da0d8a04dc013013631acb678829106a046c13a8c72823716b4b6788290afa04940948c370f0e14fc26d811b0e6e190a08dc3330f79026e009810b0562162c04d8c7309c60e4c2d5811b2ba223fc640411b824a04a44ba8787186d026e09585a50026042c1c995d119f23202009c4cb0b6a026c57e80130fce2bea04dc01315f616ac04d811b15de01f426283f515d21f8c4938afe8237132c2d687e315fe14342648af3133a2bc204ec5ab072642940be409b95ee04ac2d5839300262bec0be8837107222e4411809b0fc62bfa04dc4cb02c633e4a61873715ea2bac0888ca902aa14042bf807700fa0efc5788aef09924aa2009c1770136085404d8177159e2bdc09585a5013a132c57982bd018620ec41c881310024ac408d801315e21334093815715da113c57741278996133404e8af30662049c0ce8aef0ff256e2009c4cb18e2004c17e8ae915de1afc14789fa82372bdc56784cb15e60af441d880102363cfc57788ed15e108565678af715fa02742e482970b4a0dfc46582ef15d62bb41c183b282af0f2c32f94df11e6281a08dc4cb13220276265811b15fa02742da411b95ee132c2da85c515e9027657a809b15ee055c04e8ae88137132c2d6809b15d23cfc08d41579ad620e4958883711720734576839502ae2bac16c821515fd055e1ca83b482372bc46b5883b100231c4579409d95ea026c57b809d15e215fc08d85c515f9046e1c9828f04b22bac088815715da34444888afe813b0e4c04d8af715ea571457f87e10b022bf412c892f15d5026e26585ad01363cfc2f3409b899616b42d58393051e05dc25584cf099a2bcc5778af10186532421c88371076229445c880105fa128435f83e101362bfc3e18163258a163c39b86790d2620342758af506b25294454878b119204fa04dc4cb15e6133c57784ab018616ac2668af108720e4ca64883b100212841f283e105fa1b1c366807d1276027404d883910f2228441b88a5107e058449b858512ba046c57a88a90ee61f8457e82590f0e2bac40d8aec82370f0426f84e12966046c20b45e789962bc421d8af50bce2bfc3f08afd04b22bac08e8af3022212c488a45e7887a132a2e4c7e115fd16d60c58ace8b6716cc64087e118fd16ce3f187e7190516c607b925902d915162608da68a07000c0cbc297051616d40cb818b0a062b4404f80d7077a41da281c28b032e062c2a282970a06035c5cd83bd097248ea281c5032b164b12281c1970b660a2c0c58ba6832f16cc2a28291051609e40cb83930a06575c663419784f20a2c2a285b5032e16c42da828b1962028c2a284c102ee03541488279075202c458492fd105220bc41a88132d4203dc03b814f1e4116c61c9899d0b62575a2ded2c50d32058c302837f04a615d45034197851605dc06a829701ae16d42a28279032e2c2425c86c1018602fc861883b0992204c4918b0485ef0d1461a4197813e0e4caeb81970fce33120cbc3932bae4b1434c81630c0a0ceca618757191232f4b678829105e20d440996a112a2329417b934d032e4a922dac5b30a8a0a4414b828b04f2306c1bf92c51822035c25c86c10b4e062c5bf85f301aa0e4c4ce90c3181e1f9c26489091832303485b82530ca243442088f1088cf119c2d845b38fc615122d8c09f160d04e62e581388a8b0a2c14b8291182e330c2a28ce103162c3c5d18373013e02fc41b88151e6e05b4665810b0b3f232c2924545982e062c6618ba3017e20dc40a9439161d140e589809f183512d625a90e1229e05447d344b5896a44040a58fc2896b053c0a68f9886c71acc8a6435184be08ca144caf10d022d52120c503170a1a045f2418d8e062f820b3cafb096a2d42037c28b2ace0e5c1b1828b02d605a4acd802100da09bc031806f00d6)))) (q (q (ReplayFast.packedGroup 6 0x1a62350c18b17a11a66001882f114e20a441a818b2bf600345e786138142246a2f3c18f280512363f3848c827304e44c687968af31e9485e4559a18a1e948b2450b89c64fe2242c6a90b390666242879b0331121692587a124a90a0e141879b0f4e44a2141d1270f4244aa079c34713b502f63de89f70f7d029605285ab072602cc00180bd11961f9c0798283001a26c461f4283888e1054a4f8cab0c3a20dc40a828281e73074a4f80f2817b029405984850a161f84223839302ee312c657837d2d8a360c006831f017a2e3405f8345067e3112285c5ab0c3a20ec4008c710fc2360a242c0b3090a12363f08d94890b1f9c059428385ea0032052c003016605dc00687e106e6111c1c980a90426111c058800d014a0a0c41b80b30fce5a8409282752bf60d1424286a71b1112162c585ad09c625d43c58789258a058c2308f148507205497e800c81670034141850b1b2615e4624818b17ae0e4c14a80b31b2e0ddc2c48d810ab22e3404b8d7b091a163426686a90b3a12143908625147115e60598d9706ee1624141809f1b02062c2accbd7019205ca059c00d0506062c5eb83930b1e142c6c9861b189257146bd83730165142e14187e31b2e142c0c58bd7072627ac6248281001a027caeb8d808a170a0c00687e31b2e062c5eb85ab258a058c30286e31af613042c38613195a0e5c20a8c490d6e3c043368671016e065c139417183160034a618469023a142c67a8bd11aea058c1b785870e6e05c42cb839310520d14ae78835124e1562285c00d124e142cb67882d117620a441a836f0b06058c39b859719520d142accd1104f20cc496283470ab22f545e68bd3172e15143c386c300ee183c9e687be8ab335acb50828f194d142ea6183470a4a33cc5d58c850b56184a263ccf32d9e35d21eac10d155a596a168c2d102c50e661eb83dd11ba3cfa1c1c559252d06162d6818486db028c58c43478af2000a17fc0a31696027c62742cd8bce54aa114d4c91b0502ce5c68d80815335f45ec8b8d1b0500360548279001a2d1c0598b451a220b341a240a9845220ec48184c7001a2d1c0598b45298602a42348b3d258a1a6456b8393059a0d146888331068e1efc17f871503b610f45a18319024a2cec25c8398868f1a6456b80b3168a1dcc3c3823b167d0bfe0068b47098e4b140598b451a221c5c5a184ab066219e43df863b0e0e1afc361850b16090b36114883910f220dc43584c7001a2d1c0b1873701662d14a6180a908d21a6456b8b1706420a6c40d82cd0ee60db45778a0705750a3e092812907060d12114c69915ae02cc5a2800d168e57ecb508275068a04941c18b3e816702cc3f38b4281671a6456b80b3068a00343538b468167131c0068b47293e004c05983930eee1bbc19295fb02522c5c41b88392bd2215443c92c50bce0bfc33c8347067e08a2059c00d168e131c1bf87e71686527c009827b160a153439683450dde2c5a006c7e316861f845a2800d162e1abc59f84c703162b5c13a812b106e20e445c887905b2095c59e834506620ebc35084cd1e7e067451f95b907aa54b448b80ab27c2005c0a08362801b00342ec834506f61abc59f84c70fc21f8c5a28b4303160cdcb628ad7160a02cc59d400d898e09e43f18b4303160a3c14a8ad7160a004c0068b3a8d5f1abc3f18b428d5f2cec34c8ad70fc22d1426385ad1e7e1a841d783452bf620ec400837d167231c445e8b048d432ce456b801316761a8405f455b915227849e543458ab60d146a08b2903162eec77a86b1185e0dcc3598d3d2b8a1abc69a46b396521ac4617809f0ab6062c77a8bbb0502575c69b46b18ab60d146a0818b177616ac594949f13d634f469a84150c26324a1a2cb290ab60d1464986b1185e50e44148835031635ac5dd46b1868a324c2ad86b1177635ac3fb87e3106e34d469e88150b1a133435482951daa1c842ce80970c4a559c44295b912621b821a2c7e11a7e0d145908c2e868b1acc69e85890ab650e404f8681050220a44638835068a34dca64818b17751ace3f08d3f0ab6096467296d3105220d40c58bbb017e34da358c18b0ab51abe5c68d368d570f6cb3983d88d4711a4b1b8cfc8d33062c26345bb8b76000a30bc8e50c1603ec283843f07b5098e1bd826286935b3c94783488267161c45c810d09ba04cc43f4233800e185c11940078d2e001c3a28b7d06de596c4148835017e3762003cb691bd61a5c0038589267a20a441a818b06a20e4ca648dc48d2f345469987cd1a3e001c592818b2cb60d44064c0c91051185e0c580068bdf149430b8dff0e8a379a2cbc85d0605080e1c5816110fa080c167435d8bde165a134c35d04d1146e1978f528a0345d4280851b1f9d1a56a4a8d6c899704ac0968bbe8127132c0498d468cf71f8c3f38c0a8ceb2df43a18b6a8cd7042c088864996d21f845b543ad8b9e0eb2321c80927dd185e3a087431bd1088e1118d268c231f845fc42ad8e6a0ab40a045e78426028c04f8b388bc7251c2e9c379008e54521dac52502160ed216fc33505bd172632688928b6b45748f6814f1f9d1606051805a8aff22a408194a48147028405180128afb1aac2f14577822215da063c0c716bd147e0a18d3906c5146e2038fde8a03104c44c44e1889e0f92268d1a7235e148c89f44cb812604a45ef44c38c16174a250c6c11989) (q (ReplayFast.packedGroup 6 0x340a48c1d082e310a098c003258a19e43e185ad0876119498181970049025606480a9008a000c0068131016607341b796d3267a5b3c08583270b0e361c0b68d7d012e0524625837d045a32bc1cb8287040e13dcab3823f033e08c414c82c910d221c41018825068a0c8c04a85ad25d215fa116c045001a0734b69933d0b0e35f4b678d870a8e152c09880b3064e042c0548003071e030430e8ec91076362c40085ad08763cfc2558d9504ca360a0e6c0c919fa14f4098c0c9008a000c00681310d4633f476a8097039a3074b1c8cf3045a0b14adc87e30d521492116c0c9001a0114b1c8cf3000613343f18cfa839b027c0064131808a00341b796d3021605b4098809f189504c6022800d2da64cf46c1854b01520df40988345075e194c6ca82870d8232bc25c830a82630034022810b267a151cb1680a8819303240548131072616ac001858f2c7e02cc0b18751258a011400681cd021a3cdc18385c509b20d1411689eb0afa15ac621422d8bb20a4416641cd8006163cb1f80b3008a00341168d7525fa3104a4f81cc845b000c2c7963f016657140e6c7e71b0904c606480a9008a00340988ed5012e07347ac9639287235d462087e31b0a205c14a86a9056d073605987e10263361c022800d2cb60d0479b8c4b021a54846be8131068a0cf400185ab2bf620e495881cd1b16136405983b108fe32bc4e18d9482630bc465785d904f20a546ca84491b0503261bd80c905460ca42ec81310ebe08a63e081e705c104c605980c911960dec2a6848c8193003402280c9021258dc46580a9068a0e2c00185ab2bf620ec41e8801125604c42d684e3087612aca908d7d1e7e360c6ca80c30d82129c11787de8263003402280c9021258dc4658345015204a41bd81431b160e7c3be822d066e360cb1d86c1195e5b146ca40c981520d1400182290286232c10b8131019208b61a2877d01661e44192833522a108a600195150ec61d7c059858b09c6145ca8a85ad045a4f243198229294908b62c584e30a2e16b44ba8229a7321aac79f848c824316b4946855a8173559c1d4904d1c26036c74640a98006011400680a917b25b4c5d5963702123d645e880c9017202ca064c58b0ebe0cdc0bf92690f820b940f6851e817302a43f08bd88153011400680a91756232c5e8810d1e6e2e0c4f59521179902a6022800d06de4cf4085858702da2f344f5809f1705011600180450172062c5d58003015202e40c5898302c61cdc2c7837f105a1ffc45d882912420034b1f88cb01662f44086858309fe54742a784df0e5a2e5ca4d80c9068a153416840c98eee1f9c19287df0f5e1b3c364835c8173000c054858f019258fc0598829106a5a843f38125045a000c2c7963f0166058c3a888cb0e6e4b1433c837f001a0bac24d81d70c6a048434d8d850172311a064c0a906fe011441488352d4209d4afd8cf7068a0a3c05987e70a9a1492054c1cb019202cc4148835091a1f840548bd9067a08a20e5c18b000505c681a81988193000c0228829106a032413a82d9000620a441a80c904ea062c5ec882d1176062c0b8833703962f543968b9704a62e0c239c29103525372129c00d06ee20bc42b8681013e09f20e5c33713dd05c600687370ebe072a064c0c9042e11cc19b8253068a1e1c2ec81710f7d11ce001804505b3062c5d54253800620a4456818b04a611fc12c8bcd172e31c45e742538ad220a2064c829106a085c064822dabf60d12064c3310f0e1efc06485d902e3076c02e40c98f0e000c41488352d4204944ba822c808b20a441a8045019205c40cec275042d05c6001818b0192067416c40c98192011441688bb105220d4001800d02c6062c67c873702e22f4c0e5c90717a105c60018cf903160dfcb5081251a7205c41ca833104a61e140e54323800600346c5847302560c8a2b4c8350ad101160018045068a0674416886d105220d4006818b06061cdc0b18569abf60b665ea87e317b1011600185ad033a0ac406483310f0e1ef43df85ff008a16342cd85690ada138c2de8c02808b0cc41ca82b1001a042c02283310f0e1efc0ed82ef06fa0b3405882d9023a404216cd2d9115101163c387bf0f7a17fc02282d909d7134c21d42d982e21dba064c0b30006062c0ce80c905a31f9c5ea40c9833a03243f38d7e833b000c16884eb05b206742d684e30a7a166e198878714561efa0cec4eb0f92085c16c84eb05a2000c158882f114e20a441a869901660ebc198818b04ea2e0c5e794a7179a133479f819d147e56e4945859a8d331f8427542d98d3213ac3e4821709d620b445d8829106a000c16c82750d411a66168869906621e1ca77469989d614f63f080b2845b16b419887870a7e08b44e5856d017913ae16886a7000600341b78829106a062c054cbd9000600341c982751b1616b479f80a885a320a441a8003068a1a641688347031657ec5ec432383162f62168c699068a0a6c006836f056220b4436800301660c8c2e084eb08d20b446c344eb81661a641a28003056220b44368823105221d4006858b0d5e042c181886f0e6e058c6c585ad06f2138ca8a85d30bc61804482853d023217340cc804909d51abeae284cd031610ec5ec87791b151a6634c87c9068a000c414883503161abc6b9959d17991abe43a847f04ae085a34cc00d068a20b443683030f96) (ReplayFast.packedGroup 6 0x1abe202840f24491aae1fe93f706291aa6202915a8a9f153c9138fdb080a483a33ac675164d1a9e202922a8d074644ad180351f8d153e2a7920708123f2a2a7c40f0a9d14be297899285133f148f9840923dd059e0b380130d060a22351c10d02222b4a350cb6b02161a6e690810d164d0a3e14780128d330794ac482628d2b470c8e6840f1f7519b63c386f88c83126c9fa805c82e349b40b892ea8c7b09a40524637899e54ca31ac66d0975185e36880c5125222c412a46118b0615ea2efc287072e081c1be8a4a8ba3118c284457b8af653ea2decfbb080a470a2d7d1d72386100c8e4459b86964f8a2cad0d10dfe430a106c32f038a0832267c4cf000515fe2d380c3293a02fa2b8c1052c5115b629180e50ad7219c91f4523a19e423429190ba857f0afc88d430f844e546a0cdc34713f6197c802847b12ca1b4c15a93a303360c3c0ba4569a16a42ec20190c68ab742d40068405218e49b485d4555a0e6416c20190608aa30a0413f8c188a9f3f442008fda88b7116c027453da49a100c90c40918b16138ca5280910ae514ce3f183e48a5f1dd434a452d92ea000a21dc43b000514aea8a80028a3f0e0c27944938fc62f2a0bdc493091e05ec993893e8a2f45348f6852323fd140629281091e5913fe113929089f7133c21e44eb80aa54b446244df825a132c0628b9489530ea40a7438d998e1f84662429f853e1b4443088b3076103be06080ef11d2203c2a386e8856f0cec1978d7084fb1f043df84bb0e4508ae12c83af0aa901e64fd900512ca19b425d93f2803b01e400e861117f50076299801d171201e45fc949f09bd00761158bfb003a081413d824b0a662b742c4809f118e19e43408bf7052e12f403e89872ce108ae00e820504f601e45fc8533258a19e456e84a917ba571426f401d80f214cc5ce8503072e09f45fd858f06fe058c96282ef0e6e19e4302872d178200943b68bb115ba0e3414d83030456007213ec61100f313ac5fb833b0a6613ec5fd837f258a0e2445e867917622e741c886c304fe2b740af836f056e2e2404f827d040a214c4b088c71782151c1ca8078856f0e245d8853302c61cdc14889eb1a222f7415b8bc089f713ac3f18bf689d70cec299834717f62b742758bdd2c7202844178813114e13ec25584cf00fa2f9c07894a7130e24e45c444fb868e2fec56e84eb17ba58e441788a7052e59d433c861317cd13ae1a38bfb0a662b741bb8589052e198419d84cd08fe24cc3918bf317121afca1c88291066248448f892909f62f0226fc7e717ed131e317952e80f3248442d807910f91316264932e898715e48af40fba25e03ec26a44bb8e52177a07dc62d01f512ce05080c3096203c44078811106a2054130c2612991129e01e819107b1128e917923d0802485a0c8c58b032110462038403241d0f062d683c129490ffe4259202878b0ffc1e2400d88220032250c4bb00191236259800c88e71314006440f881e0032206c40d0019102e205800c881310240064407880e0032202c4050019100e201800c8803100400643e987d200321f3c3e70019104e209800c86bf18f4006401586be00521b6c36d245111a619a847285bf0dec16f42478ae2091a195c70906551146149845086a714d4397433386a6165207cc60101f1013e199804e8713530c027424f8712093a180c5ab0601119e17d889a8893460cadd825a886b180432040118022174220bc0550ee10f8e67c82168783162c2d6897509c65454319851725d6001430b43b1894e154425142cd859a47c21cfd3a509c6284a087c10b0252043c2a3962c8737536c10b43638efe27121aec36306ba0db68b3852324990d8e914835d8e02070218ec20706fa0e5c1b4414581fa19940a2833b2d9a0e04ac44145828a0c742188131099239e218ec0fd07fa01cc3df8331031604fa0a2c7c106620cdc08e81450b160c7203ec07d00190d162a4852e84ab24f40064121a52604820c6c241031901d623380a3181d006631b8075003108f611e8a3d04aa3eda1a0d02d068203b407390668683519451443238eb20db2185cf931f2a03947c342f1807a0a62170c011000a0b4608c814f85a2053c1b142d98d861282168c94106c50b36b108fd285930ef409583ba84b7096c21a800c8327460c0c942b78b0e165a0a7c14d029e3e5a14cd33f09860f6a137c00125f2516c231930284d30f8c006420d873609bc138820d27b609a214ac54929f50a3e085810d1845099611383de845f08bc8de42538b5e000a118d33d02164cc2117d05501d647da116c4cd0005073635a80e501d63fda098c4330a020032064c22707b902cea42800c81530f0400640a58a5a153c29540918122227a04ad067007e4452022c6a9099a5772006c0030316000c04a80c9015204c467c800d293e27ac27581cc801b003402280a9000602549628679014a08bc0988cf9016603241168c1d2b8a0bd461e422f86e6027ca7d89770a8e1ba4429422d8fce311a098c0950192011400684692a42052409884c6814b02540648045001a02942348149045a04c64f58c412d9e3072052c095019202a40068cf9026208b408580a519e508b60228003001a54840a48ca3082a30f20e6c0b3001a0e4c0528cf31aee065e08584168263025467c80b3019202a4022800d2b8a27ac0988393032e042c3f38cfa832f))) (q (ReplayFast.packedGroup 6 0x93c41f81610966200414f8cb91b7e185c368963b1eb236c41d887731b560f84454429f899e000c266807d09660a7c03a8cbb04565b4c6434161800613340b08b53160e0a7e14f963a82c316ac001812902c2133c25580a3119e115ca4f83e104d22c4c5888b0b12ba08ac2d684db160226ac29d424f88aa2c245a48b5f01460d1c1158b6116360dc41274455813e02846d08c4d068e08ac6d196d319fd112e2678003099a01f4255893b043e527c2258b2d0142350a225d5751076200425b95751076200441b881500fa12cc64a8d4f0da258ec7ac83b104aa1dcc6a283e11152351a0a5c14b203508961be8297099e081ca43822500661c3c05942db86fa05dcb6289550e16177a0c8d39903210a7e3b98289867653ba101c2031051093e14d8321049d09ae0948d2c847b163c22541338b5204a4852932c80a7081c4dc826c805f160c08684dd0b46057c095839304ea573c11d8053106e20e43bd88151172208c958830709fa055429381330bee00bc20283c50ff61d1a0dec39304d506e693b8640834b40e48d980df2141011e23180470a1250b20c5c2db28d505064a7818f028105960b2818b24661004920418b881a100c9114165a4364814203920c824711cc25083e48113062c0c685ab00db01f4376406181820d42014c67f1b55003e30186b30052464400786010bfa17fc32b865d0cb617a4001916b00da076c0f092d900c2153c2de884511f61f2c09186fd043a37fc3458c810f5219a4520823d01120a22091c6d3238101b6014800f0d66180c2fe85ff0cae197432d85cb22d64bd403689df0a0601f47eb8fdb1fb21f2c091406d83e652442d983ef05a901868c886830a9e51148f391eb080a3efa014c00f0c0217f42ff86570cba196c014806d00c2059403e8fb282cb135c0ed92d9034a11548b580e1037a05947f095eb0f521bf46ff41a59f1e42d420290ba80c317fc01481e1235a003c01481e123421ea432d865d0cae17fc2fe802909ae45ac0f981e100da06948ce8061213d06963e58dff0dfa466a036c6570cba135c269858d0c0217f40368063034901b632e81b90b960ba4014806d1f6610148d3406d8cae197426b85fd0c02134c2c6806d034b062c0d241b98cba00a430091a303c201f47e440298372195c32e84d7001e196c97a80292ca20a2c0fbc3971df100a632d865d0cae4bd42fe85ff005206e400786b30c02172c0fb829f13bd0b5e01a82d6853f0a44281828b09ae062c8b585b3040a121c496829f092a1b0c1054495a1a61f2c86a429f824637647c890b7080a0a7a243c4d7031645ac1f5ce8f04a31f8401141f789ae17f42ff916b0c0607cca4885b307de06c20efc055268506f67e091e9080a47b20b2d217245e10147f240298cae197400786030bfa17fc32d8029037209e40fb92f504f2135ca48818b08ba3a3c1388164834b4d94976848682cb154466f827b18fd0186030818b1259018613c8164805306e40148061016e003c13c8657034a00ac9c141a584a202dc13c81b90c0617f413886fd2922305a030c0b704f2195c32e84d700c206f2014c5cb0cba06e4007860304f207dca11865709ae18042fe80290cae06f413c81a4837b0a040c58644834b02dc0b2c65700c34a44138402b8b364aba014d22b242606848ca400f8bfe17f4007925100c217a432e85fd0c0607d4014800f0d92172c9758fe1005605941e488950ffa465437b81a5223e0ac400841658cba17fc2fe8029001e172c975860109e257fc27c400f83ea180c0b28fa9092a1bf4007806103be07d42ff85e907d6087442088450dba23ec36485bf0d1a170c98287cb1f69059600780e10929003e3638029287e07d47c780610d8e00a4a1f84950c0617f42ff802b2192433484c81650dfa1f2c10e884511f6003c2df40618d8e1254014943f0c0207d47e480e1216900a6001806103ea18047e492030bfa180403092130cb6195c2ff85fd0c02180c24a8061037a188c8b585e9230a485cafc86fd043a37fc014879b05d611b490c41bd83be468a030c65d00c2101424a8603231217f40fa86a707d6211447d821d0bfe06f4917406183ea3f3c0ef81f50d8a01847d946c5908212540fa86030bfa1b141f58fe08d8b07d47d440618cba195c2ff85fd0c0607d424a86c500c21b7489693a704964e0c7d5849503ea17f432b93831fd208741f5884511f606f636486fd03791b1603086c51fd600d40b288410dba44b49d3824b27063fb2364c4470cae1b1c32e84d28d8f180c35981f50c021a0c8c8849503be07c42fe865d1fa61abc8d4923902ca210436e9525247651c402546afa4123f4c202921e8b7b1b24906449583e207d4300865d08aa51247c481f103ea197430084550bfe172c97580032b760de4aff44558b7a4722007c44703be07c40fa86b30c0617f432b865d09a6464422a82131482125442086dd239a003c357938306fa06b2007c5cb25d65124007933b13f91abe3578fcd1f624ecc7ec46af880a1abca9291a488ab111c26985fd0b961b3422a844709a61b3c05886c68da73ee420291c68d9f0ba4975964712e51b368e88fd70d920ba407090c08d93488c2028fd68d8f3e0c202905e8d4f1a9c7f046c5a31e10147d646b38cba11cc32b85fd0bfe197432d86b3091a1ad63f08dd48d67000c8b5848d1bad1ac68b0840f22b1) (q (ReplayFast.packedGroup 6 0x10348e54047808e10d2359c495129d1abe26d8363087e196c01346a780fa3f8206fc06927c20fe406f468d81d6404206fd117210e037c80944078d1a101c20691048d1b444c200910a8d1743b420090ee87cf0f9c29ec53d24610f9e1f3924d007a48c40419417080e0194867923f0a8245a4a98868b03de477c06e907b08e22822345c407247e47fc0a69125099a495c3dd92550f4e494c1cd95d90f9609a46ec440b86761efa10cc40b239d015e10c8e5f00ad0f261e4906680af086402b83188aa3154459740fb81f6124a342c4e302011a0e85a90bb080242f2310d06720b6100483045fbabfe27f22fcc60f0de640b22fac5f50dfa1bcc92745f3892e03422f1c5cb0cb60eca2dcc4cd0ae5014e96c80528aa304b40948ade89031f845e54227844e0f6a1fbc3f70902103420092348903481c203921c888f47048e28407237d0f5e1eb911688233e847ce840d1f49102e8e3840323810fde9218411244d0fa634185f923210f9e7f3924d081648c2160c2c123d90f668ae91570806459a1ebd10f0806441a1e4d061080e41ca1b2c2e708760fda173d32107ae1b7c1ec85cb0db604c216bc4db09ae283a14cc217092e0dfc0e582d705320d94178805513f90b5e0e5867b0452282422e81f3134500d6134921e805b19ec01a8661092a16ec2a8825309b61c54b4786850b7200b490f91c901ca42ea01ac4950902158c2dd402d888e19ec1f481f30bc60b5c200867b03ea07840f685f32352464401a85fb05ce48fc310884d1122210c1e4802d0f6a13c483393b922290b9e3c8864705d60b9c25142d787ce100433d856b22be191c25181f503c207b42f991a923220b5ca1045b98cf612542dd85510ac6094c38a85b92d1e470c90480e521691a162a886a5042d19ee357867b1f9210047e7467b8d5e10242079202858347e420191e8857f0b0415f40b7816e268c07280df208119b6888910908064472334c4db0b75197632e840323da199e8ae814d222119768fc8657a2ce053488e4655a0e61eb4826462389720f92130c613114622ac41a883304c1142e26d850a8bef136c2fb413589b60ecc11e81348c2f181495d45fd89c616fa2fbc4950b750bfe17f93070e860c8a285c4d70a1517d68ed86e723b117ce8f691f1080247a22f1d1c9239a10048e14229845248249018407242108a6114921f080648da114c401081a48a2001c229000505e60bc800281eb03d400140898112000a2e9d2b7000503ee07d80028b87582c001451f8a3e000a022c045000513ee27d800280f301e400144f389e6000a262c4c50005129e25380028b7f44bc00140918122000a2ded6510005066e0cd80028243048400140198032000a0a2c14500050f061e0800285e30bc400142998532000a10ac215000511fe23f80028b7321cc00144d589aa000a2dbc84f00051216242800287070e0c00143998732000a2d6c5d3000516762f18002830b061400142c5858a000a21ec43d00050ce619c80028b1f1674001450d8a1a000a15dc2bb000512f625e8002882b105400142c7858e000a2c6c9910005162e454800289eb13d4001437986f2000a018c03100051546aee800282c7058c001454f9e7e000a29dd2c50005149ea4f80028a13237c00144fda6e2000a27cd2c10005136e2d6800289af162c00144c98992000a266c5b9000512de2db8002892f163c00144958b1a000a249c5f5000509b6136827325221c62243d2f127c9115e201915c88a701a48994431886202ca225c0030b5a02421f6c75f2d110ece007866684070ddc190829b04065b4a1c6c78106850cb6134915c800b4974002943a82b758440ad41cd88a61d720d2c1cd03490b6e26783ec85b310047cf429f80fa056a13ec12d09261462135c67b180e1f846044015a3020052071c26b01c2038c878426ba10603b484042598e864772127d2cf2d5a125a05dc0bb2ae9091603e8f1082d705ac0b4802084170b641054007800e0d4211ec00f253108a695a823d0afa134a112c33106f61d7c15182290bb1077648e87ce83230dec32983950cda076c1964179852e0cdc4f6807882b357fc9f4411f92fe09f203ac0a3189a027c5a4406d852e000c266806d016e030c03a80f5023e056439681610e1600c496280a3043e0c8c2d58da3048a2d220b0d48704e20d3c0ee96c482b3000c266811f016201b405b82972a19047e00184cd00da01d407a80b7099e0b6c4a78a09044903d606180c102ee2c246588c972bf6028441b881525fa3b542f9949f004501d603680c30182000c266829702ee17641c982ed161232c4644858705ea573c4148883106a5a84092854d065e0dfc4a28787071901b6267807d095624ec03684cf0006133403e8177012e0b6c05185ab2aea20e4411807505da087c135930704b20c8c19083b3023e354c3b982170212016c271819112e901d604b82db0146133c00184cd00fa0a5c52487c3100a058418f826b02b2056c10f8125025604242ec87f10782016a036c29701ea112c34284cf00fa12ac49d8297000603d422585d9099e13342558989014601d419185ab2aea01b413d88370026195462c40f5899e000c266807d09560e2c0948179107620e4409882301e209ac07a8161a93e0d1c98340f5899e000c266807d071604a40bc8837102a12ac41d881301ea03c441c882304d6) (ReplayFast.packedGroup 6 0x87411684cf141200c4293898904560a5c19d86610f7e5824a3c92f90aaa03742d74031845a087403680870b22069c0188023045604f44a9898e84570944496421d81aa0f047fe806d043a0f84116822b17320284568422b80da08b42c885270956090c0508bdb17ca1b442c483b1115e205499e8bad0fc208ac5f1424387222b6456d8ae708721b442d3948d0fc21dcc1448ae4843b090c04b821d045a133c1d7803d07b6114422a424381aa0f047fe421d81aa133c03e85691f1e133c1168a0901aa1b8c0f98ed90e2607840f68243214e11548008fff1fe63fc410e88651ff11156116806d0b210ebe26783ae8783133c1168a09075f01f406a8f8e8063035411685270a76164405880310cf20ebc5c38adb17b614445cd43af875e0f045cc8b7f2cde184a1e0c6d1018a40021d7c01315a2122456c434781aa08b42678e1b1c323e3c14b950d099a1b140588251125a08ac1d785e7025e3e5c7d1834709be0f04441436584b60d9409843638bae250c1b1444d89c6017e09a805e881304b424043679cd21a445ff4347850a0434088808701822c0216dd54b2602537a0eed6a11771066e2c481dc80f3066c14b833105b64014302807884230e4c1b382748337133c108828d0676066a108c65f099e11341088409068e04c414b865f099e295c31b434791ce182c2678383068e106c01e849309fa085c2dd8253028603542b681ef03811026226865f099e10ac204862f111218da204c65f099e11344448a0484230844267865f0f061022108d3af099e0842226c65f099e1efc2268669275e078a226c65f0f7e133c26b8495144e18cc204c2971409052e808814b1f090efea9c90ce87731f845f24375a0ce41842048f8486931284054879c8603163c1dc425989b611320d3c22d0b2200c20bcc48d001105b62c485871b450026004819d02da05e40d381cb17b62fbc25080a1060e1f844168bf11176058c27d8737120e2fa20d3c009034e072c5ed41a782da161c050817902da00240ce81cb052e2fbc00e84d7034e2fc446586c5175e410419380ed0461069e3f08bee82f305b4004819d09560d1c1c181cb052e2f6c5f884a10142197c0bc82db0c6e25fc5d786791fea0d2439b801d11ce401426b843b24e20cc459093ae82db00240e58ada81eb116c2e94009833a03d40d3816d0942368c1ba8da30f32002441b881508aa3b52004c2972d4209d4afd8125042e00246a1416d834e03d40ce8297072616ac255833f042e096431b816d0d7e20a441a89212d421f7c092877303090966255843b052e0e4c2d583011b4637646e380a1021a0c1c26c88291ab220d42ec95750d7a345c072825886031f842d58da11b8a58e43fb8959105233141808d56867f0a5c1c98f09106e20e440a887902da0cfcb1c83758fc2368219fcda31bb23b0417a833f1a2e21dc2ec8d5882db1e640bc845502da3b5412bc36f1a2d069e07a819d095611f45b08b490b0a069c1ba8b5904ea20e443c87e116be05e41d78b1b04ae2cb21bacb61052e10ec5ab827b02f217ac16d8b1b165a19e41b8857684f70efc5b041a796922d8414b80b100ea004c1ba8b0908f6069c21d827b077f1f845af427b96ae2d8414b817905b62c6c30c811d0e8a044480a41a796c21f845af863705b6197ca7f937481eb0e4c0ce84ab092e0d1c30d853b00ea19e434980f508fa2d245af84fb16b204ac13a87750b8a20dc41c852916ae229495885530a920d6449f845f0c960f841df842a81eb125c0ce861b068e0e4c07a8c4d18c6128427d8c5d034e065c62d88cb184103d60ce84970c3601d41bf84ab06e603d4402854d066a05b4414883504ea57ec21e8d5082db3b040b6810b19fd03d624b86c50c3601d41bf829702ee03544b9807704f6153407a427b86e655d405d883704f620547608cb0833b12c430f8b5d0c3e12c4255819d092e167c3348dc88b3f187c1f28587096206743118bed034e0e4c6e195cf0b3d187e260861e8c47067425586228c3f12c40ce84ab0c3e2f6c311c2530a19187e258819d09562d2424b87c90cd2366c3f3802f0c3e3682258c4b10c45067631284c1039618942588dd717da2d741bb8ec1105220d40ce86250962375c5ae83771d8220a441a81cb17da12acafd96a10c7235540928787030918e631284b109821ad46eb462587ca12e43f18da28b1f139439484d48adf07cc0f0845d04e1103e28c8d6102522ff215fc2bf23e90b6616c91550d523e8216cc2d90812103c8a94465823a4d4c1bd95f0888301a4210927702b90fce1da82d30d020a3a169c69b05620444350411796f637a40178c0880bf096c264800d086217f402f837909c6135c26d811708ca004421892eb06f214ec40441178ae61f0c404801125d5017e1bc875309c6135c8bf8115137a045c26d84c9045a283c09a843125b20b4c00685730f8e0bec0e5805f07e61904968852c801b38647b0800d1e5d0b4e21f8441004e0fcc010428593a6261a007c0d500de0e5c1428287040e39cc312800f05f60c7498b8de526d624e40f58e570ade4a4a142c37d01aa0a1c103823f03d624e2000c37d050e081c11f800109ee19e41cb82d3050909f6095827c880f0a5c2c743d7880e0f5a209c63902860aa4a6b441188221ac4006841322a90b6616c8f9c8d8b571430d80b0886b1f8c6ec44018802))))) (q (q (q (ReplayFast.packedGroup 6 0x72c0028079072236fc5f183930b561f7c1088925042e20545a9843b1eb236aa0b7c1cb000a01e41c881991b7e2f8c1c985ab16a605bc21d8217070604ac47e84d482df001403c8dab17c616ac1c98dbf0722037c5a98185021a05ba06fcdbf16a636ac5f181bd1b61018e0318005052e0e4406f84d703960e0c06a93650cc612f44bf927106fa06ac49c40df81be072c08e95890e5a378206fcdef052e0e4400280790cc612f40f18679016e016c35e80df065e07a40c1937508da0a0c6df8b5304664c1c7fa4183852e0df40e5890a81bf00141c8866303c60a5c4bf84bd0396037c49c80d481bf4a9c0e640b7852e0cd41508182800b02dc00281cb08b9001605b8391052e001421d84591412037c19a820d24fa05640c1c29706f60eac1aa86892b7a07b49bb81e281bf282414b811d00b6060c113863b01be1a343454227852e078c1eb862f075d060e807908301ba43c205bc391000a10ec05b833500b6047403e81791f2902de0c1864d0cc20e4414b8005087611640e5807d044e0ba405b422792e600fc058830b1056016a0c1c391052e001421d845904b500161c88005052e072c10b818314121174004817904d2417c85c80dd238d060e1c881cb052e060c16c8de5044d0b66002867a8307072c002829712e60c3c05881411312024c16c4005852e00140c1925d0bb610841cc4183a4ee0a5c0f1862f098e0abc0e581ff08220cbc0494005a4ee4be4113800503050ebea11947127960e664a78972868f42fc85984032171055e330815709ae0d1c19641578dbe08a418d82af02ae27043dc439180620e441f287e307310e461c88031075e134c2d5839300620f946d186c1299220f449587db0fbd0ebe018853284831ae405882410b2240721ccc1cb17c90e46018836d87ca0d663f387e31b7d0d5e3f18052867f0cfc37886ff23c10cfe8e786eb23a50c065af96371bb10bfe26080a12cba5482173c62907650a2629d867106b1099e13385bc84f71dd404a42218046156c7c7402380461f8c32241718cea1dac3f98b248237136c10081fd051613b2064c3cd0d821b0c58440958efa3532036c20b0eea0eea034ca0d08ce1ae202bc4cb22dd01162c38230801300c40648009087a01143f08b60808b00c40228009087610f4034400980ae0114004849700d9015e02280570192025426b858d04a61f840b88b60812b085c0e58094808b011402b8031019212542a783cb0cd2094cae28217012b02543f08dc6812b1f842e28bf0808b015c04a8031092a153c02286690ac613e4a9695010cc610ac22981e2812b00c40e58383012a135c21d85150b7e046c0b8c0c900121f840b8806d17e105c6004805700da0cfc10b406d806201b208dc05701921e640188adb16b20024095877522be48fc89b89e527dd025601881cb01921e6404a8adb16ae09ec2e2843d16b10256018800900d2125c036c61b0d8a01d48334069819200c400487e11b8e01b4086809480af072c064805709b6153c018843b05ce16ec21e8799052e02dc03483650d2a18a4936835705d21acca8f40698f3201a4a3c8170816f10ec1c1851f092608a433d934328360a9c0fa81ed14124e6417284a30c42216417f40578062015cadd811b005b00b433d81f3039611743418a09016d046e02b95bb0062072c08d95c502c650ec0bc864700aa047e2b58298823703240e5829700ae085c08f811b04420cbc177885909d6251208dc0c90236050c2659168844300c40e5829700ae0e5419782ef069a251418a8055230e07841a0411f83960a5c3cc8627023e1e449f7832f041a265c06a83ea823f00c40e582970c021c241cc949906021e4462f85d9082e25c202bc03101921e6408f8253052e078c4bf8725286608a40988479007a11744eb84f52686085c1108791065e015a110c031026208a401e93430e4a11e41e481c101d615aa08fc0310b76153c26b836505ce460c11440c98062088403c80f3019256eca1981e281930884079832d0cc200c409880c909ae0d1c1e982970676047a079c0790062136c21d847f05ce05e4144836306ae0d94a1194790b96055c0794357806249b41fc94490bf50a2603c803105110d1e018838300f2129c01c92ad1cf20d1c11340c9806201e4098803d019223941a3c1ef0f810cb603c803108920a263308228810f57fc043422196be0a24196834706ae20dc08588151a2a3b044658da11bb250e476a822118c50d5e1448347106e205476096371b4257146ec434780620cb421d8dcb039609d45f7432d9b8a0a240e5965b105220d41968bef2aea0bb4496432d97de57ec6ab428986ee0dcc6ec852718c5090e1c4811c845b072c0a1422b83964e649a1814309b6153c03e80d513d217e43228f8e843b0e549328652841b0d5c1e341a7896e072c01894a51fc60f8c7d182c9041a09f20b0d42323060b5ca81406d9b4602845b0405380a6028c04f8b5480a7028c62c4031839608b42678031052e01b410e807d00a6117450481610e1613dc0d34053872e08ac103837d00a600cc218422b816208aa10ec06d006208b438984cf1db2094403e821d048509464c592cf0161090e27b822b8b223e1210ec4cf006208b476c856e803f1e4429e836d07fe007c22b404d809a01948ab832d22ba4c348b34087a5a20962018c03100da133c03e83468063) (ReplayFast.packedGroup 6 0xc9c29285d90f4603bc281963b16b906864f588152a420f92077c3270a4a176413c87a310b2140c6b5963b106e2054630809f06e605240a880ee810b02143d487a3064a0c9c0d087e7036107062c18205013e231a0d8c5250bb2072c0d8821716da2ff446585ab10b2140c6ed861118e506c60e5879903620704465826b02561e643f0839304ea2dec294883710b2152440a94fb0b6507065b38bf7072609d40958859106e14a46358815052906c62e28ae3011221641b98b8e83431f9c2928d6116661f842d18d6f0396232c28c81a11ab5022636c8906810b06c43cc87910f5a1ea40428031052e072c19385d90fc202245dc40858f3202140e08663006248dc92580090e524fbca4c86332492123c91441c1892e00c40ee810f02f2487a042c6a5010a1ca401894990c8e1c6a0d8c7a30362149c18f82972b8a0dfc19283ab01620e5410f907a83631e8c3d6831f052e07041ca83ab069a25140d881dd29ae48c20e0c325042e072c3d1822d090204ac8b441b18cc649320d0c3f5120d060e85893e9210a0534846415d80ca04e684690b1029a421201dc2d7058200ec0ae93432bfe197410c412383c207541ce840b0f0e202a08fc1f903e607d40f0811f25ea07dc0fc811f030607840f681f303be38cc09184d302720a620c1c1f9023e4bd40f081ed03e6077c22e856f02720eec10b91db13d61e4a09cc1f9047a0ffc17981c10a4613440c1864505020684918411f83f207840fa81f303be194409c811f0016085c22e85230056008a08fc13903be048c269811e827307e40f981f50f6208fc1f7816304b607840f6845d005604e49d781b10bea026a11fc1f903ea07b40f98163041a52441be8939047e38cc504847500461a0a12dc1f903c207d40f981df204908ce8ae8fa3080a455a0fcc431003e013413c821706fe0bbc48681cb03f219b41ec814d0aa20b040858335176604a4675401f8862072c0ef81f90cda0f640a682c1065e0cec00f41f988624fa4008804d08624fa40338233283609e40e5849b066a07e40d4950b0f82007a119c2170022232caff422989ce16fa113d10908064442026c4310b5e07bc160804d0396077c32b82190806199a10cd157029a4422026c4310b5e506c0e593e903de0b0414881d907460fbc00895ff0aaa232c15c821703f6459c3d6804c840f111c200821883d3081c0f4404587ca0114292422387de0a4c24241fb825604b45c0809f15a907a682f9063081a415a0eec03107c207ec0f481dd042e2824293837f0fe20bc43104207a0d2100c82c41fb83d20f84018800f03f61804a8d83e100620dd40ee82170a4e1fc20ffc163042d07ee1f08031026107a60c281dd84d200220e9c4c90bed07363f18dc68387516c92b84648357030c1a84185ab8a085a0c1c7751259005618c93870b2600520b7c03103c5043e334949681d7181c1db40e5874a1b92044cd27025605dc3cc80890446077410888390d7e4ac40f186630c7a0022044c7991a661f9c29240378a4a00dc29280e505a6047487981cb01122ee2072c28104fe30b45908c9081130b4c08e850302ee092c06080d5210900de169811d0d7a00dc891404b85a604740e58297006243cc88a80eb01da03948088f972d1e421201bc03719e2012c03dc1cb06a1012e0b88d171a42160c25c80c31e02216461640378d2e072c1a8838b05a6345c2d484d8806709fc13c828102e20cbc01b80410e8600cc0e58bfa80830c7c15b8deb1906338c14d96cf072e081c41481cb059e0d4201bc7450fda357466683970406072c5fc4033821e00da007c42d0cf500160b7800f008200cc13c800503e61994148850302460224353400f808200cc00283e507221ae4195828703960674007844f0046430a020c033000a0f941c881cb0096010491b86fb248d012e1c8800507ca1bd437f9239000a00cc0e580418d720a1c0254033806601ec020416f800a0db2020c00507ca0d64020837d039622f4025c00507ca0e4406a80d70046113c2ca40418162001435c83e50722012c1408357058500ce020800507ca0e44091816f06b20cec10680330d72060c025403386fa00cc51b94250451060e14091cf0dea47420b7c041000a048c1c881ed1412052c35c82d50095052e1be899a809700141f287e318b1010600283e50722012c091807d1f72010438286fd0de63f5c1958fd88097012c03dc00507ca19941ac404b800a0f941c8804100f6012c3128391000a0f9419f91cf0dea474435c94bd2612084c8ea85e90c0e18241f491c1108e4bdc1e2404b80821c1438080e71476070c83440419f7a1c143808fd4800b0e440a581e3052e1c94020800500f2060c0c2816f04020cbc8cb804a830b0a5c0fd81ff033e0cd41978d091a9a072c5f1888f16a5060e14b814b00821f840c2818303fd061614b839102961c940f18041000a05bc1008183866a0cbc6858d4f03961bbc1dc416f886618240e99411257e4dd20a5c6630009038e7c489fd01d6052a031c0e30615012e14b804a8083001433182971492001403c839103c61c940c2816f0c0a4dd4020939d0ece1f1418e8c5e8083060c14b83910e4a078c0c2816f0c0a4dd4031800500f210ec10b80090082216404a404183960ee43d08040830b1dcc0c1c1cb0722078c35f818307720e4c2d587df125620f405f80088307)) (q (ReplayFast.packedGroup 6 0x5148af82cd04fa04ee2ec81d90935045e57187e315cd022600080190f32022408b815f0069045e08b8275106e205409d81951b320bd4686415f8002045c08e801902be0ed488a415f8d821f6c10840898002045c00c815f011200d20afc11704ea20dc40a813b02f606f4b698d0c827704745ab835b1635045e08e8253003a1a8c88a4089800200642cc80bf0256030c1c988371076205440080890ee6084411d86c116ce149409d82491bd1022626d8253056e02240a187dd0461022626d8253072a0cc43df87bd0bfe193c005876f0af225e2000c019033a065c01a84b901120e4c000809b16ce1f6c11d409b84a6158c2b082c72d2e13141f69689002211dc48b874b26ca08e434e86590676093c95288592c1100060cb8019006a12e404480bf106e20540ce856100020fb410f836f0a4900060cb8019006a12e404480bf106e205406184db033a1e64129813b022e06f4b698ed52872149404b809b0002035406b8ccb0da2432a09dc4db13d60e2404d83b5029102260ce879904a62b8c0e8801d0112045c0b183890e6e060429240898b06043426e815f0b320ddc25f9637011214944148737066e22fc09d87bd091623ba0e8c25315c6158c2b08cf9058e0fb4b448c090cf2149428287370335065e0ce801904a602940cb81d119f2095a0e8c253032e2b6c00e81d1175e0e2412bc7e317e1074612987e303022fc439b8162832f11cc2cc812b04ea20e4958819703a22d5c3ed927283a333e40e3c7e316c1065e13a8837102a11cc2b087e302f633e410f83ed04ad05ee13a8837102a1e640178dc713d60e2462d897d1a1902963cc825317da2d740958275106e205405281951b8502961298bed072616642ab856119f2375cb6985012ba100661298019014a05ec6ea8bed16ba0e4c2e281971b861f8429288cb1bad05ee0ce84730fce094c5f78b5f04ea20dc40a817b1b8a06560de802e82f72d7c2b0817b2d2e345408488cb0601029600c80a482f70dbc17a821f1b41029626d8253014a1f9c5f7812b22be050c3d290bd05da259a052c4db04a637545f68775055e04ac025809322be0c248f8401989b60a6c05287730f22460400c817b009607420bdc253180e0844176820a803300d412985630ac2067400c8c0716f202fc0958393042208ec41b8839091e379c40a92b12d2e13140e385f0803306741ca84db0ace15940bd819505460ca416585d904ce124400c86ab2c5d05ee095817b0421065629282530ac6158457181950fc20074604969704de1312052c29b09b6094c14c80a5180e1dd4049804b065e47fa052c19d006a02fc09588371072205495882b90422123c05242b989b614bc3ba805d16f214941b796cf043e379a14cc29b04a60a641578c070256030c3ee82b789b6094c2ac42af8eea48fa14cc29b0532136c1c982110afe14bc3ba854b00ba2de4ae785248537136c12984b90d820a6c05f80c3042220ec3b9880107620f842bc856a8537136c14c918124750a6691f84db04a61dd43be8bc915ca01745db810b05360a6402a877122290a6626d91630ad60a6486e429b89b604942b5923b222a0a660089132852b136c3c6428784a60a2c06a427b89b6094c0f2913705bd09be4f58916806b12dc24684db00fa00d48c18fd284630954264915e83a30cbc8f8405d872a136c12985e506f60ca402e935d03a20eaa117c28111d5087e264868e802b136c00a4035891a00d210dc031083a0b9a0fdc4db04a644547e9913722bd071e2a38344825b00c428640ed86f60b8a049c79104ca0d9c0768551042e04b409487e70b560e4c2078031052e149cae281c7043e30cc04990712092086c97e412d809607fc39b8551042e2f0c3f3840f00620a5cae281c7012608bc2c383350b2e2eca076c79104ca0d9c096812b15aa1f9c02581e3081e00c414b85272b8a071c0fd8093045e41c48248587066a03b41188ba884cb050c3c8916884b709ec40340f380f203cc0fb832c847f153c1b2421980620992102c0310e3507de19d932105f21f020f1c12b081239a20eecb69199a00743fb8dea838f125c36240d3a5b20d2c1a780d30b3507067f387dd1fc506d6269836483070eac1bf871f00a202f426684b70062178c0e581e10ca203e4507942319ba1dbc3de87872d0a0eac1bf81cb00621174015802302bb05740c140f9855e047a05ec4cd096e554c10680310bc6072c269846308de15cc05e845d03c203e4328802b09ca009c06b8676817b00c4aa984cd096e011c269846f0a76118c2b99453099a12dcaa9902d029e04140da826f09c614d434480bc836b4cd4a7c4021810201fc01041b18b4a04ac0868583070e0cf404496350f3e06d207ac68509e503be75f935a810b11cc2468dd480970214077803108761e8c18f87e1052e072c106804b064a0c9c07a8cf103621cb465040f5806210ec24b84fb2b8a058c36282f901ea33a458a834919cd03d629d869f0d26058c07a87510b9200c40f1862d076e0f9a0d8c7e119e2120459b8d5f0b5635ac2c1857b106e30ec40a81c724f9012e18f8297072a17641d5837f009503be07787e70fc206861928327166635bc29281cb11961cb45e38d5b193a16ac08685831ad615ec41b81a1186d03be3f3879903960c9c29285d904f203bc1358ae30a76232c42c85030cf22fdc0e08b8e81df) (q (ReplayFast.packedGroup 6 0x2c0a781f303da27fc344803b0b7612540028a090296028c00690108077002c0a781f30006072c0c183971c66008c0ae814e8007002c0b187b1140e00040b187490a1a0dfc24b8002801b0a3c14083b4801700043df8059007614ec286851d01120aec005800c81131e0c31981f8801b000400787c100b200ec1bf92af0a1a14ec28e80730eaa0e240e584970f861efc0d980b10d6e0ad41238671014e373c04c83a306d20034b428e990b02022471540998f7e1f04aa9829d0a6e048c21840598002153c079403b8f7e01640fb81b500760c6c0fc403b80b206d450481f70132155400c89390522048c01d40998f7e0164a3c81b4810f4e8c3e081751032006483a83f3202101663df87c1001e072c02c8143292e07e492b81af029d016600781cb27461efc3e080592d0a1174a3c84f3035e15a4043802312720fba043c1cb2b8215a40ba872d0045016602c814f010e495c298843080b34e6429c88e50861003e000800f0f0e1efc952839f0002003c3c387bf254a064432d87bd00b2076c688876f06c6337202cc001001e1e1c3df92a50322196c50387bd072a0e3410e876f074e125c001850c801f00040e5800f00b216dc24a85bb0a9e026422e9183019a047c06b95310a76026a04cc0010396003c02c854f029e01cc04c828b01ae035404dc02321960b2484640998002072c007814f00e601642db84950b76153c2ec955300a225c40c98011023a174406b80d50046156c0d340598002072c007839501320164018850d052e01e4162866102ae234422c92770165026642c80b080b3216402c4089829a413202cc1cb00b2042403982170d72006483a8167031a09d441b88152a420012039ccf90485016600081cb001e053c03b801b0a76058c2868cf9071234443aa93d1095609e40f980390b220e4caf98074807340441da8035a0e61bac83b401b842e1ae400c9075031a04ac80d401981460012007c019001e199401c40198002006c00785b700f21e9401a807712d610942148859254a0224ae18169020a334418885bf003209e402c87c3092e0dfc123850e80b31e9406b80050046432c1de80a30175006e000800f0b6e0b1400d8065254a1994ae192c9143d006e000850d058a003c2db807900aa275400d8073141a4b1a007c00100aa0e5420981df00b2026416283dd001d006e000850d0282015402c83df0036001204cc031039600d40ef87a50132183c04480c900fa01747c78f9719f20434142409981ae022614581c500550176011807d1f1d00e602a803900ba1efc18881fc80b30e5432d87c10f7e182c186805880bb0174301860d0f81017642c81b6807300d402a800105460decade817f0bb20e5401c85b707be199402cc6ab086100e613c826303720f740f3804c806b015420b82250169006642c85d90539005645e828b0d95000626d8001002a085c1bf88bd09b6000402e801507c60474104801904a6035406b83bb1106422200ac039006a006426d8001042e0dfc1298015096e0cbc17785030516031406a80d7077e4df46f9401589b6000401a821706fe0bbc14a84db000207fc02e855707361814394876d0c8e12dc9f786330262022402c8019230200d412983a9050e00541dd88832195022602e8035072a006426d8001042e0dfc2ab839b03fe094c2b385650ac2040c184841703be0eacb4b87d080bb00d426d800103fe085c1c485d900ba0a8c3a884b727de191c02c8633093609ec09840398032136c00082171b9200e468783890fce372a01cc00109b6094c5f48035007220a441a8d6b05da32fa01cc4db00022d64085821705ea05246cd89eb18b900d600c84db000207fc39b821704a6166401a8dc917d2015c5ac8d51072605f43f388371b9621ac1c483031a1d00d612984db0286006400081ff042e166401a83e30712082408e8089007245b43d9814f096e01dc04c8bfd1ac2103c29283930642054a04cc4b90d824462044c4db0002085c01a838907c604741048253028600642a88b6d097212dc86e403989b6000410b803507120f8c0ff873704a600e45f98bb312b62f0a01cc00109b6085c01a83890aae0e6c33c81ff0e6e0e4ca648261106e21ac01c8d030606351a01cc4db042e281c00540358032136c2ab8001073619e410b8253012614bc04c863f04c20e4c12d822f13d6252200cc4db0aae00041cd8679042e0dfc1298009030a00642a680930132096c130863e8003136c12985990002002414b8019006a024c3ba877d0fba2f2413a80c3106e20ec40a880105fa095404a86632b8a12146b88c3928722cd201ac001052e002401884db13120cbc2a685d9041a0d3401a8663097a1c8c4bf88c319821d7200cc2970062136c46a813d065a1984205967509fe18d2000c4b709b6094c00c8001011233e404d803500720cc40a1827d22bd00e667c82530aae15848f880a5028a457c166827d0072089408c931701fe42f428d8022814b136c12985612d2e44540a6915f02be1e940a080c50a06268a04dc0890002006405287e3022e33e41298bf116c2345c09583932b9e042c0b6809b00fa07ea08bc4db04a608940a1805722bd022600c825301120e2408b80a504ae0e243cc817b032a071a0bdc3890399045e00c8089000200d408b812b0186057e26d82530985045e19b838904a6007408b810d222a) (ReplayFast.packedGroup 6 0x52dc203404f801213c404d81590062123488a800100621434052810d014e004c027809b1412002424684f1001e00c481a8543284605940f480050d0e014a053c04f0136029450484f102b2003c29384510d7a4e7402dc1a905bd013e052810d0222026c5048009091a13c40ac800f0062013c149852704ba016c0b880a9241d013e278803100120294246809b141205644cf8323009e02da052c09b014a508c317816e814b00c404d822309061a9400484f102b2003c0b781cb08ba029435e848d07ee06ac1a340a5852e003c19a872d06f60eac62f867c8147003c01880b7164a1f84169409b800200c411f409989ae0b6a049c00304c902460188a04811b067c15f402f836200ba044c03108b1021e001850880f7000c049407980061e42039c39312d101ae018897e80c3125c1d0405d80122fb202cc0091b91015e018872280a300246e1404780123182020c0091aa900ee0048cc2807300245ae40338012375a015c0091ba900a624b8794804727ac20a401f89ae4c02007c0010a9e003a00dc0010259006626b8514802b00c4090400f800200c416280f2801b14ac1bc83d108321dc407a400b8562000c08e86bd00160b4c00681712245003600682b100160b4c00186bd023a5b3c417881322461d0c47185ef00f6000c15882d3014204740d18503001e02c464182812011003e00182b10a06338c109804112710036158800b05a6000c35e811d1bd636b46f48b6b064e161c006859722060cbc6af400d85620b4c6d68b6b000637ac193811d001e12b4006850303960182007c00305620a0413f803318de24e4667400d81420bfc875900900ee0cbc0e5812f1f11002e001800b001a16240078187002a001433f859710b2356a00ac2b10e8200a42f7400f8b124cf441788a706e2000c0cd80050e82184c6e2400d8016000c5b487ed16cd002e3a2811100060ac435e811d2245000e19d8001001e000c67c81cb001a005400585b72d0a00042db80d5058a00c402e400b8002000c1628031001a003c00a822d01ae072c06a8cf909a604bc0a285fd084a183c002802301923e3c050800b21610056000800d0006072c06a82c5006233e400a85b70032170c06b841f083a053c1c080050046179c865801b019100660018cf9042e000400182c50062003406b80150b6e072c06a8cf9001e0014011827d211e04e41de80c902124d6c9e29520802b0004006800303960354162803119f2006410b80150f7e008cadd8522802b000400c800319f2085c00a82c5006200340e580d50f62525c00f85130075006600180150ebe138c16b82e104b100560008003058a00c4269800d09ae1ef43e089630c4e00542718a1d06f216b435780d70932238200ac00100061ef44b187c10c4e0bec0e582c519f2003c10b9497002a053c2da826909963abc0238232802b000400187bd12c61f0431382fb058a00c40e581f3017a03e2006c1cb001e003498b88491bca005422e872d05a10056000806f1272000c00792a50cca570c145872d0e52014414e809113290036000800309ae003c00692a52b860a2c00a872912c6554c25d95cd2bc50036000800d12720e5c00182c50062072c67c84d7001e0a2c45e801500a200ac069929325224a7c0e485c307360ad413e8127017a08ca006c00100060b1401884d7001e08b4271800d05ae0a2c00a9553113a10da006c0010006003c11684e312720b140a285fd042a1094211928b0235000e007800300f200349d1801900720e5c145872d041a02bc2e388490b9a09b201cc001001a1efc00c800f00060ff41a985b700f2073c01c89d1039658a40a181690f06008c3e1849706fe178201cc0010032000c2db8079001e072c0978df901ae432c06484e1003702847fe40198032072c01c80d5003604e201cc00100ae00e40018019029e020400687c10b6e01e41cb828b0e5a02bca7880868037000402b800d0f7e006c3c180030032053c03f808103961f0403c800f26e6008c3e184970a760dfc1c4824701a219c414e81071da20e8c5124057801a1efc00d87830032072c001807912720aec06a803a8073000400687bf00361e0c00c81cb000616dc03c80b1131624e415d803a8037000400185b7001a1f0400c814f143202049d187bf11e6006c058818f26d255e414884ef011a01442dc401b8006006400687bf03964e8c03c800f003624e414895e301aa27fc150803901ba04e200dc0010396003400185b700f2003c15a801b036614ea00cc001001a1efc3e080030b6e003c08e95ff007e072c16e872d26e658240fe850305220204ac481011bc200040a281cb00e616dc03c8019042e016402b800480b3072c32280c109be090202bc0a31ff9006600085b700f20674b5c802300323fea01dc023027100363328002801705447f740038016000c330800d02b20474aff81c306f6072c00792d10ca24abc01d821707f616d4119826900ad00ee328866125d6003c96880f524d60882006c003001a0164007803b03962124145805c80b3002c32d800d001e00ec0e5822d00a240b402c84cd011201ac04c809b2a5a24e406b822a8137003c006800b0076072c116865b205a014402c84cd011201aca7c4099825e53e2044c001027e029c2438575087e134a02cc001001e072c2dd8495025e0d0201dc06503965a7a006c0010006)))) (q (q (ReplayFast.packedGroup 6 0x14ec24b801b0a42000c02b8e6d019a03dc0fc846f00850016002802b800603aa002c003000a10d401540058036169415e883b1002030c01a825505fa002400240358006033c01a83770d8202ea01ac003019e006c15e8837102a3b04002801b057a20e4958812b0fba002431e40318d8202fc93380728037000c00d402586de049200dc035042e006c01580bb00be0ddc0e5810901860e4caba8b8d106e001440a81d328723d64b69808d015a026c27182d7023e222a00dc0eb003603cc21a87e301322df200dc177004a092c06a838f13e6006c14880310cf202f40e980850b56091205ec117000a06240634031a1521b9c02b90aa804b05dc00d80f105d602f414881290062030c01290a9228e4c5c5d04025817a0a4401280f10716006c25c80c30b5209140e9800502420984068800708d22c9205ec0f102ee006c09a8939027202f42ef4139852219e41be89390e5a13dc0d69661012e1da40f59687110e376209ac7e319c503c642c8614803709e4140801b01e60df417786148037006c075c1cb0211006e13f8279003600c66ec8cc5072e1cb468a820316bd006e09486f304fe1bf4382959d018616a441b883b107220544008823095e1294002854b03a601f4075933d01e200c421d82d7003611bc7f040f180fa04340aa40eb8fc62df205bcbef17c62e442228ae4806b125c0e580350956045c33489eb01d602da01ac1cb0a7619e401a802b016e017c0518261018602fc029883b13d6074c409808d00fa027c0784035839600d44f580eb03a627ac0e581630e6e14ec33c800f026a2d7c5728013072616ac0618281048904d609a8c63172231b405f86c10afe160c08681bf106d04d604f8373050204e40898135003904e66e2813580fa04342d8411385020dcc04f822f05ee0932075cdcb16de2ffc63a8099872608ba01ac53b02c6181433c81cb0f86125c089813501d6008c058930727a202d4337803500de0264271872d010d00d6107839704ee06ec0ed8034826b372c5b78bff04c236c2075c05701d6072c49680d5219504b642c813e81ef01f407b8be315ca04240968023172103de03e817901ed04b61b982810a8903de095839704ea027441d831f102624e498380f704f20a041d5837f01e5049e2218098824b3b04a3d8612801715c42494007800e002a022c007008900de003803680d3001c0344123800e0682042c007010901b6003806c819f001c067400180021742090c0070a15047e00381348237001c97a4119800e12c208bc0070339044e000850c8213001c1354107800e062a082c0012d71040e00382c88203001c11e40ff800e0ed207cc007067103d6003818c8193001c06440f3800e16ca075c0070415037e00383bc81bb001c32240d7800e06ca069c0010a0d03460038e58819b001c72e40c580023c52060c0010ce5021e0038086817b001c94940bb800e37fa05bc0071be502d600386b68167001c35c40af800e2cca056c0071bcd02a60038d60814f001c60440a5800e2f1a051c007180d026e0038524813300042b94091800e2e3a046c00718fd02260038b0e80e3001c5bd406b800e2b8a02fc00716f1015e00380d680a7001c1f24043800216ea018c0031a3e1cb4666401f96be2d6c5a9401b800e138c16b805e801f001c000800305ae138c21d92810899002600085b6800f006c396800100360a3400484bd0cf20094021858d0cc6003c01880531092072c9cc814303a613ec334812f04321af42ae801f085e14e49698199063a4c1c00390472cf6400a029c01b038a002414684bd0cc60cbc42c875c803700243318031052e12f400d8669003e0fc4048401b8002002414b84bd0cc605bc0e5801b00861634007822d00aa0cbc2ec885905de461c35e875d09d60d3418880710c620ab4089805300ae413c025905280af0004021822d10b20cbc0048663052e12f42ec875d06220bbc0e58055230e1634007801b0d7a05bc3188071069a0ab408980531c22080403b836b09d6049406f81dd000e0f5480a866b0145014e00080090b1a198c00793070b020a0a027cc5f2931010e000804f006216ec02180090cc60a5c25e8057003e03ac31794de803f00243318031085627c400f404f800200c428680090b6e198c2e785d70bba013c149828d0d761b84102404f8002175c01885bb0012010c33180990979010e00080090cc6003c01881d309f60e0c29f8043009e173c3c4805305260a3435d8a550409014e000803100120e0c29f804f0e6219a42af855d0a3e0fc427d81d30cc612f4048831d2691013e00080090062147c1f883830a7e198c007878f052e261404840438012198c14b806a801300042a7801b008602c442c81cb031e253c09f80051412003c018807d09423e8400481e3042d002602180b110b2072c00d8009001e00c421d801d025235743f08d5e8087000401882c50396010c22e807d0012006c0078031000a12847c180a10c91010e14b8089003600c44b9800502b2128405b804300ae507410381e901ba0d1a021c00f00361af4018829712e6056400481ed03ea46440d2808d0096347a016c001008611ac05640098012014c02780310059002604d804f0c9a13c4018800924da508ca2482e9091a57fc4a7896d03e225ca04dc0010a9d014e000804f09e2153c990404f89e2026c02786df007a) (q (ReplayFast.packedGroup 6 0x20642c880b10ca900ae0038005004a0cd41bd800b0396018439680df009647ea012c01f0052002c01284d709c600b404085bf003e19a43b881048053000c005802b0c86000c00f8029001601e429d876127de00242ea8859016900b621280428057001c00f8029001601e41ca87290396232c1bd82a30eca0ca4015849b12d644dc00b816909ce08a4460805b066601a4016802f8b2203d483a4029801601e41ca802506f600a424d8329005707641d54029801600941bd8079072a072c4b5805500ca44dc184801702d2098c199889703ca0832012c0032a0600f2005c0030396002c0198395004a00a44b5913705520cbc18a81d903aa098c40f86bc8053000c01281cb001600cc1ca81d728be1af4a81853b0c0a009c1558316804b001c0e5800b006600ac0eb801f00761324214841f005e14ec33c802915be2fa45d9802517bd00a60028007039601dc025851707520d74014402f800e000c0844029805201aa015c005003e072c019896b226e139c114832f2d2e109c2128117261d002e00f800b0b16107c21d400b803e072c017802b087a107c00585408057001c015402f80060e5401786bd06f6075c19481370d320eaa017c003003e14ec21e8605083e150424981370e5656243b6826303ca176200fc0030396007c14881ef03b207cc01b8395005e4c4418c834303be0b5c01c86bd2a0614ec2be80868073032c002402f8006001c01b801f03ca072c01782d70f1605641318039007b000c35e945f06fe17ca017c003000e00dc1ca81cb003e0a2c0f981d903de09e40ef804f075a0c6cb138313009a0d8401e929d07ba037c017804101a6118c91d4041800e000c0e5803982c60422017c007005d00de0028007039600cc16b801d00961f9c003801f0522072c03b806b093e024200fc1cb003e0b5c01981cb003e0b5c0ef832f0882409403381e1010600f40fc403380f6001c00280030eea18fa00fc005000e072c00e807702b200cc3e4837f05de00dc00f80a5024617043e9809b06e60cd434481a9012100de0038005006b1f9c0354033800a012c003800503960074009803302b200d43f68ae6806b001c0e5801d00ee04343e9829f06ee0dcc41080371726205419a8307012e0a82009c007000a072c03b806b014e0ddc00940338006001c002815903960074158832702221d0c35e910303ea0cbc893835f00d61704052402f88e6123402e40238096001200dc04b2099004e02587d2801f04340ad8906800f00bc00f8013001e05dc01984c900a6001c06a83930e5a26c404d40078026003c00f802f0066132402982610cf20284061853b004600e405880350036001c04d4039800a012c7fb403583522062011c01f005e00cc26480530026003c13086790a76008c00383350135008e00f802f006613240298013001e02840618ffd0037000c0178033003e13240298023083a006c35f817704a202c44a7818f10b204b42e1806d0206024a019c005001e030c0258033006a42bc01c803b89ae010a01cc00f018600e4aa890828073007c19a80fe806b00bc0048116806700cc004802e806700140018177001e0354025801f00260464029898b01420984825867907520e9429d928301e60dcc1c98b8c805f000c00f8013001e05dc246807d0966014c24a802f08ba00cc01a811b02023f643ee8fdc806b00147ea87a11fba043c0984033800605dc007802f08ba379406a801300fa007c259805300de00cc08d8101038100ce0028e1b1fbe1e843d38fe71fca23c4218846301a62392017c07d001e030c7c780050006004c03e800f0186012c0778133003e42c4197833503ea02a404d8e63218e0b5c08581af02c2056411340238026003c06185a90b0e028449a882f107605cc19e94c88037004c00780c30b52245417e833d116a20fca644013803e003c0098053087204642bf801b0191004e002801f001e030c1c980bf0fc220ec038885f13d6004c00d80c90d5a022200dc005003e1cb4176809b0dde02ba007c00f000a1f9c01c400f801e008c002400f800a00bc025801b0012003c03e87e7013a04ac02c4031aace0ea478d401b803600bc0b1874f0a761f0c058807501ae0a2423080050096135c721904d018a03942738e56805f00140118005003614ec0b18033006200bc04f87e7008d00be002804b021a0c1c416802f1046074c14f4031800a012c03a8030806700143f380508063000c058810d2022041c826402f800a16ac4148835265a18740d88cbf05da3542014c005008a0c9c04d401b800a006c011c7e7000a1f84019401b800a012c00d811700520e1433c801f00a6008c2c380a100760e4c4698d6b04f220dc41c82ef102a21e40208ec10eee04a4944401f8fce001200dc0050fc200143f389eb0065001600d8003000a1f240e5801f17de2d7c13a802f106e371440a88cb1a2a042c17a81491b4227ac631401f800a14ec33c81cb0006007c572803113d6008c5f18ba50b0e028415940318006072c00f80a3006a002405b401f806a002400d80c30006001402f82bd1076200429d867900621b044ce8095003e044c42c8c5680bf00d4002853b0cf2000c02f82610012014a01ac01b0b42000c0428269006a04ac06182bd1d2620e42a9896e806b006c13480030396028c36080350036148403e922d23063f8a01ac0050396) (ReplayFast.packedGroup 5 0x39c842898b2021006e0e580010016006a010c1cb0002002c03e801b80223e5a009c00503960034000800b029e012c7e0807d001204bc4248012801f0014007800b0036012c7e091f101d2413200dc01b001e003400583a9109225ca00dc00f0002002c25480e2801f001c0e5800f00760072007c00703960004010894f26ca02c4006812f0016003c1d48239003625b425a810d0df601aa010c4950085006600681cb0065004619a8010801f001400381cb0002002c031810d0069003642c800d09ae003c1d48043002f001400381cb0016012c7e0807d099202c42c8904c801f0cbc0018007072a207c075400d839600141ca80010016003400c80170652098c836800f046a54b200dc0050002012c87e400d801a00662ec801780460cbc00b400d804600341d48017800e007400090fd0023001c351400d800e000c0118109000217b4131860d06520ccc151837b001614ec3a88237001a00441658f212d66022c0554011860a00c2006c003072a023c95093ec8003072c0008033002e003400485e7065e216400d400d800a012c03e800b130100060018007002e04740058001001a01f470c80f901d5003600380030002005c08e801103a6179c00c87711bca0034002800b14920ea40258e651c26036c71b40198006001421d800b0b86086c00c92a1003f012c05c4019800e000c006c0f9021100060018017023a10ec00892d10b8614b431980490006004408e93c908da16b41bc800d0b3a05ac0004017866a072c00b872d00320b7400480d50026253c058872d0016222c42c82910c5500660e5801702c611a400c401b800e001400485910035006600380090162009a00bc00500fa002c02583351f81004e002800b001f012c790400b800e072c00f800b02c6004c00780170032074c234803f004d006600b80130239005e009800b002e0dec076833505ca0d54012400f800a001c0e58013003a002c0b181ff0032003c1bd849d006500660e58013001644dc010811d06f60064019402583ca0eaa010d5510027002c00f84d700260f0c0214013803e01fc00581cb002644dc07e92d106f213a41e7841b0042162a009c4d70026010a00cc2a310c6126a009c01f0016072c212801906f2139c019813b2d99003e12f8005000e002c0b18013039601dc02587ed001e2b9a00bc005000e072c00e800b02c6097c35191228017001c012801f0052002c39481cb005600b43b28021002e045415288c12af2016c013c0b3005d008627184d700fe02040b58021006e009c17d8126806f0fc43c5813f0b8500b6001800b00564aec30680250396007c01483350c2e0a9c003800503a6))) (q (ReplayFast.packedGroup 2 0x2c0028013000e051c00840138006002400c84e3000217f400784cd001a001400380150182106407d4007800e000c1cb8009001e072c9678017075209c4139810903920a22002c007000a072c02b80df21961f9c06e4011803e0012004c007039600740e5801307520084004801b0022072c00090f301c2) (q (ReplayFast.packedGroup 1 0x2400c85fd0a56182c001800508e2515409785c28007000c00c80090396003442480d5262e3794296806f01b2112a002c0030012000400c85fd001e) (ReplayFast.packedGroup 0 0x400681cb001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36660 : (runProg 6 (evenMask 217) (s36660,get4 s36660 0) p36660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h44 h63 h64 h72 h76 h78 h80 h84 h96 h103 h108 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3335,Z6897,(R u1 Z3 1)⟩,⟨(R u84 Z1041 84),Z4434,Z7733,(R u84 Z1041 84)⟩,⟨Z1819,Z5301,Z1819,Z1819⟩,⟨(R u113 Z2551 113),Z5878,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3593,Z7041,(R u84 Z183 84)⟩,⟨(R u8 Z1217 8),(R Z4639 u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1972,Z5504,Z1972,Z1972⟩,⟨Z2749,Z6170,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z441 65),Z3826,Z7243,(R u65 Z441 65)⟩,⟨Z1388,(R Z5102 u78 78),Z1388,Z1388⟩,⟨(R Z2160 u44 44),Z5618,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u64 Z2858 64),(R (R Z6466 u44 44) u108 108),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z750,Z4207,(R (R Z7515 u44 44) u108 108),Z750⟩,⟨(R u93 Z1531 93),Z5210,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),(R Z5765 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3029,Z6719,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3433,Z6947,(R u65 Z34 65)⟩,⟨Z1114,Z4463,Z7770,Z1114⟩,⟨Z1854,(R Z5435 u103 103),Z1854,Z1854⟩,⟨(R u49 Z2590 49),Z6016,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3656,Z7107,(R u8 Z262 8)⟩,⟨(R u29 Z1267 29),Z4668,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1999,Z5530,Z1999,Z1999⟩,⟨Z2772,Z6244,Z2772,Z2772⟩⟩,⟨⟨(R Z510 u78 78),Z3880,(R (R Z7274 u44 44) u108 108),(R Z510 u78 78)⟩,⟨(R u12 Z1416 12),(R Z5122 u78 78),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2189,Z5636,Z2189,Z2189⟩,⟨(R Z2890 u128 128),Z6517,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z905 u20 20),Z4242,(R (R Z7581 u44 44) u108 108),(R Z905 u20 20)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5230,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u45 Z2393 45),(R Z5793 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3057 64),Z6771,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R (R Z6975 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z1143,Z4555,Z7803,Z1143⟩,⟨(R u109 Z1906 109),Z5466,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2651 u20 20),(R (R Z6073 u44 44) u108 108),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u8 Z308 8),Z3718,Z7147,(R u8 Z308 8)⟩,⟨Z1322,Z4712,Z1322,Z1322⟩,⟨(R u8 Z2046 8),(R Z5561 u103 103),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u63 Z2795 63),Z6354,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4138 u78 78),Z7330,(R Z560 u76 76)⟩,⟨(R u29 Z1470 29),(R Z5152 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2239 u108 108),Z5670,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2959,Z6572,Z2959,Z2959⟩⟩,⟨⟨(R Z959 u20 20),Z4347,Z7644,(R Z959 u20 20)⟩,⟨Z1723,Z5251,Z1723,Z1723⟩,⟨(R u49 Z2493 49),(R Z5818 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z6832 u44 44) u108 108),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3542,(R (R Z7002 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z1170,Z4595,Z1170,Z1170⟩,⟨Z1950,(R Z5484 u103 103),Z1950,Z1950⟩,⟨(R u84 Z2672 84),Z6120,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u8 Z359 8),Z3763,Z7183,(R u8 Z359 8)⟩,⟨Z1355,(R Z5068 u78 78),Z1355,Z1355⟩,⟨(R u45 Z2090 45),Z5582,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6422 u44 44) u108 108),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4172 u78 78),Z7371,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),(R (R Z5170 u78 78) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),Z5694,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2989,(R (R Z6630 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u84 Z1025 84),Z4386,Z7674,(R u84 Z1025 84)⟩,⟨Z1765,Z5281,Z1765,Z1765⟩,⟨(R u113 Z2517 113),Z5843,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u64 (R u63 Z3265 63) 64),(R (R Z6864 u44 44) u108 108),(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3363,Z6905,(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),Z4442,(R (R Z7741 u44 44) u108 108),(R u93 Z1076 93)⟩,⟨Z1825,Z5308,Z1825,Z1825⟩,⟨(R u113 Z2555 113),Z5910,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3602,Z7049,(R u65 Z221 65)⟩,⟨Z1231,(R Z4644 u103 103),Z1231,Z1231⟩,⟨Z1976,(R Z5513 u103 103),Z1976,Z1976⟩,⟨Z2755,Z6184,Z2755,Z2755⟩⟩,⟨⟨Z459,Z3848,(R (R Z7250 u44 44) u108 108),Z459⟩,⟨Z1396,(R (R Z5107 u78 78) u103 103),Z1396,Z1396⟩,⟨Z2171,Z5622,Z2171,Z2171⟩,⟨Z2867,Z6478,Z2867,Z2867⟩⟩,⟨⟨Z776,Z4218,(R (R Z7532 u44 44) u108 108),Z776⟩,⟨(R u29 Z1564 29),Z5215,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2339 45),Z5775,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3041,Z6736,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3451,Z6954,(R u1 Z38 1)⟩,⟨Z1119,Z4479,(R (R Z7776 u44 44) u108 108),Z1119⟩,⟨Z1863,Z5439,Z1863,Z1863⟩,⟨(R u113 Z2604 113),Z6036,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z292,Z3677,Z7113,Z292⟩,⟨(R u93 Z1292 93),Z4686,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2003,Z5546,Z2003,Z2003⟩,⟨Z2776,Z6256,Z2776,Z2776⟩⟩,⟨⟨(R u12 Z518 12),Z3884,Z7281,(R u12 Z518 12)⟩,⟨(R u96 Z1440 96),(R Z5128 u78 78),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2212 u44 44),Z5643,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2921 113),Z6534,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z920 84),Z4248,(R (R Z7605 u44 44) u108 108),(R u84 Z920 84)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5235,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u45 Z2397 45),Z5798,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3065 64),(R (R Z6799 u44 44) u108 108),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3496,Z6980,(R u65 Z71 65)⟩,⟨Z1147,Z4564,(R (R Z7819 u44 44) u108 108),Z1147⟩,⟨Z1925,Z5470,Z1925,Z1925⟩,⟨Z2659,Z6080,Z2659,Z2659⟩⟩,⟨⟨Z326,Z3733,(R (R Z7153 u44 44) u108 108),Z326⟩,⟨Z1328,Z4722,Z1328,Z1328⟩,⟨Z2067,Z5567,Z2067,Z2067⟩,⟨(R u63 Z2802 63),Z6366,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z564,(R Z4151 u78 78),Z7341,Z564⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5157 u78 78) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2298 45),Z5675,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2973,Z6584,Z2973,Z2973⟩⟩,⟨⟨(R u84 Z969 84),Z4352,(R (R Z7653 u44 44) u108 108),(R u84 Z969 84)⟩,⟨Z1737,Z5255,Z1737,Z1737⟩,⟨(R u49 Z2505 49),(R Z5824 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3158,(R (R Z6841 u44 44) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3563,Z7010,(R u65 Z118 65)⟩,⟨Z1186,Z4607,Z1186,Z1186⟩,⟨Z1956,Z5489,Z1956,Z1956⟩,⟨(R u49 Z2682 49),Z6130,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3773,(R (R Z7220 u44 44) u108 108),(R u8 Z366 8)⟩,⟨Z1359,(R Z5088 u78 78),Z1359,Z1359⟩,⟨(R u109 Z2121 109),Z5591,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2844,Z6434,Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4178 u78 78),(R (R Z7381 u44 44) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),(R Z5175 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),Z5699,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2994,(R (R Z6640 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u84 Z1029 84),Z4399,(R (R Z7690 u44 44) u108 108),(R u84 Z1029 84)⟩,⟨Z1774,(R Z5286 u103 103),Z1774,Z1774⟩,⟨Z2522,Z5848,Z2522,Z2522⟩,⟨(R u64 (R u63 Z3270 63) 64),Z6874,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3393,(R (R Z6910 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z1091,Z4449,(R (R Z7748 u44 44) u108 108),Z1091⟩,⟨Z1834,(R Z5423 u103 103),Z1834,Z1834⟩,⟨Z2575,Z5981,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),Z3633,Z7082,(R u65 Z233 65)⟩,⟨(R u96 (R u84 Z1238 84) 96),Z4656,(R u96 (R u84 Z1238 84) 96),(R u96 (R u84 Z1238 84) 96)⟩,⟨Z1984,Z5519,Z1984,Z1984⟩,⟨Z2760,Z6192,Z2760,Z2760⟩⟩,⟨⟨(R u12 Z475 12),Z3866,(R (R Z7258 u44 44) u108 108),(R u12 Z475 12)⟩,⟨Z1406,(R Z5112 u78 78),Z1406,Z1406⟩,⟨Z2181,(R Z5627 u103 103),Z2181,Z2181⟩,⟨Z2876,Z6486,Z2876,Z2876⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4226,(R (R Z7539 u44 44) u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5219,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2360 109),Z5781,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3048 u127 127),Z6744,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,Z6962,(R u1 Z43 1)⟩,⟨Z1128,Z4490,(R (R Z7780 u44 44) u108 108),Z1128⟩,⟨(R Z1868 u108 108),Z5445,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2614 113),Z6052,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3684,(R (R Z7121 u44 44) u108 108),(R (R Z297 u72 72) u78 78)⟩,⟨Z1307,Z4697,Z1307,Z1307⟩,⟨(R u8 Z2034 8),(R Z5551 u103 103),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2780,(R (R Z6268 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨Z531,(R Z4122 u78 78),Z7309,Z531⟩,⟨(R u96 Z1446 96),(R Z5133 u78 78),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,Z5648,Z2229,Z2229⟩,⟨(R u113 Z2934 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z924 84),Z4322,Z7633,(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5240,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2421 109),Z5804,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3080,Z6810,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3506,Z6988,(R u1 Z90 1)⟩,⟨Z1154,Z4577,(R (R Z7824 u44 44) u108 108),Z1154⟩,⟨Z1937,Z5475,Z1937,Z1937⟩,⟨(R u84 Z2663 84),Z6088,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3739,Z7159,(R (R Z348 u72 72) u103 103)⟩,⟨Z1333,(R Z5059 u78 78),Z1333,Z1333⟩,⟨(R (R Z2078 u72 72) u103 103),Z5572,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u63 Z2807 63),Z6402,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4159 u78 78) u103 103),Z7351,(R u12 Z579 12)⟩,⟨(R u93 Z1487 93),(R Z5161 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2303 45),(R Z5681 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2979,Z6596,Z2979,Z2979⟩⟩,⟨⟨(R u84 Z1016 84),Z4359,Z7662,(R u84 Z1016 84)⟩,⟨Z1753,Z5270,Z1753,Z1753⟩,⟨(R u113 Z2509 113),(R Z5829 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3202,Z6853,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3569,Z7014,(R u65 Z128 65)⟩,⟨Z1197,Z4612,Z1197,Z1197⟩,⟨Z1963,Z5494,Z1963,Z1963⟩,⟨(R u113 Z2714 113),Z6138,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3799,Z7230,(R (R u8 Z375 8) u16 16)⟩,⟨Z1368,(R Z5093 u78 78),Z1368,Z1368⟩,⟨Z2136,Z5596,Z2136,Z2136⟩,⟨(R u64 Z2848 64),Z6449,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4183 u78 78),Z7501,(R Z694 u16 16)⟩,⟨(R u29 Z1507 29),(R Z5181 u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),Z5705,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2998,Z6660,Z2998,Z2998⟩⟩,⟨⟨(R u84 Z1033 84),Z4404,(R (R Z7705 u44 44) u108 108),(R u84 Z1033 84)⟩,⟨Z1799,(R Z5290 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2526 49),Z5855,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3317,Z6887,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3401,Z6920,(R u65 Z29 65)⟩,⟨Z1102,Z4455,(R (R Z7752 u44 44) u108 108),Z1102⟩,⟨Z1845,Z5428,Z1845,Z1845⟩,⟨(R u49 Z2579 49),(R (R Z6002 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3644,(R (R Z7088 u44 44) u108 108),(R u8 Z250 8)⟩,⟨Z1254,Z4663,Z1254,Z1254⟩,⟨Z1994,Z5526,Z1994,Z1994⟩,⟨Z2768,(R (R Z6206 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3876,Z7268,(R (R Z506 u76 76) u78 78)⟩,⟨Z1410,(R Z5118 u78 78),Z1410,Z1410⟩,⟨(R Z2185 u108 108),Z5632,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2885,Z6500,Z2885,Z2885⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4234,Z7567,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5226,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨Z2382,(R Z5789 u103 103),Z2382,Z2382⟩,⟨Z3052,Z6759,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,Z6971,(R u65 Z63 65)⟩,⟨Z1137,Z4498,(R (R Z7798 u44 44) u108 108),Z1137⟩,⟨(R u45 Z1873 45),Z5451,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2626,Z6060,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z302 8),Z3708,Z7137,(R u8 Z302 8)⟩,⟨Z1315,Z4703,Z1315,Z1315⟩,⟨(R u8 Z2040 8),Z5556,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2784,Z6284,Z2784,Z2784⟩⟩,⟨⟨Z555,(R Z4130 u78 78),Z7320,Z555⟩,⟨(R u84 Z1454 84),(R Z5148 u78 78),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2235,Z5666,Z2235,Z2235⟩,⟨Z2949,Z6556,Z2949,Z2949⟩⟩,⟨⟨Z936,Z4336,Z7638,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5245,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2476 80),Z5809,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6821,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3533,Z6993,(R u1 Z100 1)⟩,⟨Z1161,Z4584,Z1161,Z1161⟩,⟨Z1946,Z5479,Z1946,Z1946⟩,⟨Z2668,Z6106,Z2668,Z2668⟩⟩,⟨⟨(R Z352 u103 103),Z3759,Z7176,(R Z352 u103 103)⟩,⟨Z1348,(R Z5064 u78 78),Z1348,Z1348⟩,⟨(R Z2082 u72 72),Z5577,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2835 u127 127),Z6414,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4167 u78 78),Z7356,(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1491 93),(R (R Z5166 u78 78) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),(R Z5685 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2985,Z6614,Z2985,Z2985⟩⟩,⟨⟨(R u84 Z1021 84),Z4364,(R (R Z7668 u44 44) u108 108),(R u84 Z1021 84)⟩,⟨Z1760,Z5275,Z1760,Z1760⟩,⟨(R u113 Z2513 113),(R Z5835 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3208 u128 128),Z6859,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3575,(R (R Z7019 u44 44) u108 108),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1201,(R Z4627 u103 103),Z1201,Z1201⟩,⟨Z1968,Z5499,Z1968,Z1968⟩,⟨Z2734,Z6154,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z421 1),Z3811,Z7239,(R u1 Z421 1)⟩,⟨Z1380,(R Z5097 u78 78),Z1380,Z1380⟩,⟨Z2156,Z5612,Z2156,Z2156⟩,⟨Z2853,Z6458,Z2853,Z2853⟩⟩,⟨⟨(R Z745 u16 16),Z4198,Z7508,(R Z745 u16 16)⟩,⟨(R Z1526 u32 32),(R Z5187 u78 78),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u45 Z2331 45),Z5757,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3009,Z6692,Z3009,Z3009⟩⟩,⟨⟨(R u84 Z1037 84),Z4415,(R (R Z7712 u44 44) u108 108),(R u84 Z1037 84)⟩,⟨(R Z1814 u103 103),Z5295,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2531 49),Z5863,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3325,Z6892,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3337,Z6898,(R u1 Z18 1)⟩,⟨Z1042,Z4436,(R (R Z7734 u44 44) u108 108),Z1042⟩,⟨Z1821,Z5303,Z1821,Z1821⟩,⟨(R u113 Z2552 113),Z5886,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3594,Z7045,(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1223 u20 20) u32 32),(R Z4640 u103 103),(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨Z1973,Z5506,Z1973,Z1973⟩,⟨Z2750,Z6172,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z446 65),Z3829,Z7245,(R u65 Z446 65)⟩,⟨Z1391,(R Z5103 u78 78),Z1391,Z1391⟩,⟨Z2161,Z5619,Z2161,Z2161⟩,⟨Z2859,(R (R Z6468 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u80 Z755 80),Z4213,Z7522,(R u80 Z755 80)⟩,⟨(R u93 Z1533 93),Z5212,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2336 45),(R Z5766 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3033,Z6723,Z3033,Z3033⟩⟩⟩,⟨⟨⟨Z35,Z3434,Z6948,Z35⟩,⟨Z1116,Z4464,Z7771,Z1116⟩,⟨Z1856,Z5436,Z1856,Z1856⟩,⟨(R u49 Z2591 49),Z6024,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3671,Z7108,(R u8 Z263 8)⟩,⟨(R u93 Z1281 93),Z4679,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2000,Z5542,Z2000,Z2000⟩,⟨Z2773,Z6248,Z2773,Z2773⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3881,(R (R Z7275 u44 44) u108 108),(R (R Z511 u76 76) u78 78)⟩,⟨Z1417,(R Z5123 u78 78),Z1417,Z1417⟩,⟨Z2209,Z5639,Z2209,Z2209⟩,⟨(R Z2891 u128 128),Z6520,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z906 u20 20),Z4243,(R (R Z7590 u44 44) u108 108),(R Z906 u20 20)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5231,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5794 u103 103),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R u64 Z3059 64),(R (R Z6772 u44 44) u108 108),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,Z6977,(R u65 Z68 65)⟩,⟨Z1144,Z4556,Z7805,Z1144⟩,⟨(R u109 Z1917 109),Z5467,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2652 u20 20),(R (R Z6074 u44 44) u108 108),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u8 Z309 8),Z3719,Z7148,(R u8 Z309 8)⟩,⟨Z1323,Z4714,Z1323,Z1323⟩,⟨(R u8 Z2048 8),(R Z5562 u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u63 Z2796 63),Z6356,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4140 u78 78),Z7332,(R Z561 u76 76)⟩,⟨(R u29 Z1473 29),(R Z5153 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2240 u108 108),(R Z5672 u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2962,(R (R Z6574 u44 44) u108 108),Z2962,Z2962⟩⟩,⟨⟨(R Z960 u20 20),Z4349,(R (R Z7645 u44 44) u108 108),(R Z960 u20 20)⟩,⟨Z1729,Z5252,Z1729,Z1729⟩,⟨(R u49 Z2495 49),(R Z5819 u103 103),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6834,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3543,Z7003,(R u65 Z115 65)⟩,⟨Z1172,Z4599,Z1172,Z1172⟩,⟨Z1951,(R Z5485 u103 103),Z1951,Z1951⟩,⟨(R u84 Z2673 84),Z6122,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u8 Z360 8),Z3764,(R (R Z7208 u44 44) u108 108),(R u8 Z360 8)⟩,⟨Z1356,(R Z5069 u78 78),Z1356,Z1356⟩,⟨(R u109 Z2110 109),Z5584,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2840,(R (R Z6424 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4174 u78 78),Z7373,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1496 93),(R Z5172 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),Z5695,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2991,(R (R Z6632 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4390 u103 103),Z7675,(R u84 Z1026 84)⟩,⟨Z1770,Z5282,Z1770,Z1770⟩,⟨(R u113 Z2518 113),Z5844,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u64 (R u63 Z3266 63) 64),(R (R Z6865 u44 44) u108 108),(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3368,Z6906,(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),Z4443,Z7742,(R u93 Z1077 93)⟩,⟨Z1828,Z5310,Z1828,Z1828⟩,⟨(R u113 Z2556 113),(R (R Z5926 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,Z7056,(R u65 Z226 65)⟩,⟨(R u96 (R u84 Z1232 84) 96),Z4651,(R u96 (R u84 Z1232 84) 96),(R u96 (R u84 Z1232 84) 96)⟩,⟨Z1978,Z5516,Z1978,Z1978⟩,⟨Z2756,Z6186,Z2756,Z2756⟩⟩,⟨⟨(R u12 Z471 12),Z3854,Z7251,(R u12 Z471 12)⟩,⟨Z1401,(R Z5109 u78 78),Z1401,Z1401⟩,⟨Z2172,Z5623,Z2172,Z2172⟩,⟨Z2869,Z6480,Z2869,Z2869⟩⟩,⟨⟨(R u96 (R u80 Z813 80) 96),Z4219,Z7533,(R u96 (R u80 Z813 80) 96)⟩,⟨(R u29 Z1565 29),Z5216,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2356 109),Z5777,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3045,Z6737,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3452,Z6956,(R u1 Z39 1)⟩,⟨Z1120,(R Z4483 u103 103),(R (R Z7777 u44 44) u108 108),Z1120⟩,⟨(R Z1865 u108 108),Z5440,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2605 113),Z6038,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3679,Z7114,(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1293 93),Z4687,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,Z5547,Z2030,Z2030⟩,⟨Z2777,Z6260,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z519 12),Z3885,Z7290,(R u12 Z519 12)⟩,⟨(R u84 Z1441 84),(R Z5129 u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2213 u44 44),Z5644,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u113 Z2927 113),Z6536,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z921 84),Z4314,Z7607,(R u84 Z921 84)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5237,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5799,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3067,Z6802,Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z87,Z3498,Z6984,Z87⟩,⟨Z1148,Z4567,(R (R Z7820 u44 44) u108 108),Z1148⟩,⟨Z1928,Z5471,Z1928,Z1928⟩,⟨Z2660,Z6081,Z2660,Z2660⟩⟩,⟨⟨Z340,Z3735,(R (R Z7154 u44 44) u108 108),Z340⟩,⟨Z1329,Z4723,Z1329,Z1329⟩,⟨Z2068,Z5568,Z2068,Z2068⟩,⟨Z2803,(R (R Z6374 u44 44) u108 108),Z2803,Z2803⟩⟩,⟨⟨(R u12 Z567 12),(R Z4152 u78 78),Z7345,(R u12 Z567 12)⟩,⟨(R u93 Z1484 93),(R Z5158 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),Z5676,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2975,Z6586,Z2975,Z2975⟩⟩,⟨⟨(R u84 Z971 84),Z4354,Z7654,(R u84 Z971 84)⟩,⟨Z1749,Z5256,Z1749,Z1749⟩,⟨(R u113 Z2506 113),(R Z5825 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3169 64),Z6845,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,Z7011,(R u65 Z125 65)⟩,⟨Z1193,Z4608,Z1193,Z1193⟩,⟨Z1957,Z5490,Z1957,Z1957⟩,⟨(R Z2705 u61 61),Z6132,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u8 Z369 8),Z3793,Z7227,(R u8 Z369 8)⟩,⟨Z1360,(R Z5089 u78 78),Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z5592,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2845 64),Z6436,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4179 u78 78),Z7489,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,(R Z5176 u78 78),Z1500,Z1500⟩,⟨(R u109 Z2323 109),Z5700,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2995,(R (R Z6644 u44 44) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u84 Z1030 84),Z4401,Z7697,(R u84 Z1030 84)⟩,⟨Z1788,(R Z5287 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2523 49),Z5850,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z6875,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3395,Z6911,(R u65 Z26 65)⟩,⟨Z1095,Z4450,(R (R Z7749 u44 44) u108 108),Z1095⟩,⟨Z1837,Z5425,Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z5986,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3639,Z7083,(R u65 Z239 65)⟩,⟨(R u84 Z1240 84),Z4659,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1987,Z5522,Z1987,Z1987⟩,⟨Z2762,Z6194,Z2762,Z2762⟩⟩,⟨⟨Z478,Z3868,Z7259,Z478⟩,⟨Z1407,(R Z5113 u78 78),Z1407,Z1407⟩,⟨Z2182,(R Z5628 u103 103),Z2182,Z2182⟩,⟨Z2878,Z6488,Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4227,(R (R Z7546 u44 44) u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5220,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2361 109),Z5783,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3049,Z6752,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,(R (R Z6964 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1131,Z4491,Z7782,Z1131⟩,⟨(R Z1869 u108 108),Z5448,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2615 113),Z6053,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3686,Z7129,(R Z298 u78 78)⟩,⟨Z1309,Z4698,Z1309,Z1309⟩,⟨(R u8 Z2037 8),Z5553,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2781,Z6272,Z2781,Z2781⟩⟩,⟨⟨Z550,(R Z4123 u78 78),Z7311,Z550⟩,⟨(R u84 Z1448 84),(R Z5134 u78 78),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2230,Z5650,Z2230,Z2230⟩,⟨(R u113 Z2939 113),Z6548,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z925 84),Z4330,Z7635,(R u84 Z925 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5241,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2435,Z5805,Z2435,Z2435⟩,⟨Z3082,(R (R Z6811 u44 44) u108 108),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3527,Z6989,(R u1 Z91 1)⟩,⟨Z1155,Z4580,(R (R Z7825 u44 44) u108 108),Z1155⟩,⟨Z1940,Z5476,Z1940,Z1940⟩,⟨(R u84 Z2664 84),Z6092,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3741,Z7163,(R (R Z349 u72 72) u103 103)⟩,⟨Z1335,(R Z5060 u78 78),Z1335,Z1335⟩,⟨(R (R Z2079 u72 72) u103 103),Z5573,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2817,Z6408,Z2817,Z2817⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4160 u78 78) u103 103),Z7353,(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1488 93),(R Z5162 u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),(R Z5682 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2982,(R (R Z6602 u44 44) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u84 Z1017 84),Z4360,Z7663,(R u84 Z1017 84)⟩,⟨Z1755,Z5271,Z1755,Z1755⟩,⟨(R u113 Z2510 113),(R Z5830 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3205 u128 128),(R (R Z6856 u44 44) u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3570,(R (R Z7016 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z1198,Z4615,Z1198,Z1198⟩,⟨Z1965,Z5495,Z1965,Z1965⟩,⟨(R u113 Z2719 113),(R (R Z6142 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3800,(R (R Z7231 u44 44) u108 108),(R (R u8 Z377 8) u16 16)⟩,⟨Z1369,(R (R Z5094 u78 78) u103 103),Z1369,Z1369⟩,⟨Z2144,Z5608,Z2144,Z2144⟩,⟨(R u64 Z2849 64),Z6452,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4184 u78 78),Z7503,(R Z695 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5183 u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),(R Z5753 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2999,Z6668,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1034 84),Z4406,Z7708,(R u84 Z1034 84)⟩,⟨Z1811,Z5292,Z1811,Z1811⟩,⟨(R u49 Z2528 49),Z5857,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3318,Z6888,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3403,(R (R Z6925 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1107,Z4456,Z7754,Z1107⟩,⟨Z1848,Z5429,Z1848,Z1848⟩,⟨(R u49 Z2587 49),(R (R Z6004 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3649,Z7089,(R u8 Z251 8)⟩,⟨(R u29 Z1255 29),Z4664,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1995,Z5527,Z1995,Z1995⟩,⟨Z2769,(R (R Z6208 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3877,Z7269,(R (R Z507 u76 76) u78 78)⟩,⟨Z1411,(R (R Z5119 u78 78) u103 103),Z1411,Z1411⟩,⟨(R Z2186 u108 108),Z5633,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2887 u128 128),(R (R Z6506 u44 44) u108 108),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4238,(R (R Z7571 u44 44) u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5227 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),(R Z5790 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3053 64),Z6766,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,Z6972,(R u65 Z64 65)⟩,⟨Z1139,Z4502,(R (R Z7799 u44 44) u108 108),Z1139⟩,⟨(R u45 Z1879 45),Z5452,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2628,Z6064,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z303 8),Z3710,(R (R Z7138 u44 44) u108 108),(R u8 Z303 8)⟩,⟨Z1316,Z4709,Z1316,Z1316⟩,⟨(R u8 Z2043 8),Z5557,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2785,Z6288,Z2785,Z2785⟩⟩,⟨⟨Z556,(R Z4131 u78 78),Z7321,Z556⟩,⟨(R u96 (R u84 Z1457 84) 96),(R (R Z5149 u78 78) u103 103),(R u96 (R u84 Z1457 84) 96),(R u96 (R u84 Z1457 84) 96)⟩,⟨(R Z2236 u108 108),Z5667,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2952,Z6560,Z2952,Z2952⟩⟩,⟨⟨Z953,Z4342,Z7640,Z953⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5248,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5811,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3100 u128 128),(R (R Z6822 u44 44) u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3536,(R (R Z6994 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z1166,(R Z4591 u103 103),Z1166,Z1166⟩,⟨Z1947,(R Z5481 u103 103),Z1947,Z1947⟩,⟨(R u84 Z2669 84),Z6108,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u8 Z354 8),Z3760,Z7177,(R u8 Z354 8)⟩,⟨Z1349,(R (R Z5065 u78 78) u103 103),Z1349,Z1349⟩,⟨Z2083,Z5578,Z2083,Z2083⟩,⟨(R Z2836 u103 103),Z6416,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4169 u78 78),Z7362,(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1492 93),(R (R Z5167 u78 78) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z5689,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2986,Z6616,Z2986,Z2986⟩⟩,⟨⟨(R u84 Z1022 84),Z4370,(R (R Z7669 u44 44) u108 108),(R u84 Z1022 84)⟩,⟨Z1761,(R Z5277 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2514 113),Z5839,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3209,Z6860,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3578,(R (R Z7020 u44 44) u108 108),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u8 Z1204 8),(R Z4631 u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1969,Z5500,Z1969,Z1969⟩,⟨Z2742,Z6156,Z2742,Z2742⟩⟩,⟨⟨Z429,Z3813,Z7240,Z429⟩,⟨Z1381,(R Z5098 u78 78),Z1381,Z1381⟩,⟨(R Z2157 u44 44),Z5613,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u64 Z2854 64),Z6460,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4202,Z7509,(R Z746 u16 16)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5188 u78 78),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u45 Z2332 45),Z5758,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u63 Z3011 63),Z6696,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u84 Z1038 84),Z4416,(R (R Z7714 u44 44) u108 108),(R u84 Z1038 84)⟩,⟨Z1815,Z5296,Z1815,Z1815⟩,⟨(R u49 Z2532 49),Z5864,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3326,Z6893,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3339,Z6899,(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),(R Z4438 u103 103),Z7736,(R u29 Z1044 29)⟩,⟨Z1822,Z5304,Z1822,Z1822⟩,⟨(R u113 Z2553 113),Z5890,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3595,(R (R Z7046 u44 44) u108 108),(R u1 Z207 1)⟩,⟨(R u84 Z1228 84),(R Z4642 u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1974,Z5511,Z1974,Z1974⟩,⟨Z2752,Z6180,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z447 65),Z3830,Z7248,(R u65 Z447 65)⟩,⟨Z1394,(R Z5105 u78 78),Z1394,Z1394⟩,⟨(R Z2162 u44 44),Z5620,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u64 Z2860 64),Z6472,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u80 Z757 80),Z4215,(R (R Z7524 u44 44) u108 108),(R u80 Z757 80)⟩,⟨(R u93 Z1535 93),Z5213,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),Z5770,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3034,(R (R Z6724 u44 44) u108 108),Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3437,Z6950,(R u1 Z36 1)⟩,⟨Z1117,Z4476,Z7772,Z1117⟩,⟨Z1857,Z5437,Z1857,Z1857⟩,⟨(R u113 Z2602 113),Z6030,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z267,Z3672,Z7110,Z267⟩,⟨(R u93 Z1286 93),Z4682,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2001,(R Z5543 u103 103),Z2001,Z2001⟩,⟨Z2774,Z6252,Z2774,Z2774⟩⟩,⟨⟨Z512,Z3882,(R (R Z7276 u44 44) u108 108),Z512⟩,⟨(R u12 Z1423 12),(R Z5124 u78 78),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R Z2210 u44 44),Z5640,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2892 u128 128),Z6524,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z907 u20 20),Z4246,Z7597,(R Z907 u20 20)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5232,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u45 Z2395 45),Z5796,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3061,Z6773,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,Z6978,(R u65 Z69 65)⟩,⟨Z1145,(R Z4560 u103 103),Z7808,Z1145⟩,⟨(R Z1920 u103 103),Z5468,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2653 u20 20),(R (R Z6076 u44 44) u108 108),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u8 Z310 8),Z3721,Z7150,(R u8 Z310 8)⟩,⟨Z1324,Z4715,Z1324,Z1324⟩,⟨(R u8 Z2049 8),(R Z5563 u103 103),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2797,Z6360,Z2797,Z2797⟩⟩,⟨⟨(R Z562 u76 76),(R Z4142 u78 78),(R (R Z7336 u44 44) u108 108),(R Z562 u76 76)⟩,⟨(R u29 Z1474 29),(R Z5154 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2241,Z5673,Z2241,Z2241⟩,⟨Z2965,(R (R Z6576 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u84 Z967 84),Z4350,Z7646,(R u84 Z967 84)⟩,⟨Z1735,Z5253,Z1735,Z1735⟩,⟨(R u49 Z2497 49),(R Z5820 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6835,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3545,Z7004,(R u65 Z116 65)⟩,⟨Z1173,Z4602,Z1173,Z1173⟩,⟨Z1953,(R Z5486 u103 103),Z1953,Z1953⟩,⟨(R u84 Z2674 84),Z6126,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u8 Z363 8),Z3765,Z7212,(R u8 Z363 8)⟩,⟨Z1357,(R Z5070 u78 78),Z1357,Z1357⟩,⟨(R u109 Z2115 109),Z5588,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2841,Z6428,Z2841,Z2841⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4175 u78 78),Z7375,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1497 93),(R Z5173 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),Z5696,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2992,(R (R Z6634 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4392 u103 103),Z7679,(R u84 Z1027 84)⟩,⟨Z1772,Z5283,Z1772,Z1772⟩,⟨(R u113 Z2519 113),Z5845,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u64 (R u63 Z3267 63) 64),(R (R Z6866 u44 44) u108 108),(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,Z6907,(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),Z4446,Z7743,(R u93 Z1082 93)⟩,⟨Z1830,Z5421,Z1830,Z1830⟩,⟨(R u113 Z2557 113),Z5968,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,(R (R Z7061 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R u84 Z1234 84),Z4654,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1980,Z5517,Z1980,Z1980⟩,⟨Z2757,Z6188,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z472 12),Z3860,Z7254,(R u12 Z472 12)⟩,⟨Z1402,(R Z5110 u78 78),Z1402,Z1402⟩,⟨Z2179,(R Z5625 u103 103),Z2179,Z2179⟩,⟨Z2870,Z6481,Z2870,Z2870⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R Z4222 u103 103),Z7534,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5217,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2357 109),Z5779,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3046 u127 127),Z6740,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,Z6959,(R u1 Z41 1)⟩,⟨Z1121,Z4486,(R (R Z7778 u44 44) u108 108),Z1121⟩,⟨(R Z1866 u108 108),Z5441,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2612 113),Z6046,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3680,Z7116,(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1299 93),Z4693,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2032,Z5548,Z2032,Z2032⟩,⟨Z2778,Z6264,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z522 12),Z3886,Z7307,(R u12 Z522 12)⟩,⟨Z1443,(R (R Z5130 u78 78) u103 103),Z1443,Z1443⟩,⟨(R Z2214 u44 44),Z5645,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2928 113),Z6538,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z922 84),Z4318,(R (R Z7615 u44 44) u108 108),(R u84 Z922 84)⟩,⟨Z1659,Z5238,Z1659,Z1659⟩,⟨(R u109 Z2409 109),Z5800,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3070 64),Z6803,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨Z88,Z3500,(R (R Z6985 u44 44) u108 108),Z88⟩,⟨Z1149,Z4568,(R (R Z7821 u44 44) u108 108),Z1149⟩,⟨Z1931,(R Z5473 u103 103),Z1931,Z1931⟩,⟨(R u84 Z2661 84),Z6084,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z343,Z3737,(R (R Z7155 u44 44) u108 108),Z343⟩,⟨Z1330,Z4724,Z1330,Z1330⟩,⟨Z2070,Z5569,Z2070,Z2070⟩,⟨(R u63 Z2804 63),Z6384,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4155 u78 78),(R (R Z7346 u44 44) u108 108),(R u12 Z568 12)⟩,⟨(R u93 Z1485 93),(R Z5159 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2301 45),Z5677,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2976,Z6588,Z2976,Z2976⟩⟩,⟨⟨(R u84 Z972 84),Z4356,(R (R Z7660 u44 44) u108 108),(R u84 Z972 84)⟩,⟨Z1751,Z5268,Z1751,Z1751⟩,⟨(R u113 Z2507 113),(R Z5826 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3171 64),Z6848,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,Z7012,(R u65 Z126 65)⟩,⟨Z1195,Z4610,Z1195,Z1195⟩,⟨Z1960,Z5491,Z1960,Z1960⟩,⟨(R u113 Z2708 113),Z6134,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3794,Z7228,(R u8 Z372 8)⟩,⟨Z1362,(R Z5090 u78 78),Z1362,Z1362⟩,⟨(R u109 Z2128 109),Z5593,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2846,Z6440,Z2846,Z2846⟩⟩,⟨⟨(R Z692 u16 16),(R Z4180 u78 78),Z7492,(R Z692 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5179 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z5702,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2996,(R (R Z6648 u44 44) u108 108),Z2996,Z2996⟩⟩,⟨⟨(R u84 Z1031 84),Z4402,(R (R Z7698 u44 44) u108 108),(R u84 Z1031 84)⟩,⟨Z1789,(R Z5288 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2524 49),Z5853,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u64 Z3275 64),Z6878,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3397,Z6914,(R u65 Z27 65)⟩,⟨Z1096,Z4451,(R (R Z7750 u44 44) u108 108),Z1096⟩,⟨(R Z1840 u44 44),Z5426,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2577 49),Z5992,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z244,Z3641,Z7085,Z244⟩,⟨(R u96 Z1242 96),Z4660,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1989,Z5523,Z1989,Z1989⟩,⟨Z2763,Z6196,Z2763,Z2763⟩⟩,⟨⟨Z495,Z3874,(R (R Z7265 u44 44) u108 108),Z495⟩,⟨Z1408,(R Z5115 u78 78),Z1408,Z1408⟩,⟨(R Z2183 u108 108),(R Z5629 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2879,Z6494,Z2879,Z2879⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4230,(R (R Z7547 u44 44) u108 108),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5223,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u109 Z2363 109),Z5784,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3050 u127 127),Z6756,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,Z6965,(R u1 Z45 1)⟩,⟨Z1133,Z4492,Z7784,Z1133⟩,⟨(R Z1870 u108 108),Z5449,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2616 113),Z6056,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3688,(R (R Z7130 u44 44) u108 108),(R (R Z299 u72 72) u78 78)⟩,⟨Z1310,Z4699,Z1310,Z1310⟩,⟨Z2038,Z5554,Z2038,Z2038⟩,⟨Z2782,Z6276,Z2782,Z2782⟩⟩,⟨⟨Z551,(R Z4124 u78 78),(R (R Z7313 u44 44) u108 108),Z551⟩,⟨(R u96 (R u84 Z1450 84) 96),(R Z5135 u78 78),(R u96 (R u84 Z1450 84) 96),(R u96 (R u84 Z1450 84) 96)⟩,⟨Z2231,Z5663,Z2231,Z2231⟩,⟨Z2942,Z6552,Z2942,Z2942⟩⟩,⟨⟨Z927,Z4332,(R (R Z7636 u44 44) u108 108),Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5243,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5807,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3087,Z6815,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3528,Z6990,(R u1 Z92 1)⟩,⟨Z1158,Z4582,(R (R Z7830 u44 44) u108 108),Z1158⟩,⟨Z1943,Z5477,Z1943,Z1943⟩,⟨Z2665,Z6096,Z2665,Z2665⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3756,Z7167,(R (R Z350 u72 72) u103 103)⟩,⟨Z1337,(R Z5061 u78 78),Z1337,Z1337⟩,⟨(R (R Z2080 u72 72) u103 103),Z5574,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2820,Z6410,Z2820,Z2820⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4162 u78 78),Z7354,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1489 93),(R Z5163 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5683 u103 103),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z2983,(R (R Z6604 u44 44) u108 108),Z2983,Z2983⟩⟩,⟨⟨(R u84 Z1018 84),Z4362,Z7664,(R u84 Z1018 84)⟩,⟨Z1756,Z5273,Z1756,Z1756⟩,⟨(R u113 Z2511 113),(R Z5832 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3206 u128 128),Z6857,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R (R Z7017 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1199,Z4616,Z1199,Z1199⟩,⟨Z1966,Z5496,Z1966,Z1966⟩,⟨(R u113 Z2720 113),(R (R Z6144 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3808,Z7233,(R (R u8 Z378 8) u16 16)⟩,⟨Z1370,(R Z5095 u78 78),Z1370,Z1370⟩,⟨Z2145,Z5610,Z2145,Z2145⟩,⟨(R u64 Z2851 64),Z6454,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z696,Z4194,(R (R Z7505 u44 44) u108 108),Z696⟩,⟨(R u29 Z1509 29),(R Z5184 u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,Z5754,Z2329,Z2329⟩,⟨(R u63 Z3005 63),Z6676,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u84 Z1035 84),Z4410,Z7709,(R u84 Z1035 84)⟩,⟨(R Z1812 u103 103),Z5293,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2529 49),Z5858,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3319,Z6889,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3405,Z6927,(R u65 Z31 65)⟩,⟨Z1108,Z4458,Z7756,Z1108⟩,⟨Z1850,Z5433,Z1850,Z1850⟩,⟨(R u49 Z2588 49),Z6008,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z260 8),Z3651,Z7095,(R u8 Z260 8)⟩,⟨(R u29 Z1260 29),Z4666,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1996,Z5528,Z1996,Z1996⟩,⟨Z2770,Z6224,Z2770,Z2770⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3878,(R (R Z7272 u44 44) u108 108),(R (R Z508 u76 76) u78 78)⟩,⟨Z1412,(R Z5120 u78 78),Z1412,Z1412⟩,⟨Z2187,Z5634,Z2187,Z2187⟩,⟨(R Z2888 u128 128),(R (R Z6508 u44 44) u108 108),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4239,Z7573,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z5228,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2384 45),(R Z5791 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3054,Z6769,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,Z6973,(R u65 Z65 65)⟩,⟨Z1140,Z4504,(R (R Z7800 u44 44) u108 108),Z1140⟩,⟨(R u45 Z1880 45),Z5464,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2645,Z6068,Z2645,Z2645⟩⟩,⟨⟨(R u8 Z305 8),Z3715,(R (R Z7145 u44 44) u108 108),(R u8 Z305 8)⟩,⟨Z1317,Z4710,Z1317,Z1317⟩,⟨Z2044,(R Z5559 u103 103),Z2044,Z2044⟩,⟨Z2786,Z6350,Z2786,Z2786⟩⟩,⟨⟨Z557,(R Z4132 u78 78),Z7323,Z557⟩,⟨(R u29 Z1468 29),(R Z5150 u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2237 u108 108),Z5668,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2956,Z6564,Z2956,Z2956⟩⟩,⟨⟨(R Z957 u20 20),Z4343,Z7641,(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5249,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),Z5812,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6823,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3538,Z6996,(R u1 Z102 1)⟩,⟨Z1167,(R Z4592 u103 103),Z1167,Z1167⟩,⟨Z1948,(R Z5482 u103 103),Z1948,Z1948⟩,⟨(R u84 Z2670 84),Z6114,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u8 Z356 8),Z3761,Z7180,(R u8 Z356 8)⟩,⟨Z1353,(R Z5066 u78 78),Z1353,Z1353⟩,⟨(R u45 Z2084 45),Z5579,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6418,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z618,(R Z4170 u78 78),(R (R Z7363 u44 44) u108 108),Z618⟩,⟨(R u93 Z1493 93),(R (R Z5168 u78 78) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z5690,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2987,Z6620,Z2987,Z2987⟩⟩,⟨⟨(R u84 Z1023 84),Z4374,(R (R Z7670 u44 44) u108 108),(R u84 Z1023 84)⟩,⟨Z1762,Z5278,Z1762,Z1762⟩,⟨(R u113 Z2515 113),Z5840,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z6861,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3589,Z7025,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1205,(R Z4635 u103 103),Z1205,Z1205⟩,⟨Z1970,Z5501,Z1970,Z1970⟩,⟨Z2744,Z6160,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z434 65),Z3816,(R (R Z7241 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1382,(R Z5099 u78 78),Z1382,Z1382⟩,⟨(R Z2158 u44 44),Z5615,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u64 Z2855 64),Z6462,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4203,Z7510,(R Z747 u16 16)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R Z5190 u78 78),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u45 Z2333 45),Z5759,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u63 Z3018 63),Z6704,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u84 Z1039 84),Z4422,(R (R Z7715 u44 44) u108 108),(R u84 Z1039 84)⟩,⟨(R Z1817 u103 103),Z5299,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2549 113),Z5866,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3328,(R (R Z6894 u44 44) u108 108),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3361,Z6903,(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),(R Z4439 u103 103),Z7738,(R u93 Z1070 93)⟩,⟨Z1824,Z5307,Z1824,Z1824⟩,⟨(R u113 Z2554 113),Z5902,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z218,Z3596,Z7047,Z218⟩,⟨(R u96 Z1229 96),(R Z4643 u103 103),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1975,Z5512,Z1975,Z1975⟩,⟨Z2754,Z6182,Z2754,Z2754⟩⟩,⟨⟨Z455,Z3843,Z7249,Z455⟩,⟨Z1395,(R Z5106 u78 78),Z1395,Z1395⟩,⟨Z2170,Z5621,Z2170,Z2170⟩,⟨Z2863,Z6476,Z2863,Z2863⟩⟩,⟨⟨(R u80 Z759 80),Z4216,Z7525,(R u80 Z759 80)⟩,⟨Z1553,(R Z5214 u103 103),Z1553,Z1553⟩,⟨(R u45 Z2338 45),Z5772,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3035,Z6731,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3439,(R (R Z6952 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z1118,Z4478,Z7773,Z1118⟩,⟨Z1860,Z5438,Z1860,Z1860⟩,⟨(R u113 Z2603 113),Z6034,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,Z3675,(R (R Z7111 u44 44) u108 108),Z283⟩,⟨(R u93 Z1287 93),Z4683,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2002,Z5545,Z2002,Z2002⟩,⟨Z2775,Z6254,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z515 12),Z3883,Z7280,(R u12 Z515 12)⟩,⟨(R u12 Z1429 12),(R Z5125 u78 78),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R Z2211 u44 44),Z5641,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u49 Z2895 49),Z6528,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z908,Z4247,(R (R Z7598 u44 44) u108 108),Z908⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5233,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z5797,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R u64 Z3063 64),Z6774,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,Z6979,(R u65 Z70 65)⟩,⟨Z1146,Z4563,(R (R Z7818 u44 44) u108 108),Z1146⟩,⟨Z1924,Z5469,Z1924,Z1924⟩,⟨(R Z2654 u20 20),Z6078,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z320,Z3724,(R (R Z7152 u44 44) u108 108),Z320⟩,⟨Z1327,Z4716,Z1327,Z1327⟩,⟨(R u8 Z2050 8),(R Z5564 u103 103),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u63 Z2801 63),Z6362,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4143 u78 78),Z7338,(R Z563 u76 76)⟩,⟨(R u29 Z1477 29),(R Z5155 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),Z5674,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2968,Z6580,Z2968,Z2968⟩⟩,⟨⟨(R u84 Z968 84),Z4351,Z7652,(R u84 Z968 84)⟩,⟨Z1736,Z5254,Z1736,Z1736⟩,⟨(R u49 Z2499 49),(R Z5821 u103 103),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6840,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,(R (R Z7009 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1177,Z4603,Z1177,Z1177⟩,⟨Z1954,Z5488,Z1954,Z1954⟩,⟨Z2675,Z6128,Z2675,Z2675⟩⟩,⟨⟨(R u8 Z365 8),Z3767,Z7216,(R u8 Z365 8)⟩,⟨Z1358,(R Z5071 u78 78),Z1358,Z1358⟩,⟨(R u109 Z2116 109),Z5589,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2842 64),Z6432,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4176 u78 78),(R (R Z7377 u44 44) u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),(R Z5174 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),Z5698,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2993,(R (R Z6636 u44 44) u108 108),Z2993,Z2993⟩⟩,⟨⟨(R u84 Z1028 84),Z4394,Z7689,(R u84 Z1028 84)⟩,⟨Z1773,(R Z5285 u103 103),Z1773,Z1773⟩,⟨(R u113 Z2521 113),Z5847,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u64 (R u63 Z3269 63) 64),(R (R Z6867 u44 44) u108 108),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3392,Z6909,(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),Z4447,Z7745,(R u93 Z1083 93)⟩,⟨Z1831,Z5422,Z1831,Z1831⟩,⟨(R u113 Z2558 113),Z5980,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3632,Z7064,(R u65 Z232 65)⟩,⟨(R u96 Z1236 96),Z4655,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1983,Z5518,Z1983,Z1983⟩,⟨Z2758,Z6189,Z2758,Z2758⟩⟩,⟨⟨(R u12 Z473 12),Z3861,Z7257,(R u12 Z473 12)⟩,⟨Z1404,(R Z5111 u78 78),Z1404,Z1404⟩,⟨Z2180,(R Z5626 u103 103),Z2180,Z2180⟩,⟨Z2872,Z6484,Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4223 u103 103),Z7536,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),Z5218,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2358 109),Z5780,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3047 u127 127),(R (R Z6741 u44 44) u108 108),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,Z6961,(R u1 Z42 1)⟩,⟨Z1125,Z4487,(R (R Z7779 u44 44) u108 108),Z1125⟩,⟨Z1867,Z5444,Z1867,Z1867⟩,⟨(R u113 Z2613 113),Z6048,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3682,Z7120,(R Z296 u72 72)⟩,⟨Z1304,Z4695,Z1304,Z1304⟩,⟨Z2033,Z5549,Z2033,Z2033⟩,⟨Z2779,(R (R Z6266 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨Z524,Z3966,Z7308,Z524⟩,⟨(R u96 (R u84 Z1444 84) 96),(R Z5132 u78 78),(R u96 (R u84 Z1444 84) 96),(R u96 (R u84 Z1444 84) 96)⟩,⟨Z2215,Z5647,Z2215,Z2215⟩,⟨(R u113 Z2933 113),(R (R Z6542 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z923 84),Z4320,(R (R Z7616 u44 44) u108 108),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5239 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2412 109),Z5803,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3076 u44 44),Z6809,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3505,Z6986,(R u1 Z89 1)⟩,⟨Z1151,Z4576,(R (R Z7823 u44 44) u108 108),Z1151⟩,⟨Z1936,Z5474,Z1936,Z1936⟩,⟨Z2662,Z6086,Z2662,Z2662⟩⟩,⟨⟨(R Z347 u72 72),Z3738,(R (R Z7156 u44 44) u108 108),(R Z347 u72 72)⟩,⟨Z1332,(R Z5058 u78 78),Z1332,Z1332⟩,⟨Z2073,Z5570,Z2073,Z2073⟩,⟨(R u63 Z2805 63),Z6392,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4156 u78 78),Z7348,(R u12 Z573 12)⟩,⟨(R u93 Z1486 93),(R Z5160 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2302 45),Z5678,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2978,Z6592,Z2978,Z2978⟩⟩,⟨⟨Z988,Z4358,Z7661,Z988⟩,⟨Z1752,(R Z5269 u103 103),Z1752,Z1752⟩,⟨(R u113 Z2508 113),(R Z5828 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3183 u61 61),(R (R Z6849 u44 44) u108 108),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3568,Z7013,(R u65 Z127 65)⟩,⟨Z1196,Z4611,Z1196,Z1196⟩,⟨Z1962,Z5492,Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z6136,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3797,Z7229,(R (R u8 Z374 8) u16 16)⟩,⟨Z1363,(R Z5092 u78 78),Z1363,Z1363⟩,⟨Z2133,Z5594,Z2133,Z2133⟩,⟨Z2847,Z6444,Z2847,Z2847⟩⟩,⟨⟨(R Z693 u16 16),(R Z4182 u78 78),(R (R Z7494 u44 44) u108 108),(R Z693 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5180 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2325 109),Z5703,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2997,Z6656,Z2997,Z2997⟩⟩,⟨⟨(R u84 Z1032 84),Z4403,Z7701,(R u84 Z1032 84)⟩,⟨Z1791,(R Z5289 u103 103),Z1791,Z1791⟩,⟨(R u49 Z2525 49),Z5854,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u64 Z3278 64),Z6884,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3399,Z6915,(R u65 Z28 65)⟩,⟨Z1098,Z4454,(R (R Z7751 u44 44) u108 108),Z1098⟩,⟨(R Z1844 u44 44),Z5427,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2578 49),Z5996,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z247,Z3642,Z7086,Z247⟩,⟨(R u96 (R u84 Z1245 84) 96),Z4662,(R u96 (R u84 Z1245 84) 96),(R u96 (R u84 Z1245 84) 96)⟩,⟨Z1990,(R Z5524 u103 103),Z1990,Z1990⟩,⟨Z2764,Z6200,Z2764,Z2764⟩⟩,⟨⟨Z505,Z3875,Z7266,Z505⟩,⟨Z1409,(R Z5117 u78 78),Z1409,Z1409⟩,⟨(R Z2184 u108 108),(R Z5630 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2882,Z6496,Z2882,Z2882⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4231,(R (R Z7550 u44 44) u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5225,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R Z2381 u78 78),Z5786,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3051 u127 127),(R (R Z6757 u44 44) u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,Z6966,(R u65 Z62 65)⟩,⟨Z1134,Z4494,(R (R Z7797 u44 44) u108 108),Z1134⟩,⟨Z1871,Z5450,Z1871,Z1871⟩,⟨(R u113 Z2617 113),Z6058,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,Z3707,Z7133,Z300⟩,⟨Z1311,Z4702,Z1311,Z1311⟩,⟨(R u8 Z2039 8),Z5555,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2783,Z6280,Z2783,Z2783⟩⟩,⟨⟨Z554,(R Z4129 u78 78),Z7314,Z554⟩,⟨(R u96 Z1452 96),(R Z5136 u78 78),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2232,(R Z5664 u103 103),Z2232,Z2232⟩,⟨Z2946,Z6554,Z2946,Z2946⟩⟩,⟨⟨Z934,Z4335,Z7637,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5244,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2470 80),Z5808,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3093,Z6818,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3531,Z6992,(R u1 Z99 1)⟩,⟨Z1160,Z4583,Z1160,Z1160⟩,⟨Z1945,Z5478,Z1945,Z1945⟩,⟨(R u84 Z2667 84),Z6102,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3758,Z7175,(R (R Z351 u72 72) u103 103)⟩,⟨Z1347,(R Z5063 u78 78),Z1347,Z1347⟩,⟨(R (R Z2081 u72 72) u103 103),Z5575,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6412,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4163 u78 78),(R (R Z7355 u44 44) u108 108),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1490 93),(R (R Z5165 u78 78) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),(R Z5684 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2984,Z6612,Z2984,Z2984⟩⟩,⟨⟨(R u84 Z1019 84),Z4363,(R (R Z7667 u44 44) u108 108),(R u84 Z1019 84)⟩,⟨Z1759,Z5274,Z1759,Z1759⟩,⟨(R u113 Z2512 113),(R Z5833 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3207 u128 128),Z6858,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3574,(R (R Z7018 u44 44) u108 108),Z141⟩,⟨Z1200,(R Z4623 u103 103),Z1200,Z1200⟩,⟨Z1967,Z5497,Z1967,Z1967⟩,⟨Z2731,Z6148,Z2731,Z2731⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3810,Z7238,(R (R u8 Z379 8) u16 16)⟩,⟨Z1375,(R Z5096 u78 78),Z1375,Z1375⟩,⟨Z2153,Z5611,Z2153,Z2153⟩,⟨Z2852,Z6456,Z2852,Z2852⟩⟩,⟨⟨Z724,Z4195,Z7506,Z724⟩,⟨(R u29 Z1510 29),(R Z5185 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2330 45),Z5755,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u63 Z3006 63),Z6680,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u84 Z1036 84),Z4414,Z7710,(R u84 Z1036 84)⟩,⟨(R Z1813 u103 103),Z5294,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2530 49),Z5860,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3320,Z6890,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3432,Z6946,(R u65 Z32 65)⟩,⟨Z1111,Z4462,(R (R Z7769 u44 44) u108 108),Z1111⟩,⟨Z1851,Z5434,Z1851,Z1851⟩,⟨(R u49 Z2589 49),Z6012,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3653,Z7102,(R u8 Z261 8)⟩,⟨(R u29 Z1266 29),Z4667,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1998,Z5529,Z1998,Z1998⟩,⟨Z2771,Z6238,Z2771,Z2771⟩⟩,⟨⟨(R Z509 u76 76),Z3879,(R (R Z7273 u44 44) u108 108),(R Z509 u76 76)⟩,⟨Z1413,(R Z5121 u78 78),Z1413,Z1413⟩,⟨(R Z2188 u108 108),Z5635,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2889,Z6512,Z2889,Z2889⟩⟩,⟨⟨Z883,Z4240,Z7576,Z883⟩,⟨(R u93 Z1593 93),Z5229,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z5792 u103 103),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3056,Z6770,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,Z6974,(R u65 Z66 65)⟩,⟨Z1142,Z4506,(R (R Z7801 u44 44) u108 108),Z1142⟩,⟨(R u109 Z1905 109),(R Z5465 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2650 u20 20),Z6072,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u8 Z306 8),Z3716,Z7146,(R u8 Z306 8)⟩,⟨Z1321,Z4711,Z1321,Z1321⟩,⟨(R u8 Z2045 8),(R Z5560 u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2787,Z6353,Z2787,Z2787⟩⟩,⟨⟨(R Z559 u76 76),(R Z4134 u78 78),(R (R Z7325 u44 44) u108 108),(R Z559 u76 76)⟩,⟨(R u29 Z1469 29),(R Z5151 u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2238 u108 108),Z5669,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2958,Z6570,Z2958,Z2958⟩⟩,⟨⟨(R Z958 u20 20),Z4344,Z7643,(R Z958 u20 20)⟩,⟨Z1712,(R Z5250 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2491 49),Z5814,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6831,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3540,Z7001,(R u1 Z103 1)⟩,⟨Z1169,Z4594,Z1169,Z1169⟩,⟨Z1949,(R Z5483 u103 103),Z1949,Z1949⟩,⟨Z2671,Z6118,Z2671,Z2671⟩⟩,⟨⟨(R u8 Z357 8),Z3762,(R (R Z7181 u44 44) u108 108),(R u8 Z357 8)⟩,⟨Z1354,(R Z5067 u78 78),Z1354,Z1354⟩,⟨(R u45 Z2089 45),Z5581,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6420,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4171 u78 78),(R (R Z7370 u44 44) u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),(R (R Z5169 u78 78) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z5691,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2988,Z6624,Z2988,Z2988⟩⟩,⟨⟨(R u84 Z1024 84),Z4384,(R (R Z7671 u44 44) u108 108),(R u84 Z1024 84)⟩,⟨Z1763,Z5279,Z1763,Z1763⟩,⟨(R u113 Z2516 113),Z5841,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z6863 u44 44) u108 108),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3591,Z7028,(R u84 Z177 84)⟩,⟨(R u8 Z1211 8),(R Z4636 u103 103),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1971,Z5503,Z1971,Z1971⟩,⟨Z2748,Z6164,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z440 65),Z3823,Z7242,(R u65 Z440 65)⟩,⟨Z1383,(R Z5100 u78 78),Z1383,Z1383⟩,⟨(R Z2159 u44 44),(R Z5617 u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u64 Z2857 64),Z6464,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4206,Z7513,(R Z748 u16 16)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5208,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u45 Z2334 45),(R Z5764 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3028,Z6713,Z3028,Z3028⟩⟩,⟨⟨(R u84 Z1040 84),Z4432,(R (R Z7716 u44 44) u108 108),(R u84 Z1040 84)⟩,⟨Z1818,Z5300,Z1818,Z1818⟩,⟨(R u113 Z2550 113),Z5869,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3333,Z6896,Z3333,Z3333⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36660 ok36660)
