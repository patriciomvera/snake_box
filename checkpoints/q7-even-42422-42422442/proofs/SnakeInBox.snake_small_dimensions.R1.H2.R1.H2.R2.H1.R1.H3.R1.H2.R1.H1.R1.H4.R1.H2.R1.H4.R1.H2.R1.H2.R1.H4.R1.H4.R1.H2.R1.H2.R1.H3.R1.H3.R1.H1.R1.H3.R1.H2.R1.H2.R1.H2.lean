import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s23577 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597566) (lf 57349) (lf 57349)) (node (lf 8707709974640019669132) (lf 6715398554930970476572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192783) (lf 698140415546802196) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407344877742) (lf 7674737344151785357360) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11476770955) (lf 136351522775092) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025196665124454420) (lf 1117015864433705004) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348821) (lf 1098979474550980664) (lf 53332287348821) (lf 53332287348821)) (lf 1117028513516142806)) (node (node (lf 954848892909928580) (lf 105563585773596) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466539) (lf 1117015865104793654) (lf 1466539) (lf 1466539)) (node (lf 6376054863) (lf 8781587002582412951560) (lf 6376054863) (lf 6376054863)) (lf 3375389)) (node (node (lf 1351717) (lf 123157516910646) (lf 1351717) (lf 1351717)) (node (lf 12027736550504854519879) (lf 698134917183275016) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15503777959) (lf 6124994653782087483412) (lf 15503777959) (lf 15503777959)) (lf 3244369))) (node (node (node (lf 1597587) (lf 1135014318951071772) (lf 1597587) (lf 1597587)) (node (lf 131403384938639) (lf 9298167905236374257692) (lf 131403384938639) (lf 131403384938639)) (node (lf 131955422757064) (lf 1130504671606538262) (lf 131955422757064) (lf 131955422757064)) (node (lf 16175177905) (lf 9076770976141740277840) (lf 16175177905) (lf 16175177905))) (node (node (lf 774704907278172292) (lf 1080971125838446656) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424767508519) (lf 819750798149206062) (lf 65424767508519) (lf 65424767508519)) (node (lf 1117012018962530504) (lf 1107999867945271376) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 1024123)) (node (node (lf 963857191810515078) (lf 10603839518) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107741) (lf 1117015865775882304) (lf 8389107741) (lf 8389107741)) (node (lf 15101305041) (lf 6493929530858903093260) (lf 15101305041) (lf 15101305041)) (lf 3326245)) (node (node (lf 15503646887) (lf 116561655005256) (lf 15503646887) (lf 15503646887)) (node (lf 5973352521) (lf 936833943771676680) (lf 5973352521) (lf 5973352521)) (node (lf 16040960235) (lf 7969930269934786052116) (lf 16040960235) (lf 16040960235)) (lf 3342691))) (node (node (node (lf 11074117765) (lf 900827139401121836) (lf 11074117765) (lf 11074117765)) (node (lf 7583834161) (lf 1008893184392675358) (lf 7583834161) (lf 7583834161)) (node (lf 134704738771155) (lf 1071946881670430756) (lf 134704738771155) (lf 134704738771155)) (lf 13724904574675183108148)) (node (node (lf 95667109314694) (lf 1080976071694614604) (lf 95667109314694) (lf 95667109314694)) (node (lf 1515577) (lf 8265096203806836424750) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 7674485120582419595272) (lf 1826971) (lf 1826971)) (lf 8523849841)) (node (node (lf 10478164998020038606860) (lf 131952938975276) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309039) (lf 954875279644983372) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 8707836057283482812428) (lf 1892515) (lf 1892515)) (lf 3424565)) (node (node (lf 1515697) (lf 14362001486) (lf 1515697) (lf 1515697)) (node (lf 1053954476615417994) (lf 1130493675819008012) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057873069) (lf 9076734915458884042774) (lf 132507057873069) (lf 132507057873069)) (lf 3416479))) (node (node (node (lf 13355786375) (lf 918829992434565166) (lf 13355786375) (lf 13355786375)) (node (lf 12148170899) (lf 8855220876281263800364) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 1130504673351368752) (lf 135804250415303) (lf 135804250415303)) (lf 9298276040563618382004)) (node (node (lf 1225023082331226120) (lf 136355549306992) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 499755) (lf 98964502855732) (lf 499755) (lf 499755)) (node (lf 15101305045) (lf 7305703361494888349704) (lf 15101305045) (lf 15101305045)) (lf 3514795)) (node (node (lf 8191210140077751713934) (lf 11677974574) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575601) (lf 1135043459767304276) (lf 12953575601) (lf 12953575601)) (node (lf 16443613413) (lf 6494001589552452780046) (lf 16443613413) (lf 16443613413)) (lf 3293509)) (node (node (lf 59926403964965) (lf 14362329174) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472097464460) (lf 1098963530625744908) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368015970476) (lf 9076689887159191650340) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 13423370312)))) (node (node (node (node (lf 1138821) (lf 783715955829489692) (lf 1138821) (lf 1138821)) (node (lf 61026184060967) (lf 9297969746852769595420) (lf 61026184060967) (lf 61026184060967)) (node (lf 62128917192781) (lf 792718756500865044) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211025) (lf 8781587024572645507120) (lf 7584211025) (lf 7584211025))) (node (node (lf 13624500363) (lf 900827140072210486) (lf 13624500363) (lf 13624500363)) (node (lf 103916265447573) (lf 9298239971626505338924) (lf 103916265447573) (lf 103916265447573)) (node (lf 1549291054346977364) (lf 936857584546742342) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 1117028512710705334)) (node (node (lf 954862087519248516) (lf 117658213859356) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 2056363) (lf 136351656689718) (lf 2056363) (lf 2056363)) (node (lf 6375989279) (lf 6493893502061884063756) (lf 6375989279) (lf 6375989279)) (lf 3490077)) (node (node (lf 11611185285) (lf 12214845494) (lf 11611185285) (lf 11611185285)) (node (lf 1035945575462789314) (lf 1130485978969063432) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2040039) (lf 6493992585651732906004) (lf 2040039) (lf 2040039)) (lf 3211609))) (node (node (node (lf 1409359877) (lf 878296495940796446) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959783715651726) (lf 7895981169550786134046) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 1062934734277804054) (lf 5839167571) (lf 5839167571)) (lf 1990771)) (node (node (lf 7527046286980775231620) (lf 105564056043584) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424633159703) (lf 900815588220796974) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007709) (lf 1099008061853302892) (lf 1007709) (lf 1007709)) (lf 2056427)) (node (node (lf 7896026205551422750854) (lf 16644292638) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980123837) (lf 963880277192065096) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 7674584201973245181964) (lf 942181) (lf 942181)) (lf 3309863)) (node (node (lf 12416508069) (lf 16644636744) (lf 12416508069) (lf 12416508069)) (node (lf 14027399367) (lf 1062934733338279944) (lf 14027399367) (lf 14027399367)) (node (lf 16040943787) (lf 6493992586751244533782) (lf 16040943787) (lf 16040943787)) (lf 3457393))) (node (node (node (lf 1006706695) (lf 107213927071788) (lf 1006706695) (lf 1006706695)) (node (lf 132503030849709) (lf 86869874950174) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002018649834406036) (lf 1130500274633703462) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664576181)) (node (node (lf 1006739465) (lf 1135019269370642508) (lf 1006739465) (lf 1006739465)) (node (lf 171528109367350) (lf 1117015864567922734) (lf 171528109367350) (lf 171528109367350)) (node (lf 1663131) (lf 7674512142180183867400) (lf 1663131) (lf 1663131)) (lf 8523751489)) (node (node (lf 12684861581) (lf 98967723868206) (lf 12684861581) (lf 12684861581)) (node (lf 8523341871) (lf 1008918475173527628) (lf 8523341871) (lf 8523341871)) (node (lf 1990851) (lf 8781316789903305113614) (lf 1990851) (lf 1990851)) (lf 3309881)) (node (node (lf 1400875) (lf 16912449614) (lf 1400875) (lf 1400875)) (node (lf 7315628109) (lf 1130500272888872972) (lf 7315628109) (lf 7315628109)) (node (lf 139104396091621) (lf 9002758795676143108132) (lf 139104396091621) (lf 139104396091621)) (lf 3441023))) (node (node (node (lf 11208417415) (lf 1008901980485435427) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 810742499382820908) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 972874286937866288) (lf 118211661586583) (lf 118211661586583)) (lf 2023543)) (node (node (lf 82814444134824463330082835) (lf 131954482593904) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 516139) (lf 1117015864970575924) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 8781442887394336833544) (lf 14832804045) (lf 14832804045)) (lf 3293449)) (node (node (lf 15101075613) (lf 12080234548) (lf 15101075613) (lf 15101075613)) (node (lf 869299194305118384) (lf 1117015867252277334) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449927719) (lf 6789194530728616263694) (lf 7449927719) (lf 7449927719)) (lf 3227975)) (node (node (lf 59926403915789) (lf 15033417824) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806735) (lf 738675560569667598) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574799) (lf 9002947946860493013028) (lf 69826572574799) (lf 69826572574799)) (lf 1597518)))) (node (node (node (node (lf 1138823) (lf 900827138327379996) (lf 1138823) (lf 1138823)) (node (lf 91276186993368266130636814) (lf 900805695837372444) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7583965257) (lf 1062934734143586324) (lf 7583965257) (lf 7583965257)) (node (lf 7583965233) (lf 8781541992974418231352) (lf 7583965233) (lf 7583965233))) (node (node (lf 5167620109) (lf 1135014320695902262) (lf 5167620109) (lf 5167620109)) (node (lf 9002857885867424759972) (lf 1135001672554086444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509781) (lf 1062958374113345606) (lf 123709622509781) (lf 123709622509781)) (lf 136905775554745)) (node (node (lf 10256777031044682629126) (lf 138548935098396) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575925) (lf 7822338327135587500096) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 6124985642184786214924) (lf 14967038111) (lf 14967038111)) (lf 3440927)) (node (node (lf 8412526040113556504708) (lf 116561118134336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 792708304429342728) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2040037) (lf 9002758786880050085908) (lf 2040037) (lf 2040037)) (lf 3473755))) (node (node (node (lf 106501) (lf 136350381883422) (lf 106501) (lf 106501)) (node (lf 35737416622125) (lf 1116988375703076894) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 1130494776941264932) (lf 14430134419) (lf 14430134419)) (lf 16443662515)) (node (node (lf 5301854223) (lf 963880284506996808) (lf 5301854223) (lf 5301854223)) (node (lf 135802102669463) (lf 7822338317239982850094) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608356753915930) (lf 5460866824533992112136) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139104664527037)) (node (node (lf 1286299) (lf 98967589650476) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 8265105225299742343240) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 7674638245168773726220) (lf 1892581) (lf 1892581)) (lf 3457325)) (node (node (lf 1450151) (lf 116561923440716) (lf 1450151) (lf 1450151)) (node (lf 14564335817) (lf 1107970729612066824) (lf 14564335817) (lf 14564335817)) (node (lf 68727060930637) (lf 6494001593950499291158) (lf 68727060930637) (lf 68727060930637)) (lf 3211639))) (node (node (node (lf 2617368583) (lf 1080971124496269356) (lf 2617368583) (lf 2617368583)) (node (lf 12953460909) (lf 8855446048566051340318) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 1130512369261789222) (lf 1761367) (lf 1761367)) (lf 139104933028021)) (node (node (lf 5435940873) (lf 16644595790) (lf 5435940873) (lf 5435940873)) (node (lf 12953526455) (lf 136351119818798) (lf 12953526455) (lf 12953526455)) (node (lf 6510321741) (lf 7305586267904576503816) (lf 6510321741) (lf 6510321741)) (lf 8389402689)) (node (node (lf 10551816850382935736334) (lf 112161863598126) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575583) (lf 1080987063388209230) (lf 12953575583) (lf 12953575583)) (node (lf 893029) (lf 7305586271203111387150) (lf 893029) (lf 893029)) (lf 3350935)) (node (node (lf 15772000427) (lf 131955623329876) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082829) (lf 936825693675937804) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091565) (lf 7674638258362913259556) (lf 139104396091565) (lf 139104396091565)) (lf 10940039198))) (node (node (node (lf 4899020807) (lf 1080971124630487086) (lf 4899020807) (lf 4899020807)) (node (lf 64324987412517) (lf 7822338316140471222316) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116066455) (lf 1098975076504469552) (lf 135804116066455) (lf 135804116066455)) (lf 13798700558169410289718)) (node (node (lf 1220629) (lf 16644595838) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 8855337975369133785142) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 7674674271766769500168) (lf 14832738461) (lf 14832738461)) (lf 3408145)) (node (node (lf 15033958558) (lf 131953475846196) (lf 15033958558) (lf 15033958558)) (node (lf 5704884297) (lf 136353804173398) (lf 5704884297) (lf 5704884297)) (node (lf 1958119) (lf 9076590795872761413646) (lf 1958119) (lf 1958119)) (lf 3375437)) (node (node (lf 90673421238057828838834188) (lf 16913465468) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364581849158054887438) (lf 891797947900542990) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 69826438094895) (lf 7305739406784581795878) (lf 69826438094895) (lf 69826438094895)) (lf 15033983072)))) (node (node (node (node (lf 1204363) (lf 1080953531236483100) (lf 1204363) (lf 1204363)) (node (lf 97318524477583) (lf 1117004868243521564) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178579145) (lf 738675561106538518) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107185) (lf 8781587036667273412678) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 95118293049477) (lf 918841539252813888) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424645268) (lf 7084369475098456277038) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622493385) (lf 972891879123910736) (lf 123709622493385) (lf 123709622493385)) (lf 16712114361)) (node (node (lf 118208171532435) (lf 98966650126366) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074909) (lf 8265105220901695832128) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600517712) (lf 7674512144379207122956) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195173)) (node (node (lf 10847144912192639614982) (lf 16644571200) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4899528713) (lf 828747552714588168) (lf 4899528713) (lf 4899528713)) (node (lf 2040009) (lf 8781442893991406600212) (lf 2040009) (lf 2040009)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 783720904101576748) (lf 9463472261) (lf 9463472261)) (node (lf 62126769446959) (lf 8264961087021922041886) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852466261) (lf 1130504672546062372) (lf 7852466261) (lf 7852466261)) (lf 9224480056519836713138)) (node (node (lf 96217938911371) (lf 109964250038344) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651925142) (lf 1080959575597367342) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 7969624018563054534664) (lf 1810587) (lf 1810587)) (lf 1139548160517701820)) (node (node (lf 1286173) (lf 11543363628) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 1008918473160114252) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 7674674273965792755724) (lf 1876131) (lf 1876131)) (lf 3457327)) (node (node (lf 12416491657) (lf 16644669516) (lf 12416491657) (lf 12416491657)) (node (lf 1663051) (lf 666609718919331852) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 7305703369191469744150) (lf 68726792233005) (lf 68726792233005)) (lf 3342711))) (node (node (node (lf 4765048839) (lf 1135014320024813612) (lf 4765048839) (lf 4765048839)) (node (lf 1080969475564880044) (lf 136350046076958) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 65426780905495) (lf 1062940781927301158) (lf 65426780905495) (lf 65426780905495)) (lf 139104664461493)) (node (node (lf 5436219405) (lf 136354475565152) (lf 5436219405) (lf 5436219405)) (node (lf 136902151184565) (lf 864790092957876276) (lf 136902151184565) (lf 136902151184565)) (node (lf 6241820701) (lf 6494001586253917896712) (lf 6241820701) (lf 6241820701)) (lf 3219847)) (node (node (lf 86441664369572064459407374) (lf 123156980039726) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 138555109113934) (lf 1581121) (lf 1581121)) (node (lf 827429) (lf 6789140487533087719438) (lf 827429) (lf 827429)) (lf 3506497)) (node (node (lf 1417261) (lf 123159664394326) (lf 1417261) (lf 1417261)) (node (lf 1062970472298815690) (lf 1062934733606715404) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104127393965) (lf 9002803831672416895012) (lf 139104127393965) (lf 139104127393965)) (lf 12215148598))) (node (node (node (lf 1006739467) (lf 95668451393582) (lf 1006739467) (lf 1006739467)) (node (lf 33538661720085) (lf 9298113870836938735660) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076770979996205891734) (lf 936849887965347896) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905775440087)) (node (node (lf 99516339626131) (lf 94568469331996) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564851) (lf 1008906378532208694) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 8781541966586139164680) (lf 6510338135) (lf 6510338135)) (lf 3358995)) (node (node (lf 1351843) (lf 105565330604086) (lf 1351843) (lf 1351843)) (node (lf 1459221260487163908) (lf 136354475262048) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 16577847527) (lf 7674737325460087685134) (lf 16577847527) (lf 16577847527)) (lf 3539277)) (node (node (lf 6936768500368374268044) (lf 8264852999531353325596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412365) (lf 972862741193359374) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080995317913796782) (lf 9076689888258703278118) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 2031811))))) (node (node (node (node (node (lf 155653) (lf 734173611149213724) (lf 155653) (lf 155653)) (node (lf 8707709976289488437388) (lf 7822203199355556839452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223439) (lf 1130493676355878932) (lf 6510223439) (lf 6510223439)) (node (lf 1974385) (lf 7969885249331675054128) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 1135006073083625524) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593222676) (lf 9298167914032467279916) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106603593) (lf 1130537659237564472) (lf 48934106603593) (lf 48934106603593)) (lf 1117028513516142774)) (node (node (lf 954862087519248530) (lf 109961632350236) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1466523) (lf 9298167919530025418806) (lf 1466523) (lf 1466523)) (node (lf 8523604055) (lf 9002947931467330224136) (lf 8523604055) (lf 8523604055)) (lf 3391773)) (node (node (lf 10773348923200854310916) (lf 131953610063926) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736546106405347334) (lf 698136016694919176) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16712081639) (lf 9002686729286012026900) (lf 16712081639) (lf 16712081639)) (lf 3539285))) (node (node (node (lf 7158066364012550996100) (lf 89620667678748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7010555477762724118670) (lf 1008892086894460956) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131956429430988) (lf 1130512368188047382) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057660081) (lf 9076870055333542608976) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 918820095354028164) (lf 136352328081472) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424767508503) (lf 7379562416274619760686) (lf 65424767508503) (lf 65424767508503)) (node (lf 1117015867454554312) (lf 1130538760359821392) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 1040507)) (node (node (lf 963870386419851410) (lf 117658348077086) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953559221) (lf 1117024661869035584) (lf 12953559221) (lf 12953559221)) (node (lf 15101272273) (lf 6125057699778824273932) (lf 15101272273) (lf 15101272273)) (lf 3162407)) (node (node (lf 100617059360903) (lf 117661166649416) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436416009) (lf 1130517864806744072) (lf 5436416009) (lf 5436416009)) (node (lf 15906726091) (lf 8707800032884510294036) (lf 15906726091) (lf 15906726091)) (lf 3244397))) (node (node (node (lf 11074183301) (lf 918828892922937388) (lf 11074183301) (lf 11074183301)) (node (lf 11216124835161333678124) (lf 1080950779504345118) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 134704738771093) (lf 1130537657895387172) (lf 134704738771093) (lf 134704738771093)) (lf 139104933028083)) (node (node (lf 95668115988618) (lf 1080976073842098252) (lf 95668115988618) (lf 95668115988618)) (node (lf 35737953558581) (lf 1117009267498057774) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 8781289765007005958152) (lf 1728715) (lf 1728715)) (lf 8523849825)) (node (node (lf 85837127663780156267462668) (lf 16644407340) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309023) (lf 1117010369022967884) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 9003074034455920082956) (lf 1990891) (lf 1990891)) (lf 3424567)) (node (node (lf 1450121) (lf 15033172046) (lf 1450121) (lf 1450121)) (node (lf 1679437) (lf 747682759690207244) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 6494001601647080685604) (lf 139104127639757) (lf 139104127639757)) (lf 3539325))) (node (node (node (lf 10134610055) (lf 918841538044854318) (lf 10134610055) (lf 10134610055)) (node (lf 16308936883) (lf 7527082324569524437036) (lf 16308936883) (lf 16308936883)) (node (lf 119311441649815) (lf 891809493645049904) (lf 119311441649815) (lf 119311441649815)) (lf 9150688575524852891828)) (node (node (lf 1225023082331209736) (lf 136355549569136) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 499739) (lf 1117009267900710964) (lf 499739) (lf 499739)) (node (lf 15101305037) (lf 7674638242969750470664) (lf 15101305037) (lf 15101305037)) (lf 3547567)) (node (node (lf 12953313437) (lf 105565196386356) (lf 12953313437) (lf 12953313437)) (node (lf 12953559225) (lf 136353669955668) (lf 12953559225) (lf 12953559225)) (node (lf 15906676901) (lf 6789149494732342476814) (lf 15906676901) (lf 15906676901)) (lf 3342661)) (node (node (lf 26941055082509) (lf 131956428636256) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472298815628) (lf 1107970729880502284) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 9298226494919463764140) (lf 7969930278730879074340) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 13691543628)))) (node (node (node (node (lf 1204357) (lf 878297595318222876) (lf 1204357) (lf 1204357)) (node (lf 61026184060943) (lf 810733703289798684) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510223437) (lf 828747553519894548) (lf 6510223437) (lf 6510223437)) (node (lf 7584210993) (lf 8781623053369664536624) (lf 7584210993) (lf 7584210993))) (node (node (lf 7453250302387237781643) (lf 963877534855512118) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 1080958477025542188) (lf 101716973625493) (lf 101716973625493)) (node (lf 1549287205854937160) (lf 1130517868967493702) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 1112522164304265398)) (node (node (lf 1237015) (lf 123155772080156) (lf 1237015) (lf 1237015)) (node (lf 2056347) (lf 900825483825446976) (lf 2056347) (lf 2056347)) (node (lf 8523603999) (lf 6789041407241773760524) (lf 8523603999) (lf 8523603999)) (lf 3522845)) (node (node (lf 12148056197) (lf 109964048269376) (lf 12148056197) (lf 12148056197)) (node (lf 963880284776317062) (lf 738675560167014408) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892553) (lf 7674584206371291693076) (lf 1892553) (lf 1892553)) (lf 3277145))) (node (node (node (lf 2483101701) (lf 900827138461597726) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715618958) (lf 7895990176750040891422) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 1130534358420930582) (lf 14430150867) (lf 14430150867)) (lf 7986913395)) (node (node (lf 918828892453707908) (lf 107215269642304) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730989123407855638) (lf 7896107279136445759534) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778315) (lf 1108015261108060268) (lf 778315) (lf 778315)) (lf 2072701)) (node (node (lf 237595) (lf 138549069316126) (lf 237595) (lf 237595)) (node (lf 12685058221) (lf 1135017065582280776) (lf 12685058221) (lf 12685058221)) (node (lf 827427) (lf 8707601870102859120652) (lf 827427) (lf 827427)) (lf 3326247)) (node (node (lf 11208532105) (lf 138551887888456) (lf 11208532105) (lf 11208532105)) (node (lf 14564270279) (lf 1071941932593037320) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023324234301610) (lf 7674584207470803320854) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3482023))) (node (node (node (lf 1543577607) (lf 1008900885470511148) (lf 1543577607) (lf 1543577607)) (node (lf 12953460911) (lf 1117009266424315934) (lf 12953460911) (lf 12953460911)) (node (lf 1098997070630109332) (lf 828753601303609382) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 134706483601589)) (node (node (lf 3288457229) (lf 112161125810252) (lf 3288457229) (lf 3288457229)) (node (lf 171528109367348) (lf 1008901982499110958) (lf 171528109367348) (lf 171528109367348)) (node (lf 9224371956932425629850) (lf 7969660047360073564168) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8523620417)) (node (node (lf 121506572181645) (lf 100067235512366) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341855) (lf 1135023662652096590) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 6051207674188580175886) (lf 1990819) (lf 1990819)) (lf 3359035)) (node (node (lf 3154485291) (lf 1032270) (lf 3154485291) (lf 3154485291)) (node (lf 7315496973) (lf 828747552983023628) (lf 7315496973) (lf 7315496973)) (node (lf 132507057823949) (lf 9076545771971115532324) (lf 132507057823949) (lf 132507057823949)) (lf 3473791))) (node (node (node (lf 13355901063) (lf 1008901984982138926) (lf 13355901063) (lf 13355901063)) (node (lf 31339638579237) (lf 7896071249239915102252) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164759) (lf 1062946279485440048) (lf 135804116164759) (lf 135804116164759)) (lf 69826975031351)) (node (node (lf 10134659219) (lf 138555109433468) (lf 10134659219) (lf 10134659219)) (node (lf 417835) (lf 1008905281033994292) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 9002803816279254106120) (lf 16980353237) (lf 16980353237)) (lf 3326217)) (node (node (lf 12886196380) (lf 116560312827956) (lf 12886196380) (lf 12886196380)) (node (lf 1630403) (lf 1008923972731666518) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 7305703364793423233038) (lf 7986798663) (lf 7986798663)) (lf 3260743)) (node (node (lf 90671650296583557193433100) (lf 16644964464) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 61028197523471) (lf 747682759824424974) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574767) (lf 9076734923155465437220) (lf 69826572574767) (lf 69826572574767)) (lf 14228414548)))) (node (node (node (node (lf 1204359) (lf 918823944650850332) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169894) (lf 7822338307344378200092) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7584096337) (lf 1071941933398343700) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488510795824) (lf 8781587028970692018232) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5167751181) (lf 107214598553654) (lf 5167751181) (lf 5167751181)) (node (lf 9002857885867424759956) (lf 810743595673223214) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441764553) (lf 1071965573368102982) (lf 119311441764553) (lf 119311441764553)) (lf 16712130777)) (node (node (lf 10256777044238822162438) (lf 10470015004) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575917) (lf 963875879145553984) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 6493920523659648335884) (lf 1843297) (lf 1843297)) (lf 3473695)) (node (node (lf 1368103) (lf 117660629778496) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 792718755695558664) (lf 1646665) (lf 1646665)) (node (lf 16712081609) (lf 9076545763175022510100) (lf 16712081609) (lf 16712081609)) (lf 3539291))) (node (node (node (lf 2483200005) (lf 1134996726899245086) (lf 2483200005) (lf 2483200005)) (node (lf 3288719405) (lf 9297942726354516951070) (lf 3288719405) (lf 3288719405)) (node (lf 8929188018558074372242) (lf 792723704772952100) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577880275)) (node (node (lf 5301985295) (lf 1080973874818842696) (lf 5301985295) (lf 5301985295)) (node (lf 135801968320663) (lf 8265060175009817395246) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827037) (lf 6493884492663606050824) (lf 1827037) (lf 1827037)) (lf 1139548161054703836)) (node (node (lf 1302683) (lf 105564659515436) (lf 1302683) (lf 1302683)) (node (lf 16980091053) (lf 1117024662405906504) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 8707655913298387664908) (lf 1925349) (lf 1925349)) (lf 3506477)) (node (node (lf 1515687) (lf 117661435084876) (lf 1515687) (lf 1515687)) (node (lf 14027399305) (lf 1130538755527983112) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930605) (lf 7305658333195195957270) (lf 68727060930605) (lf 68727060930605)) (lf 3252619))) (node (node (node (lf 4764852231) (lf 136350985904172) (lf 4764852231) (lf 4764852231)) (node (lf 16174686381) (lf 1117015863494180894) (lf 16174686381) (lf 16174686381)) (node (lf 65426915254343) (lf 936839992360697894) (lf 65426915254343) (lf 65426915254343)) (lf 136905641205973)) (node (node (lf 5436219407) (lf 13087260750) (lf 5436219407) (lf 5436219407)) (node (lf 136902151184567) (lf 8264961099116549947444) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389402717) (lf 6493992579054663139336) (lf 8389402717) (lf 8389402717)) (lf 7584096321)) (node (node (lf 10551960965571011592206) (lf 11677581358) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292335) (lf 136354475016270) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 7674521152677973508110) (lf 7315693605) (lf 7315693605)) (lf 3375425)) (node (node (lf 11745452171) (lf 16644735060) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871693) (lf 936833944040112140) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057627309) (lf 7969786163542802956324) (lf 132507057627309) (lf 132507057627309)) (lf 11544059948))) (node (node (node (lf 1188989884648439812) (lf 136351120121902) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 31339638464533) (lf 7896125292435443646508) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 1107982275759226928) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 13798732086115580952630)) (node (node (lf 46732801187861) (lf 138549404876924) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548459) (lf 900819989488533558) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 7674737322161552801800) (lf 16980353181) (lf 16980353181)) (lf 3457297)) (node (node (lf 15033958556) (lf 16644472884) (lf 15033958556) (lf 15033958556)) (node (lf 6778691661) (lf 1117024664016519264) (lf 6778691661) (lf 6778691661)) (node (lf 2023655) (lf 7305739393590442262542) (lf 2023655) (lf 2023655)) (lf 3391821)) (node (node (lf 90673421238059478307602444) (lf 2031742) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644900102929465358) (lf 1130512367651176462) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090799) (lf 7674737338654227218470) (lf 132507192090799) (lf 132507192090799)) (lf 16107462768)))) (node (node (node (node (lf 1335435) (lf 1080971123422527516) (lf 1335435) (lf 1335435)) (node (lf 131403519221903) (lf 1134992876326469660) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353741) (lf 1130494776001740822) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194321) (lf 9002947965552190685254) (lf 16175194321) (lf 16175194321))) (node (node (lf 112710479093893) (lf 107215269249088) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 7896026214343152943150) (lf 1499191) (lf 1499191)) (node (lf 136904298930389) (lf 1062963871671484496) (lf 136904298930389) (lf 136904298930389)) (lf 136905641107641)) (node (node (lf 118208171532423) (lf 105563719991326) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107765) (lf 8855401031261475225664) (lf 8389107765) (lf 8389107765)) (node (lf 15101321433) (lf 7969660049559096819724) (lf 15101321433) (lf 15101321433)) (lf 3227941)) (node (node (lf 88859811120685952352403462) (lf 138551351017536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 1130504670667014152) (lf 48933703852103) (lf 48933703852103)) (node (lf 1117024664420122824) (lf 7674674278363839266836) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3490145))) (node (node (node (lf 10000343173) (lf 878297596391964716) (lf 10000343173) (lf 10000343173)) (node (lf 7583703087) (lf 7896125284738862252062) (lf 7583703087) (lf 7583703087)) (node (lf 5973385237) (lf 1130517866685792292) (lf 5973385237) (lf 5973385237)) (lf 2007157)) (node (node (lf 96217938911367) (lf 112161125417036) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076626847213796245654) (lf 136351119425582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 6493893499862860808200) (lf 1827027) (lf 1827027)) (lf 9335178535360133824700)) (node (node (lf 10478020865789331144716) (lf 116559775957036) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592303) (lf 136353132691532) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 8707691942095406694412) (lf 1925351) (lf 1925351)) (lf 3506479)) (node (node (lf 1515685) (lf 138552156323916) (lf 1515685) (lf 1515685)) (node (lf 5302231115) (lf 1130484879725854732) (lf 5302231115) (lf 5302231115)) (node (lf 110016382146554406048989228) (lf 7674638250666331865110) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3449251))) (node (node (node (lf 9597689991) (lf 94568939765804) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 7527055302971760164908) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1071947981182058534) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 139104664330421)) (node (node (lf 5436219401) (lf 1135030262339436640) (lf 5436219401) (lf 5436219401)) (node (lf 16711622837) (lf 8855337974269622157364) (lf 16711622837) (lf 16711622837)) (node (lf 8389369933) (lf 7305658325498614562824) (lf 8389369933) (lf 8389369933)) (lf 3350935)) (node (node (lf 10671546511) (lf 131953073193006) (lf 10671546511) (lf 10671546511)) (node (lf 4362543153) (lf 16644030542) (lf 4362543153) (lf 4362543153)) (node (lf 1941733) (lf 7305649321597894688782) (lf 1941733) (lf 1941733)) (lf 3547567)) (node (node (lf 26941055131685) (lf 131955757547606) (lf 26941055131685) (lf 26941055131685)) (node (lf 990906280989769868) (lf 1130533258238197772) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9298240007368016167116) (lf 9076590807967389319204) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 12886237248))) (node (node (node (lf 2885804043) (lf 107214061682734) (lf 2885804043) (lf 2885804043)) (node (lf 64324987297813) (lf 1117010366875484204) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061472918) (lf 1130522266074546232) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905775440055)) (node (node (lf 99516339626117) (lf 95667980976156) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564843) (lf 8855401025763917086774) (lf 1564843) (lf 1564843)) (node (lf 6510338127) (lf 9002902895471056437256) (lf 6510338127) (lf 6510338127)) (lf 3195157)) (node (node (lf 1368227) (lf 109963377180726) (lf 1368227) (lf 1368227)) (node (lf 1459221260487196676) (lf 1135030259856408672) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16040911047) (lf 8781587005880947834894) (lf 16040911047) (lf 16040911047)) (lf 3359055)) (node (node (lf 8707709976289488486564) (lf 7527046286976412385308) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434573) (lf 1062934733740933134) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080995317913796782) (lf 8781587019075087368230) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 16912769148))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 774708756574732316) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 1433647) (lf 8264925057125391384604) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 747682760227078164) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946257) (lf 8781541988576371720240) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11476787339) (lf 98966986276916) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740197) (lf 1008900882987483180) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287332425) (lf 1107986673805738040) (lf 53332287332425) (lf 53332287332425)) (lf 1117028513516011702)) (node (node (lf 954862087049461892) (lf 112160655638556) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056371) (lf 1008906380545622070) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 5460875833932270125068) (lf 6376054815) (lf 6376054815)) (lf 3440925)) (node (node (lf 10773348927598900822020) (lf 16644489270) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027736550504451858438) (lf 698139315229851656) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16175128777) (lf 9076473705580984451092) (lf 16175128777) (lf 16175128777)) (lf 3424599))) (node (node (node (lf 1089541) (lf 107212853723164) (lf 1089541) (lf 1089541)) (node (lf 8781505959783715651750) (lf 1135043456009207836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131956429430984) (lf 936833944711200790) (lf 131956429430984) (lf 131956429430984)) (lf 16174948529)) (node (node (lf 918828891447050372) (lf 136352529645632) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 30239992635415) (lf 8855301942174068244526) (lf 30239992635415) (lf 30239992635415)) (node (lf 778333) (lf 1062968269717995608) (lf 778333) (lf 778333)) (lf 2072827)) (node (node (lf 963870385950048390) (lf 123155906297886) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559213) (lf 1135043458425126976) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976714764496) (lf 6493992581253686394892) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211559)) (node (node (lf 127005875364007) (lf 123158724870216) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973286921) (lf 972862740790706184) (lf 5973286921) (lf 5973286921)) (node (lf 15906726059) (lf 9002947938064399990804) (lf 15906726059) (lf 15906726059)) (lf 3309933))) (node (node (node (lf 738671712145571973) (lf 918841537910636588) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 11879702701) (lf 136350045683742) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269854716114) (lf 1130538757407031332) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 136905641320661)) (node (node (lf 95668115988614) (lf 136353133387852) (lf 95668115988614) (lf 95668115988614)) (node (lf 1405158271937331252) (lf 963865986225324078) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 2056403) (lf 6493920521460625080328) (lf 2056403) (lf 2056403)) (lf 8523849793)) (node (node (lf 10537312397) (lf 138550008840236) (lf 10537312397) (lf 10537312397)) (node (lf 8523341879) (lf 963882478899740748) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 6051198666989325418510) (lf 1925315) (lf 1925315)) (lf 3178809)) (node (node (lf 1515657) (lf 16107044942) (lf 1515657) (lf 1515657)) (node (lf 7315529805) (lf 792718755963994124) (lf 7315529805) (lf 7315529805)) (node (lf 139104127639725) (lf 7305658340891777351716) (lf 139104127639725) (lf 139104127639725)) (lf 3359103))) (node (node (node (lf 11208351879) (lf 95668451000366) (lf 11208351879) (lf 11208351879)) (node (lf 16308953267) (lf 7822230229749414133804) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415255) (lf 1130512369932877872) (lf 135804250415255) (lf 135804250415255)) (lf 9298262528114529304756)) (node (node (lf 1204243) (lf 1135039058432458864) (lf 1204243) (lf 1204243)) (node (lf 1007677) (lf 954862085505450036) (lf 1007677) (lf 1007677)) (node (lf 16980386013) (lf 7969786148149640167432) (lf 16980386013) (lf 16980386013)) (lf 3178761)) (node (node (lf 15100797085) (lf 109963242962996) (lf 15100797085) (lf 15100797085)) (node (lf 12953559217) (lf 1135023662786642004) (lf 12953559217) (lf 12953559217)) (node (lf 7986864231) (lf 7305658328797149446158) (lf 7986864231) (lf 7986864231)) (lf 3162439)) (node (node (lf 59926672416805) (lf 16644833376) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028331806791) (lf 698139315632504846) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298240007367613317292) (lf 8707800041680603316260) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 13691805772)))) (node (node (node (node (lf 1335429) (lf 810737553593761820) (lf 1335429) (lf 1335429)) (node (lf 61026049810471) (lf 7896071240443822080028) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965261) (lf 1130504671472320532) (lf 7583965261) (lf 7583965261)) (node (lf 62129856716849) (lf 9076770958549554233392) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1155085) (lf 1080971125167358006) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 1135043457082949676) (lf 134702591025301) (lf 134702591025301)) (node (lf 1549291054346977352) (lf 972886381565771846) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 16712130805)) (node (node (lf 30238650327059) (lf 131951865233436) (lf 30238650327059) (lf 30238650327059)) (node (lf 9224227824150015983770) (lf 7896107289032050409536) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 7674485122781442850828) (lf 15101321431) (lf 15101321431)) (lf 3359007)) (node (node (lf 99517413499013) (lf 112163071557696) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035937878814244998) (lf 747682759421771784) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16712081637) (lf 7305658332095684329492) (lf 16712081637) (lf 16712081637)) (lf 3342681))) (node (node (node (lf 73733) (lf 1008913529518686238) (lf 73733) (lf 73733)) (node (lf 8781505959233624260750) (lf 8264925058224903012382) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309199059) (lf 1130538756467507222) (lf 16309199059) (lf 16309199059)) (lf 16577896691)) (node (node (lf 1171471) (lf 918844288233209928) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 8855337970971087274030) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007711) (lf 1130538762373087342) (lf 1007711) (lf 1007711)) (lf 8389566573)) (node (node (lf 253979) (lf 10604232734) (lf 253979) (lf 253979)) (node (lf 12685058205) (lf 109959619133512) (lf 12685058205) (lf 12685058205)) (node (lf 942183) (lf 9002749775282748817420) (lf 942183) (lf 942183)) (lf 3375405)) (node (node (lf 1368229) (lf 13422805064) (lf 1368229) (lf 1368229)) (node (lf 119310502125705) (lf 1130534357481406472) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 9002749780780306956310) (lf 1941613) (lf 1941613)) (lf 3195253))) (node (node (node (lf 2617319431) (lf 1008913530458210348) (lf 2617319431) (lf 2617319431)) (node (lf 16174686383) (lf 8855401012569777553438) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269653364884) (lf 1130504672680280102) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 139104933028069)) (node (node (lf 5435940877) (lf 112163273293900) (lf 5435940877) (lf 5435940877)) (node (lf 106115288719541) (lf 1117024660661076014) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 6124994647185017716744) (lf 1810525) (lf 1810525)) (lf 8389533793)) (node (node (lf 8117414155484147122316) (lf 105564793733166) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 136353803845710) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 6493929531958414721038) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473723)) (node (node (lf 11745468587) (lf 117661971955796) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 1130504670935449612) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823917) (lf 6789194542823244169252) (lf 132507057823917) (lf 132507057823917)) (lf 3506559))) (node (node (node (lf 13356032135) (lf 1008913530592428078) (lf 13356032135) (lf 13356032135)) (node (lf 31339638579221) (lf 8855301941074556616748) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804653068487) (lf 1130533260654116912) (lf 135804653068487) (lf 135804653068487)) (lf 13798732086116386390070)) (node (node (lf 14161207443) (lf 138555109695612) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558540946620442) (lf 1116998272918487094) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832803997) (lf 9076590792574226530312) (lf 14832803997) (lf 14832803997)) (lf 3162383)) (node (node (lf 15033680028) (lf 117659824472116) (lf 15033680028) (lf 15033680028)) (node (lf 1663171) (lf 1080981566769725526) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 7674638246268285353998) (lf 7986798631) (lf 7986798631)) (lf 3293511)) (node (node (lf 90673421184014633310388236) (lf 138554572243056) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100949364644900102929465414) (lf 792718756098211854) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856700463) (lf 7305703377987562766374) (lf 62129856700463) (lf 62129856700463)) (lf 14362632278)))) (node (node (node (node (lf 1335431) (lf 918841536836894748) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122169870) (lf 7896125283639350624284) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901350691461298487368) (lf 1130537656821645332) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16175194349) (lf 7969930297422576746566) (lf 16175194349) (lf 16175194349))) (node (node (lf 42334217805837) (lf 900827140743299136) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002839869819446395028) (lf 8264952088618760306734) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043093) (lf 1130534361642156102) (lf 136903762043093) (lf 136903762043093)) (lf 16712130745)) (node (node (lf 10256777044239291965446) (lf 94568603549726) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362575901) (lf 7896161332227578953792) (lf 4362575901) (lf 4362575901)) (node (lf 6510321745) (lf 6789068428839538032652) (lf 6510321745) (lf 6510321745)) (lf 3490079)) (node (node (lf 10846928735012479320070) (lf 123158187999296) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436416071) (lf 792708309462679560) (lf 5436416071) (lf 5436416071)) (node (lf 2040049) (lf 7305703368091958116372) (lf 2040049) (lf 2040049)) (lf 3318163))) (node (node (node (lf 172037) (lf 89620801896478) (lf 172037) (lf 172037)) (node (lf 62125695688749) (lf 783713205037154334) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 1130500274499485732) (lf 1744981) (lf 1744981)) (lf 16577880243)) (node (node (lf 43433863667727) (lf 136352865214536) (lf 43433863667727) (lf 43433863667727)) (node (lf 7010591510958326464662) (lf 1117004869451481134) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 7305541231908302716936) (lf 1810643) (lf 1810643)) (lf 1139548161054703804)) (node (node (lf 1269907) (lf 109962706092076) (lf 1269907) (lf 1269907)) (node (lf 16980091037) (lf 1135043458961997896) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 9002803818478277361676) (lf 1990885) (lf 1990885)) (lf 3522861)) (node (node (lf 1368201) (lf 123158993305676) (lf 1368201) (lf 1368201)) (node (lf 14564270217) (lf 698136016963354636) (lf 14564270217) (lf 14564270217)) (node (lf 62129722466349) (lf 7674593214670058078230) (lf 62129722466349) (lf 62129722466349)) (lf 3277175))) (node (node (node (lf 2617434119) (lf 136352529481772) (lf 2617434119) (lf 2617434119)) (node (lf 132504104607917) (lf 1008893186406088734) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106488855) (lf 1130517866820010022) (lf 48934106488855) (lf 48934106488855)) (lf 136905641074869)) (node (node (lf 3288440841) (lf 1080987066810892384) (lf 3288440841) (lf 3288440841)) (node (lf 16711622839) (lf 8855301945472603127860) (lf 16711622839) (lf 16711622839)) (node (lf 6510321693) (lf 7305649318299359805448) (lf 6510321693) (lf 6510321693)) (lf 3162371)) (node (node (lf 10551960982613777399830) (lf 116559910174766) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 1135039055815114830) (lf 12819292319) (lf 12819292319)) (node (lf 958565) (lf 6125057700878335901710) (lf 958565) (lf 958565)) (lf 3408193)) (node (node (lf 15772016811) (lf 138552693194836) (lf 15772016811) (lf 15772016811)) (node (lf 121510062301325) (lf 1130517865075179532) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127590605) (lf 8707655926492527198244) (lf 139104127590605) (lf 139104127590605)) (lf 11678277678))) (node (node (node (lf 13490004103) (lf 1135002774548742190) (lf 13490004103) (lf 13490004103)) (node (lf 64325255864357) (lf 1117004869317263404) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191327264458147414166) (lf 1130538758212337712) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905775538391)) (node (node (lf 10182981046450943836164) (lf 138551552360572) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548443) (lf 8265060179407863906358) (lf 1548443) (lf 1548443)) (node (lf 9298167940976408625308) (lf 7969885227341442498568) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3490065)) (node (node (lf 303139) (lf 138550545711156) (lf 303139) (lf 303139)) (node (lf 1459212463857270788) (lf 1080987064327864416) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1892551) (lf 7674674275065304383502) (lf 1892551) (lf 1892551)) (lf 3457357)) (node (node (lf 130304007577765) (lf 16912466044) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929432590) (lf 936833944174329870) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192058031) (lf 7969885243834116915238) (lf 132507192058031) (lf 132507192058031)) (lf 16107724912)))) (node (node (node (node (lf 1597579) (lf 136350381867036) (lf 1597579) (lf 1597579)) (node (lf 131403384971407) (lf 8265096193911231774748) (lf 131403384971407) (lf 131403384971407)) (node (lf 132506252353737) (lf 792718756635082774) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194289) (lf 9076734941847163109446) (lf 16175194289) (lf 16175194289))) (node (node (lf 112711552835717) (lf 1008911880586788928) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772796967) (lf 8264961095818015064110) (lf 31339772796967) (lf 31339772796967)) (node (lf 136904298930377) (lf 1071971070926241872) (lf 136904298930377) (lf 136904298930377)) (lf 16711884985)) (node (node (lf 118209782210711) (lf 109961766567966) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 1117010368217661504) (lf 4094009373) (lf 4094009373)) (node (lf 15101321425) (lf 8707529812508821061644) (lf 15101321425) (lf 15101321425)) (lf 3260709)) (node (node (lf 12282355879) (lf 12885934144) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453641) (lf 891797947497889800) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 7674737328758622568468) (lf 1925227) (lf 1925227)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 810742501865848876) (lf 11074084997) (lf 11074084997)) (node (lf 4362477613) (lf 1117004868377739294) (lf 4362477613) (lf 4362477613)) (node (lf 7852433429) (lf 1062939682415673380) (lf 7852433429) (lf 7852433429)) (lf 68727329169461)) (node (node (lf 783713206178758790) (lf 1008918477656555596) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651826838) (lf 1135002771931119662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 6789041405042750504968) (lf 1827019) (lf 1827019)) (lf 8523800687)) (node (node (lf 10478164980977407000588) (lf 117659287601196) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592287) (lf 8265096220299510841420) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 7674737324360576057356) (lf 1990887) (lf 1990887)) (lf 3522863)) (node (node (lf 1351817) (lf 13691240524) (lf 1351817) (lf 1351817)) (node (lf 15772262603) (lf 698140415009931276) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091627) (lf 7969786155846221561878) (lf 139104396091627) (lf 139104396091627)) (lf 3187075))) (node (node (node (lf 10134560903) (lf 107213927465004) (lf 10134560903) (lf 10134560903)) (node (lf 3691421747) (lf 7822203208151649861676) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 1130538757541249062) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9298276040563618513108)) (node (node (lf 1225023080049508360) (lf 123156242088032) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 16711688377) (lf 8265060178308352278580) (lf 16711688377) (lf 16711688377)) (node (lf 6241755165) (lf 7674593206973476683784) (lf 6241755165) (lf 6241755165)) (lf 3449251)) (node (node (lf 14966579351) (lf 16644423726) (lf 14966579351) (lf 14966579351)) (node (lf 11806208975238779568176) (lf 1117015867118059604) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 2007269) (lf 7674584203072756809742) (lf 2007269) (lf 2007269)) (lf 3178821)) (node (node (lf 59926672416811) (lf 16644751446) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062963875027697804) (lf 1071941932861472780) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9298240007368016167084) (lf 7674674287159932289060) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 13087801408))) (node (node (node (lf 5033287691) (lf 819754099167117364) (lf 5033287691) (lf 5033287691)) (node (lf 93089501971846011145191444) (lf 963864886713696300) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798001593970114710) (lf 1062950677531951160) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905775308983)) (node (node (lf 117110136348821) (lf 98966515908636) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564827) (lf 963870384271835190) (lf 1564827) (lf 1564827)) (node (lf 8523620447) (lf 7969930263337716285448) (lf 8523620447) (lf 8523620447)) (lf 3162391)) (node (node (lf 1400995) (lf 12214452278) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 1135043461646352496) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 8781623034677966864398) (lf 16040911015) (lf 16040911015)) (lf 3457359)) (node (node (lf 8707655931444491223180) (lf 7895981168451274506268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465229) (lf 1071941932995690510) (lf 5436465229) (lf 5436465229)) (node (lf 131957436268718) (lf 7305739412282139934768) (lf 131957436268718) (lf 131957436268718)) (lf 16913031292))))) (node (node (node (node (node (lf 1106053) (lf 878296495806578716) (lf 1106053) (lf 1106053)) (node (lf 26941189316623) (lf 1116988375568859164) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448841) (lf 1130494775867523092) (lf 5436448841) (lf 5436448841)) (node (lf 62129856946225) (lf 9076689893756261417008) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13624270987) (lf 878307492667850806) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740181) (lf 1117024660526858284) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691792317210438565960) (lf 1130538758749208632) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 9150697582724241866934)) (node (node (lf 7822230220957683957892) (lf 10469621788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1400987) (lf 1135043457754038326) (lf 1400987) (lf 1400987)) (node (lf 8523604047) (lf 6051171644292049518604) (lf 8523604047) (lf 8523604047)) (lf 3473693)) (node (node (lf 12148121765) (lf 138550679928886) (lf 12148121765) (lf 12148121765)) (node (lf 12027736550504854511622) (lf 698140414741495816) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1974503) (lf 6125057704176870785044) (lf 1974503) (lf 1974503)) (lf 3178841))) (node (node (node (lf 872488965) (lf 774708756708950046) (lf 872488965) (lf 872488965)) (node (lf 8781442908838841073806) (lf 136349911859228) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 1130522263792844822) (lf 1728595) (lf 1728595)) (lf 1085498367919390896)) (node (node (lf 918828892453707914) (lf 1135012670153392192) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424633258023) (lf 1116998272381616174) (lf 65424633258023) (lf 65424633258023)) (node (lf 761931) (lf 1071986464089030764) (lf 761931) (lf 761931)) (lf 2056435)) (node (node (lf 963870386419851398) (lf 131951999451166) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953559197) (lf 136352327778368) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 7305649320498383061004) (lf 843877) (lf 843877)) (lf 3260711)) (node (node (lf 8486322024707295297670) (lf 131954818023496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311039013063) (lf 1130522262853320712) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040943819) (lf 6125057705276382412822) (lf 16040943819) (lf 16040943819)) (lf 3285391))) (node (node (node (lf 1105927) (lf 94568939372588) (lf 1105927) (lf 1105927)) (node (lf 106114751783085) (lf 1134993975838097438) (lf 106114751783085) (lf 106114751783085)) (node (lf 990910679573217428) (lf 792724804284579878) (lf 990910679573217428) (lf 990910679573217428)) (lf 139104664576213)) (node (node (lf 783713206178758790) (lf 136353133649996) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 171527639580724) (lf 8855446057362144362542) (lf 171527639580724) (lf 171527639580724)) (node (lf 1728667) (lf 7305577260705321746440) (lf 1728667) (lf 1728667)) (lf 8523751521)) (node (node (lf 12684861589) (lf 11543756844) (lf 12684861589) (lf 12684861589)) (node (lf 4228243487) (lf 8855446073854818779212) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 7674512145478718750734) (lf 1925283) (lf 1925283)) (lf 3211577)) (node (node (lf 828759099600830600) (lf 2031694) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436448781) (lf 792710508485935116) (lf 5436448781) (lf 5436448781)) (node (lf 130307900154029) (lf 7674593222366639472676) (lf 130307900154029) (lf 130307900154029)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 107214061289518) (lf 13355835527) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 9297969755648862617644) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164807) (lf 936845489918836784) (lf 135804116164807) (lf 135804116164807)) (lf 9298276040562678857908)) (node (node (lf 1543675923) (lf 131952335110256) (lf 1543675923) (lf 1543675923)) (node (lf 516147) (lf 8855446060660679245876) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 8707655911099364409352) (lf 15101304989) (lf 15101304989)) (lf 3211529)) (node (node (lf 15101075615) (lf 112162266251316) (lf 15101075615) (lf 15101075615)) (node (lf 12953526449) (lf 8855446079352376918102) (lf 12953526449) (lf 12953526449)) (node (lf 7449927751) (lf 7674593210272011567118) (lf 7449927751) (lf 7449927751)) (lf 3211591)) (node (node (lf 59926672416781) (lf 138553498501216) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523106831) (lf 698140415144149006) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 8781587017975575740452) (lf 1957999) (lf 1957999)) (lf 1335374)))) (node (node (node (node (lf 1597573) (lf 878307490923020316) (lf 1597573) (lf 1597573)) (node (lf 61026049777679) (lf 8265042150715703230492) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223433) (lf 936833944576983060) (lf 6510223433) (lf 6510223433)) (node (lf 7584194609) (lf 7674737348549831868472) (lf 7584194609) (lf 7584194609))) (node (node (lf 3020136461) (lf 136352529563702) (lf 3020136461) (lf 3020136461)) (node (lf 6936804533563976614036) (lf 136350985601068) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1549291054346960968) (lf 1130522267014070342) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 136905775554777)) (node (node (lf 47832447049751) (lf 16644276252) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 8855337980866691924032) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 6051198665889813790732) (lf 15101321375) (lf 15101321375)) (lf 3408159)) (node (node (lf 125906229502117) (lf 12885540928) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 1130494775062216712) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974501) (lf 7674593213570546450452) (lf 1974501) (lf 1974501)) (lf 3359067))) (node (node (node (lf 2483134469) (lf 1080971123556745246) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 8855220868584682405918) (lf 1450033) (lf 1450033)) (node (lf 16309215443) (lf 747687708499165220) (lf 16309215443) (lf 16309215443)) (lf 16443662547)) (node (node (lf 3154370575) (lf 109964249645128) (lf 3154370575) (lf 3154370575)) (node (lf 105015777091751) (lf 900815591442022446) (lf 105015777091751) (lf 105015777091751)) (node (lf 680011) (lf 5239505895649074839560) (lf 680011) (lf 680011)) (lf 114852565098911132447113276)) (node (node (lf 221203) (lf 95669054717996) (lf 221203) (lf 221203)) (node (lf 16980091061) (lf 8855392028460266979400) (lf 16980091061) (lf 16980091061)) (node (lf 13060808272824844976162) (lf 6789194529629104635916) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3391789)) (node (node (lf 11879637129) (lf 13690847308) (lf 11879637129) (lf 11879637129)) (node (lf 13490512009) (lf 1098963530357309448) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478797) (lf 9076536757075279380502) (lf 68726792478797) (lf 68726792478797)) (lf 3277173))) (node (node (node (lf 4764803079) (lf 1080958479508570156) (lf 4764803079) (lf 4764803079)) (node (lf 132504104607919) (lf 963857190132301854) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098999269854716052) (lf 891803996086911014) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 139104933028053)) (node (node (lf 3288457225) (lf 131954482479182) (lf 3288457225) (lf 3288457225)) (node (lf 136901614297269) (lf 1135043457217167406) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510321749) (lf 6493929528659879837704) (lf 6510321749) (lf 6510321749)) (lf 8389533761)) (node (node (lf 1302559) (lf 109962840309806) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 117656200593486) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 6789077437138304417806) (lf 1876069) (lf 1876069)) (lf 3506491)) (node (node (lf 11611234443) (lf 123159530176596) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323595) (lf 891797947766325260) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091597) (lf 7305703376888051138596) (lf 139104396091597) (lf 139104396091597)) (lf 10940022812))) (node (node (node (lf 1122313) (lf 1080959579020197934) (lf 1122313) (lf 1122313)) (node (lf 29140480991253) (lf 1116998272247398444) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976533143) (lf 1071953478740197424) (lf 122609976533143) (lf 122609976533143)) (lf 13798732086116386258998)) (node (node (lf 7748434236364146507923) (lf 16644333694) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564861) (lf 7896107283534492270646) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 7305739390291907379208) (lf 16980353229) (lf 16980353229)) (lf 3375377)) (node (node (lf 123158188507292) (lf 123157382692916) (lf 123158188507292) (lf 123158188507292)) (node (lf 1728707) (lf 1135043459901522006) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 8781442890692871716878) (lf 6912794663) (lf 6912794663)) (lf 3342663)) (node (node (lf 90673421238059478307651596) (lf 16107159664) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100948774286038799349235726) (lf 828747553117241358) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 61030076637231) (lf 7674638259462424887334) (lf 61030076637231) (lf 61030076637231)) (lf 15033720928)))) (node (node (node (node (lf 1597575) (lf 1008895937198424092) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122137102) (lf 8265060165114212745244) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123709085556937) (lf 1130538756333289492) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107217) (lf 8707800060372300988486) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 112710479093899) (lf 918839888039215168) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857884217955877012) (lf 1116991675311751214) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930391) (lf 1130538759688732742) (lf 136904298930391) (lf 136904298930391)) (lf 16712114393)) (node (node (lf 100615985488019) (lf 95668115193886) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 1117009268706017344) (lf 4094074925) (lf 4094074925)) (node (lf 6510288977) (lf 7305577262904345001996) (lf 6510288977) (lf 6510288977)) (lf 3178789)) (node (node (lf 10847144907794593103878) (lf 131954281152576) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973286983) (lf 1130500272620437512) (lf 5973286983) (lf 5973286983)) (node (lf 1974473) (lf 7674638249566820237332) (lf 1974473) (lf 1974473)) (lf 3375457))) (node (node (node (lf 303109) (lf 107212987940894) (lf 303109) (lf 303109)) (node (lf 4362477615) (lf 1116991674238009374) (lf 4362477615) (lf 4362477615)) (node (lf 5973385299) (lf 828752501791981604) (lf 5973385299) (lf 5973385299)) (lf 16309182643)) (node (node (lf 81605370723245044522893318) (lf 1135017070347386952) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 9076653869361651925158) (lf 1008901980485697582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 7674476113383164837896) (lf 1810635) (lf 1810635)) (lf 1139548161054572732)) (node (node (lf 1269899) (lf 112161729380396) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 136352864649288) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 9076590794773249785868) (lf 1876163) (lf 1876163)) (lf 3359023)) (node (node (lf 1450149) (lf 131955086458956) (lf 1450149) (lf 1450149)) (node (lf 972891882211819656) (lf 698139315498287116) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 59930162339885) (lf 6789194535126662774806) (lf 59930162339885) (lf 59930162339885)) (lf 3309943))) (node (node (node (lf 4764917767) (lf 1135001675037114412) (lf 4764917767) (lf 4764917767)) (node (lf 16174817457) (lf 1135043456143425566) (lf 16174817457) (lf 16174817457)) (node (lf 65426915254295) (lf 1130522264866586662) (lf 65426915254295) (lf 65426915254295)) (lf 139104664461525)) (node (node (lf 5435924489) (lf 1080987068958376032) (lf 5435924489) (lf 5435924489)) (node (lf 12953526453) (lf 9298023803242437673012) (lf 12953526453) (lf 12953526453)) (node (lf 6241820749) (lf 7674584199774221926408) (lf 6241820749) (lf 6241820749)) (lf 3195139)) (node (node (lf 10551960982613777399822) (lf 117659421818926) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819226783) (lf 131949851967566) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 6493992582353198022670) (lf 7852564517) (lf 7852564517)) (lf 3473729)) (node (node (lf 8633859947400709554314) (lf 14228111444) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323533) (lf 972862741059141644) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 8781442902787499622436) (lf 139104127590573) (lf 139104127590573)) (lf 12080930868))) (node (node (node (lf 109960357789828) (lf 1135014320159031342) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325255864341) (lf 1117009267363840044) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 1130512370469748792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905775538359)) (node (node (lf 10182981059645083369476) (lf 86871887822876) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056381) (lf 963870381587415094) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 8707754990291166740488) (lf 1826911) (lf 1826911)) (lf 3522833)) (node (node (lf 319523) (lf 12080627764) (lf 319523) (lf 319523)) (node (lf 1459221259950292996) (lf 1135043460572610656) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1892519) (lf 8781478919489890746382) (lf 1892519) (lf 1892519)) (lf 3490125)) (node (node (lf 130303739076749) (lf 7895918118056491204636) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1130517865209397262) (lf 1712209) (lf 1712209)) (node (lf 131957436268774) (lf 8781541983078813581350) (lf 131957436268774) (lf 131957436268774)) (lf 2031779)))) (node (node (node (node (lf 1335443) (lf 1134996726765027356) (lf 1335443) (lf 1335443)) (node (lf 105015105872015) (lf 1117015863359963164) (lf 105015105872015) (lf 105015105872015)) (node (lf 123159329734856) (lf 828747553654112278) (lf 123159329734856) (lf 123159329734856)) (node (lf 16175177937) (lf 8781623070961850581072) (lf 16175177937) (lf 16175177937))) (node (node (lf 112711552966797) (lf 1080969474624847936) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772698647) (lf 1116992774823395374) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454570708) (lf 1130534362313244752) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 1121531563521802424)) (node (node (lf 819742003734659206) (lf 112160789856286) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389107757) (lf 963875881829974080) (lf 8389107757) (lf 8389107757)) (node (lf 15101305049) (lf 8781316788803793485836) (lf 15101305049) (lf 15101305049)) (lf 3309861)) (node (node (lf 15503581351) (lf 13422411848) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964745) (lf 1130512367248523272) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449976939) (lf 7969885233938512265236) (lf 7449976939) (lf 7449976939)) (lf 3195235))) (node (node (node (lf 10000375941) (lf 864785697394393132) (lf 10000375941) (lf 10000375941)) (node (lf 7583703085) (lf 963857187447881758) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726248130400632852) (lf 1130533259848810532) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13724936101522781798484)) (node (node (lf 86871016292486) (lf 1008918479804039244) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653868811560468630) (lf 95665967972398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 7305550239107557474312) (lf 2056415) (lf 2056415)) (lf 115457101795695841518534718)) (node (node (lf 10478164998020038606868) (lf 123156845821996) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523358271) (lf 1117009269511323724) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 8707800028486463782924) (lf 1892547) (lf 1892547)) (lf 3244337)) (node (node (lf 12416589961) (lf 14227767374) (lf 12416589961) (lf 12416589961)) (node (lf 13758980235) (lf 738675560435449868) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873101) (lf 9076590800270807924758) (lf 132507057873101) (lf 132507057873101)) (lf 3219847))) (node (node (node (lf 11208302727) (lf 900827139535339566) (lf 11208302727) (lf 11208302727)) (node (lf 12282405043) (lf 8264925065921484406828) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748119) (lf 828759098861748272) (lf 119311441748119) (lf 119311441748119)) (lf 9298276040563618513076)) (node (node (lf 1225023082331226124) (lf 123158389571680) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1116998273120780468) (lf 1135006070466002996) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8389369885) (lf 6789194527430081380360) (lf 8389369885) (lf 8389369885)) (lf 3482023)) (node (node (lf 14966579343) (lf 138550143057966) (lf 14966579343) (lf 14966579343)) (node (lf 12953575609) (lf 1008922873220038740) (lf 12953575609) (lf 12953575609)) (node (lf 1876133) (lf 8781388847497343172622) (lf 1876133) (lf 1876133)) (lf 3195205)) (node (node (lf 24741897609229) (lf 138552827412566) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 1130534357749841932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855504637150434525356) (lf 7674737337554715590692) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 13423108168))) (node (node (node (lf 9597722763) (lf 1008905283517022260) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 8855446056262632734764) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 1130534360702631992) (lf 1777753) (lf 1777753)) (lf 135805995245751)) (node (node (lf 810733704834072708) (lf 100066027552796) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056383) (lf 8855446061760190873654) (lf 2056383) (lf 2056383)) (node (lf 6510338079) (lf 8707800026287440527368) (lf 6510338079) (lf 6510338079)) (lf 3277079)) (node (node (lf 1466531) (lf 117659958689846) (lf 1466531) (lf 1466531)) (node (lf 47834058006599) (lf 138555109130364) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 6051207677487115059220) (lf 16577781959) (lf 16577781959)) (lf 3539279)) (node (node (lf 8707709976289488486540) (lf 9297933718055750565916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465225) (lf 1130534357884059662) (lf 5436465225) (lf 5436465225)) (node (lf 131957436235950) (lf 7674674293757002055728) (lf 131957436235950) (lf 131957436235950)) (lf 1335422))))))
set_option maxRecDepth 524288 in
private def p23577 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ca2774c4bd07b13b9e2a186009dcb08240cb4ee38aaa11ee21c837888f311e425d847a9d1701b47454ee1885611da76fc43b06f13b760a28ea49db700ac0138d2888c30e1408884610ed53b6622a89a29daf15ac22c8384857b01cc3ca86e885770aec17c82bc88c7118c1c74ed58016001c08f4ed3800e0482768c177032e1a466e280728ccf18b4348868687130dac1c4466182ee039c14f819902261c9c230c7a70dfd0a66033838c852b0a641788294822f0d4c08b802303a602e4111412788c20e22091c1270026048a2f2c0eb01fd14d633385350cc117862f285330bc11cc63d587309d9f3b3c4e283fd136d3b3e2068405135d1cd63ad87349d9b1c8c3b2819701661eba765c1cb04293b2603f80a09d8f18b432f4ec586a60ad2761c0eb02413afe2028ebe9d831b1c4964ebf816617b46bd4b39880a104c2068b389d7b024c50b418382ea00bc0f481829d7703ac0824eb981fa0a4a344c62d0cc51a16342853d0d113abe20289c28e871eec3a14ea580fe028a74ec1370262028a6fcc42d0c711eb63df87ac9bef01fc05f4df5854206626f8c2050bf537b600a854c8f5f15bc1c1471d8e3a1e9c3d7457d82f615f42a64dc58bfa1b9222fc0ed08be10ca0dcc1b903f11cfe3d9873e9b771d943de86e488df004c2374c83839a088a60acc8304e630526dac7bd0ec9363625c84c907b535ae0ba81829acb017403b4d518d4e18bc2654c4f8cb61ada055c0eb0201029e053800901551b6620580de8daf04b41a380b502ad195e32b86470a99117622e86dd0e211ae64f189e70d8227a2273c9e313ce1b3c4ca446989de1ae2084c6a50d6e1ae431685610a99040e081800b02110e4600286d90dad0ac62d383c0843301ac1b584710afe0e42000c00100960864027804d1b6603540d88db88433000406a80d7009601347528dbb036236d2038c461071d000606a80d7009a013c024804708d200046bc8e011be6056c10c400188d20354026804f009235ac6f68d65000237dc10d8db0800311a4026804f009235ac6b2815b008e03147578469009a013c6b580011be20ac46fc86bd05aa27ca000c0d5009a013c2348d6b1bda3abc6a88071009a013c0248d6502b6011c05f8e9d008e0064026804f009235940ad812100120b041a98c51189e092c0db817109ce3714291851d1bea132c000846b0856363415b825f02093abe234804d009e01246b58eaf1ac935ae23480d5009e012475c81b11ad53ae60238eb8843308640624eb99b6206743904581864e05b2234c0d501ae013402480470b023a946f78d6708d23ade0ad8c55824211be00c80be88d33154629846908de056c6d88e9d0996092c273c17109ce05aa75ac26506193ab61b583a90aea0e3a73bc25f056d1d1e38c87468b0306c406b804901aa16046b68db1033a160406a80d70092011c75640018ab2000421d827306f239dc1634eb38d9226222c0c581008e0ea474d4eb18856132a757c0470e413ab63908d6c9d53267436389969d4f1efc37d4e7997fe2ff42654d518536012c026804f008e35447538ea9008e39e475647618f2a1d82756c04b009a011c06b8ea31b693aae0ad811f003202f2754cdb302f615dc0d347198f7e1c62245c451091536c60ad80c29aa718b43434d51853636c406b804b009a013c02480471d4e354c7518d509d4f0a6c6d880d7009a012402387211d4e06c46b34ea7808e0a6c3908ea51b620134027804903623592752c0471d470ea4750c5751d353a7e36489469d1f10ec4d04db181aa035c025804d009e011c7478dbb1b720ea46d84e8f81aa035c026804f0092011c3908d6b1ac2160474d83a91ad91c860ad8e8e8db71b6c390408b826e022a6a8cd51043236ca3c5c7a70f153a7604380be95c709dc571438b86d60e2a6a9cd53043236d274dc36b071936c66dc836b1b613a662bd858104493a2e1b58e8a95131b1c3618a889d2f39645f64e9585e608a2749c01902513a0e1a783688e1b3a0c3864e918dbe1c4a747c0bf0032047a746c5a10bed36c66dc8db11d1716041c64e8986460da2743c0eb023d3a1648d816512013a0e3e387969d0327bc36689f49cff059c0b488f69cfb0dac2c083909cf71b344e44e7982f616040d34e778ebe1efc3a34e659cca24b273ac2dd13e51dee3e3877a8f471ecc3d14e7389c60f6a738c4e5065e39be35286b89cdb1efc3af477d8dea1e6236fc6df0ef91e163cc872f8f821cba36ec6dd0f0939ae12583689cd324b4733c99d1ccb058c4894e638ec21e5438f4e6184960c947234e5f891639763af87bf0f11396e3a087bb0e0939660998137017d395e2d085dc9cab07341124e538ae6166a298c5310d05394629e85430bed393e29885330bed39362bc86828f531b7c3d44e4b860208b2724c17d02fe0c32723c1cd03fd391639187bd0eb9390e17982249c831b7c37980de8e071d5437ac7c10e051b8637086f49c7f061c19581f89c7b0db41b784ca9c770f442654e39863e137c7154e378852117271ac1cd06560c3239ec12b09be04fa2ffc7170bfb1ef4391453b8bfa14ec2ff40c38186004406246e38dc61cf239cc7ab0e711cde3e38736889310ac2244e338f8e1c32718c7cd0e2b1e7438a47c58f8e1f12717c32b03f538b637087089c5704ac04781411c53037c713c7030f821bc2712c3bd07b1) (q (ReplayFast.packedGroup 6 0x69e03f804f0a4e00b403986eb1dde1d446e3876f0cde37ac060819d0a4e2df20aec6930d2e37ac6f486bd0c5619b2038c071034e2b6c2b58ddd0d3a1a646f1847b1bd102ae01f8145015605ac0b984e102ba149223dc02d00e61b9c3df875f08f52b6e0268aa38362371a344c1770d1114b635e852c8ad7069c03885990b1206c46e38177009a15ac6ef836b071e17bc01680730dce1ba43df87950ebe1ca40cc856d1bd61a4c3468de308f637a22f7c2a1053e3c446f5456b834e06c46e3804d00e215bc2b58d5d1d9a1ef437285ee8f3f00b4348456b8362371c2b7804d0f3e3b6c2b58deb0d26378c78d8aa28ad701341508ed71e1236ac3958eed0ad52a8e2b7804d00e61bac3a8876f070a11546d88daa8f3f06c46e3856f009a05dc7908205032e1cac3a8876f070a37dc3cf866f1bd51e7e3498de308aa16ee0ad8daa8473033c10fc2391ab9069e6e880d51a52033c6ae80710b3216240d38695036637ac6e3804d1dfa2a8a0d3c0710b1216642ca8dd101aa34a40678d5d00de37740e385bb0f3e01bc0e3817b0b1216642ca86930d1a378c6f4821f034e2c3c33e8ddf0fc20e3a10fcddd00fe374410f822106d2379c0a48323064a182c56d80a104ee3cda587c17b034e19f41598ed91b551e7e6f5879f15473a6c6ef45bb86b62c3c11d860b1df62a8a2cfc59f0b75199e073811280e301c40258049000236ac6ae82391a5101c60388deb1d76371c3338d291db603246ae8f431b561a442b68177032e3cf40cc46679d76371c0388deb005a199c6ae80cf1ba21a44795c56d02ee3cac0cc466780e237ac75d8dc71e8a199a231c57506d6118a7a2c02d1e8715b40bb82a91e831a440cc4ebb805a3aea231c3ab08c53cfe0ad80be9e2b035478a4edd9aba033c78a4ebb80e606c46e88ebb1bbe1b9c78587bf0ebe3b746f14f0f8a7e1504011456b82b615ac0278c549d7700b475d4eef82ee1ba43ca87291ddd3aee0388deb009e3aec6e38ed71b5605dc2b58f0f1a5203246ae815b18aa1db43ca87291e12065c79ec29b040a3aaa62ac38508a2315276bc2a91dae3c2479dceeb0ed93c3e0388deb009e3c3c0394efd82ee15ac77e4f0f8ad61bac37287510f7a1dbc766866f1ab93bf6337876d0f2a1ca4784819705360aa41028eab1b553aee0388deb03621e7e0278dd1019e03546ae8d290cde1d943de86e5005a1d2602780728cdf3b5c333cdab0473056c6fb407180e206c46e381c11bba08e46ef802d0cdd08e603887490362371c02682390bdf00b4026807284731b9c37586e90f7e1d443ca879f0ede1ca42f787ae80e301c46e842198ebe1efc373807280e308e46ef80711bc600b410c4239805a199c78780cf1aba013c039817b009e15cc37587510ede08e40d382211bce159c5bec38508a21a123a4cde516fa371c77e8ddf005a01c46f1804d0cde3aec6ee466f80e2378c02680730dce1ba43df87950ebe1d24337446788ce132a75dcebb00e53ce603781c69e3708147684efd9bca2df46e3804d0cce374477e802d00e53bf63748efd0f2a0a6c78d46679b8e01bc11781c701aa34a40678d5d00fe15bc02681770ae600b479c86671ddf065c10280c08ccf035469487250e561efc3a8875f0ede0ddc1bc83850786114461d86671ddd3ce6026829b0d223c2279bc03f1b15086676e875f0f7e1b9c039804b043236aa76ec02d01aa34a41bb8379078610ec61d8d8a80e30dac2b983ab00e130ee01f80cf1dba35725bec1b11ba2033c06a8d5d1a5206c40bd857316fa189c1108f37034d057e0af80be96fb06c46e881b31bba37942b98c3b1e7218b46f4860f06b61ab45918b7d06521ad279cc6831e6f01fc0ce80c09e4f1a647934f358d2e3c9a799c68d1e4d3cc60278ef49e5f18c41864f2d83823742795c2a103823772794c6151e393c9e2aa8de89e4b15446f24f238f7e1e7c2974f2180fe030223dc02d08f5122e1b5838f0872122a78bcf17040a15d40e08dd104123c746f34df582ee0134344c56d1be919be33782c704d21a2278fc02d06f13c5e30a86211e2e379a78ec5a10bf53c6e3948f089e3318542b885fa8bdf15bc0bb8197040a17ba78ac1b11ba13c4e30a8e8c8c5307642ef45ef8ae63c0c2a186290a5e17bc6f386150bf53aee37387bf0ebe3c54016837906ee3b8c21d8f13086a0f2c6f48d8b1bd634a414682a9007e3aec6d54f178412374278ac04d02ee1b9c37487bf0f2a1d7c39481990ada37ac789c02d06f23b8c21d86891bd20a346c5466f85360a7c3378f1188e236aa787c1b31bb919ce37a870e8cdf15d4343862d1e1d14b6339852d0cdd3c3e6f48f0d805a3b8a344c02d06f23b8c21a8de90aba1a22785c57506d60eac1c64f0982ee15bc0cc42398dd21e543a4829b059206c40ce8dd1135225742cb823913d53c1e0ad8d5c9dfb15cc2b781770dce1bac3748efd0f7e1d443ca861d0f3e1dbc3948de71e06167c314852e9e0b081c0cb4f0382ee15bc0cc8385053611443434f01840a031a77ec56f02ee1b9c37586e90f7e1d443ca879f0ede1ca41c2819708a2081477e86869dff1db477581969dfb150c31485fb0a5e167c6f34efb8442379a77cc35b05913bde0a2803f01553bd62b5845307093b360bb8ecc9de71d943de86e500e53bc673687669ddf37a421e8d8a9ddb1d443b74eeb8f2a) (ReplayFast.packedGroup 6 0x37ac001839300e206d46e3407186b6016415086890e461ef43a282c504ee15aa034cddf00d201c2330cde3073e071466b45ef8f7a1bb2034c1c500d1167e0f385510796167a245c003072e378a038cddf00e211ee07b81c319ad03de0ca8dde80e301c479c8cd71ba2000c1c9847b00e23ce466b80f700060e4c03b80091e7d03de0388dc700b237746d58f3919ae15bc001839301ee37ac22c86610ad511ee6ae80cb043e34a207bc0711e72335c00183930a9e15cc0388dc700b237746d581170e4a1efc37d856f1b16198401a80e708a203dc4708acc81ef36ac0738ddd086a03dc13b866f1bd111863e3874b05d906561cc800280e306d4034c0030732335a001c071000601a40338d5d00c2335c0678f2c80d301b46e3817700c2335c0358dab008e377414f80690f3e0652034c06b00c201b46e38cd71bba011c0338d5d1b5601a40678dd10ad2379c30e82050a7501a614f81770f3e0662001c07100d2071400140ab81ce10ec01a80f6800701c40348ddf19ae02ac6e3856f00061a7434a86991bc637ac6f48f3108a618ac3b687950f6e19c41548dab08c23cb2001c00300e111860318289819e3572001c00300c635740558dc719ae01a4023828885971a4408a42899bbe00b4039856f0dd21e543948f2d022b05dc7824003815636ac6ef8dc70ade335c0348047000e004c08a8de308aa000a0cdc09f0201000e1c287650f7a1b94039800300523b6c2308d8b029e051414480fe822b36ac6ef80ab1b8e335c0348047005a15bc0bb81c11dae01cc6e88deb0dce1bac37485730f7e1d443ca875f0ede1ca41c28f03032e11442a1862d040a08246f48de70aaa17ec1bc8597086a1282055c1b300d3377c034805f1b8e15bc0bb8ddd00ba36ac14f805b1aba011c0558de308aa0e143b6876b0f2a1e9c39486ff033602bc08a40ab80be016c02e83b51b8e37746d5829f1aba25ec0e18dd1040e11ec4a740699bba377c023800719ae01a46f1848b1b8e15bc2e38dab00c635740648ecd1a521ef4372874500e600a46c58145015617941ac82690595171e22a85c68917122c66b40699bba011c01685ef00d2018c6e38d5d15c61a4c6f586910d112b8e016856f1da201cc1028207041e1bac3748dd11bce1d443ca861d0ae21dbc39483850d123c242288deb053617ec2a186868bdf00b46ee80471b5617bc2458dc695b7156c2d086150bbd2b366f48277087a03da551c56707d60e0a470c55d0c5a198c32e868704be1bf6197828e8bdf01cc6e281168b8f15bc29481168917019476e4117853e3c22038c07119ae16ec0388cd7038a377c6ee85ef1b5606d40e18dc71ba205dc02c856f091601dc1da85990b16165c2e38117070a1db43ca87291e12065c14d82071e0e3a1a08bc4511b8e0164075812505363c2439587510ede1ebc39187bd0e8a3b0c6e8815b1aba02cc0658d29028a179413482c50482238447181171599171e6e3856f00b205dc6e885c7070a1db43ca87291e12065c14d8205040e3aac6ae45c79bc637746e3852b1bd611442e3866f8c5a1a02245c56f00b205dc004800b007234a40658d5d02b602f408f8c55040a0a6c245876c8bdf015c0da8dc70ade0a7c76b8f091bd61c9439587bf0ea21d7c37d876f070a114422a8de3076a1a4c2508077086a009401d80391b1634a41ba80e7012203d22e3cde31b1610ec6ee8de9052a112c57145bb86d615d41d7838c889f110c251444b889612d4227456b9b16153e01d80768a5701642b545299e760e12245ceeb033511ee762835305670c04111423985e6088a10fc03900ed03163de86fc80e3087c0628071005a14ac29381b31b8e013403986e90f2a1ca40cb8f171e49087e062802d00e214ac2938ddd043e34a400080c91e2a35746e38ed100e6081437487950e52153c0cc8dab053617bc0ad8e930179087e6ee821f005a01c411c8dc7009a01cc37487950e521a247998dea8473087c06280710a52149c15982391b550ace016857506d6012c03986eb0ea21ee41598deb054619c42288457071e0eac6f142b38dd61d443c685750d261a346f18de90b32122a10fc0c5005a01c410f8d2900023c540398dc70dd21e54394854f0d1236ac1598dea843f11ec6d585bb0092087a2ddc071018a11ec6d582b31bd600b403986e90f2a1ca43448dc7047306c411c8dd0856700b42ba852b0a4e11c42aa8de90c5a1a1c14d82b31b8e01347a0447b80e203147858de3005a14a4293804b00e61b9c37586e90f7e1d443ca875f0df61ee4394854f1b8e06c46e8847b1bd6115c15186708a9f14ac293829f033111ee062802d0aea0dac038854f02f615442aa8de51bd218b42a6847b1b1610ec073837501ea03dc1e1813904d2029c2e2865e88f7033c6ae803f028a30ec2e38ec8818b03140388f271bba16ec6f18ddf009e01c429485270cde37ac77a847b0eda35743ca80cf0e5237447958aa28cdf031479980708b77031479a807085130b5c0b541a7851a110c33140c59bbe03140d3428785120a1c18640c580e214ac29381b10382371c6ee802d018915ae77a8f3b0d11031602780731da21ba437282050f2a1ef43948ecd0332357414f85bb0189069e0388ddf1ba2033c6ae80d5034e34a223dc04f1dea114c3b687650f2a1ef43db86e50ce201cc14d82a3005236ac6c5815b1d0d))) (q (ReplayFast.packedGroup 6 0x36c61e084ca9b5f1dcc1e64dab833a088a668c06b07151b6604980af0466055c36c8ccd8de61c4a02acdab00aa016402b8ccc80ab36ac66d805519a136ae025804d009e36ca6c5c04d073e15bc0398dbb07092b362ac8acc858f30ec13a82c69abb00dc61d8e631dc5356e01f81070262052c2654d598ade05da000c00100e535560338690843300b410c8ee28a5310f4294419988a20a6c0cc4d4b93d627c436089f29a8b118439681ee8dff3bc437f4d29861a18c413347c1938a0fe44f145a98b52075a0a2c03f028a3bdc2f2843504d21f041bc4d2787aa38ea145c28b01fd348e2ac8ede9a0f10a41e687730e9905762b4815c99af00fc0504c3b84ea30ea62ac06b1d41313e2ac8376961f15d45874c3b8aae06123d3c5590f4d16ae1de85aa8e8f097c15c42c78e8e0b1a5bec15b00c637da594c2050f212c3e1d4829895df144c0b94ae3872a1d2a566c02f03c635aa551c03504e606124bdc4b308ed23861958e468f8f00dc2ac8edf04e61f063b186db03091efe0a2816c8f7b0e5c1c247b980b6087a3d7c45507360e122ddc5591ad6398c1bc44b785f607fa1f1c0610b750f761ee84b707c51e862b7805904120f943c846fb806a1bea0cac05703291e6e321854c80a706d402940818b4a02023cac34d06d11b5639886d483ab07542a6467188ae19c2040c08103ad1bee21d83748d0f144c0b640759dea114c03a40eb89ca1aca03ac76b0f161232029c053072601d42cc83b5075e070c2cb858b038a000c07587951aa903ae00180eb1aae000c30889ea81d7034c6e78dd31b9a0f9c29587a10f361ebc6d4829b024a1a1c075862d0df6112c21d89d28e9701443a547af80a237843a58dda8f430f9c3db479d828a040a0d7c4e307b1014e0da87a1035e014c0e18d571aaa352c0e28d59053e0d6c4bd898b069a0da417882b480a71e840d780030386014a294c55506f1014e0e2852907ce1ee4029879581a6370a029c0530f2a1edc6e645298f5e1e720ccc52903311eee6e984571bb51e863dd80030f5e1e823ddc7af0006070c06983951b9d1ee60298da70f2a36a23dbc29f0f351ed613080ee897712ec292466f8ae61a3433747b388aa2ca23d7c0610715022e1df808a8f570a7c1508dae8f4f0f1c1bb41af80ba35941c580390006070c0d787a707ce341c06c8d568f4f356c3cec0d31b9d06be0da8d6500ba002c092829b0f4e0e2c01c80030f3a1e6c0d78d548f3b1e746ad47a780ba0e2c6b2803900061e840e1879e8f430e546ad479f81a6033469241af81a6033469281af1a451e760668d268f371bfc79d872a8f2b15bc10387918f221bfa3c9c5910d261a5c31c854c8df71bec6c48d451b0e1d2e3a5856f040e1e463b7866d02ed03b671e80ec8dd30c747154567807e1ba223dc56708f51e3e1cf8ed88b8f01642e3478180c63aaa390c0630e41167e303859e8d37013408a41a78d36069a3bbc0591dad045e02c81168eb71a9462746af9cfe3a1209fc12b027d0546096815082af04b40ab41978d421aba0c2c175030905060958140828704ac0a1413b825604ea09ec12b02790566096815882ab04b40aa4153825a054a0bbc177032d1afe35186be8e171d6c38546f78eb61bda3bac79d0f351d463ce87768dd71d44375476d8f2a1db23b9c7ab0ee91bce3d586f28e831eec3a047658f821dca37cc7c70df103a63e380e88ebf1e9c3da474f8f661e02002c7bd000914be3d0852e89631e4c258474d8f2212c237cc78f09610bb63a782ec8dab1d3417640e98df203a2002c6d500091d2e2b7805907ce0e0a3a2c05315451cae02c8f088e470e7c798429986d60a62384c6a71bf1060e2a9818288bf0dbc22f46ff80b21eba158c36d056111a635284688daf142436b40ef826a03ba31cc6a70c71075e0be81d687830db41e0414d826205320c8c179032116ae35485aa8d6f1a9435b46b58d4a1ad2359c6a50d650e3e1b5838e84cf05fc133443386de10ca0b0c13302c11aee35286ba871b15fc1c646fb80a601646aa420386020bec15b41fd83fa0bcc10146ed80c23a6a374c14501fe006405046918af63a6a344c70905da1e743a7466d8ea21caa330c03b1ac918fe156830c8c3b016c03b45af80ba3ada2b5c2a308b22bba093c57f024d122e381835c81db354426580ed086506660bb819888f705dc551820f1dfd119e0148072832b11541c2415d82ee3b92034c06d1cf9000e034857506d6000c1c9815d032a335a231c46d08cd0a26035846282bb05740e082891ba10e361b5806b08e20e3a144c06908f6019c14442c98b5e18fa0aec0690aea000c1c9836b02ba0656030838c82bb06546e38ddd00d2000c66b848b08f601ac6d5829f0cc237ac15d856b009a1a2439187bd0e8a0b2439587510f7215b434b815d1bd2379c77c862b1ba219b430e86c9130519862458cd700061a4c2b5c3a51bc5122e0ca8dc71bba335c034847b00d636ac14f848b05762612245c003074a378c034857506d60e4c093447b80d2000c162c3931d410656034857506d6000c1c9806d071903de24289d280d303dc66b81c508f601a46e8407186b205aa034cddd00d203dc66b80471bbe01746d5805f1b8e045c39187bd0e8a0a7c77c40699bbe000c03480710d3a1982038cddf091637740348ddf032a335c03881c31ba101c634b8de90d26) (q (ReplayFast.packedGroup 6 0x156c14b86150b421e8c1d883b51b1a20e602281890bbd0a5e0388bc5052e00f45c9844d104e20a606b8c66904f156c30f83b10b3511366378c0905ea12e418184c70d2e1a4c34e8c71089a31cc62f8293087a1af413b8ae4852f31bc60480710ab60bd425c8303098e30cc02283b5104e1cfc2cd8c71052e1134349843d04f631cc35e8ae4904f01140388bc50c3e202e633830705fa04dc09981b5044a02f40668bec8f470034007855b0606131c30a85a10f26166a038c071178a31ac26484b907960f843d18131011e24123d1c4b909920f840388bc518d60bd418381ff10151c6e3d28ca480e301c45ec80cb1cb22fea34dc7a519351a460648bfa874f0e9c3484243826e04cc2b7869b1e0106ae1ca8b9c80e30bd418381ff035601c438d87a304851e9609881330c1d1e8e25c84c907c2079c405460f8a4605b2121c4c909722e0401e803b07c23c14121860f108e24da307c571176e12e426383b30c363a8c5e7873f17ae111c307839708762cba121cbb7177e0bd425c8303098e2f8414b844d04851cfe2ae86970b351c6e06a8efe8c0f0e94646459f86b629b22a9c137026608840634243887a09ec5324071860e0bf40388e590451060e026815c80e30bd418381ff03561e944138f0503062efc2a98607004a04c40998d6b0e361cfc78d8bb5041601c41214183897213241f082f5060e07fc3d288271e0a20a40c1871b0f46167a414c13702660f2c52d820b017a2fa2413cf0517ba132425c83e110170f2c49b47a5835600f43d28bdd01aa2eaa3d2c4b909920f840d582f5060e07fc021802503163c0c0f38131079615442cf8a5b13f6298c3d282090ec20dec07981ad180906ae17a830703fe132409a82fd097204dc413883902f2060443b802307c20dac41481ab03ce20ec5ee8bcf17860894303820910e206f42cb8b810732217a0d5c4b909920f84183813105fa2f6465381ab044a31641048863012a202a414c2f5060e07fc41c8137026a05e401184b909920f840988849100e3c9c17a830703fe12e42648137026a20e41f08179004621dc0c0882705fa20ec11288289073209c17a830703fe04d417e84b9026e3c247958f05109220e4112817b00463cb47838bdd1cde217442c86bd0d5a2f8c42a868d17c13c1e0988f069e5b3c1409888071e4f02445ec48399e0a04dc09988391052329c10580bd17f520a641c81370266031c09a81371e4a05ec41480229e0b3c9c7828bd89e57132425c83e09e4f078c0f38c3c9e4b3c94105820718b53c9626484c10972131c5f582091cf13c6e09b8133018d3c2617a830703fe132425c8c6b1e122f1278bc0c717d9209e17a830703fe132425c882718d62f1443b8f0987c230cc0f483cb109121de5e28c6b05ea0c1c0ff84c9026a04c425c813702f2008c1f083cb108a023c40a4851873206f45c948279e120bd418381ff10a204d409b882703ca079c5df81790046079c25c84c907c22f0c18382fd1cb2088c5da8877040e16e4431487797860c1c17a82fd0972088c5da82071cde21da413c2f5060e07fc4288f09097213241f08e59104d212609a8137108621140114847878a0f2c5e94827860e04d417e81370266088c41c88290046211c4138f17108520a60998849108a20a478bc0b507962ed278ac5fb1cb2088a784c135026e3c2401182f5060e07fc0bc8c3d17b2078c0988805099212e41f08f118122210a784c2f5060e07fc4288c5917b204dc099836b192200c42b780591e2230f40f185591ad63c2438b4f11837a3c42784c5fd022a3c060bb8f0117f521462648135097204dc0bd802307c221445ec8f09187a06ae0d58f1181aa2ea2784c13103c63c22428c4b909920f8441d84b909920f840f288451e220f144288bd29e2304c40f28f0690a3186c3078850907704c441d81e71e132114783c091100d20ee0d68bbe907304d409b883b1072008a782c1e5177d3c0e01e8b811dff04dc09980cf017e2ed2153c1cb0d4607bc6a2872d0f8a1cdc35f82a704251d6e275832f0eb53bf604a81408b7f16fc2e5854c9df70dbc1b584749df30fe42688095028236cc7754ef7866a13cc7688e6f0c863b92778c6a90b4e132a777c17d02f6088a251c1190236008a23cc47908fa10ac2514eed86da0f62775c4d11bf13b962e485bd0a99196632486590a990b8627c84fd163d07ce26a8ee28137026c0a641ed83e60b840f64edb849a3b6a771c31d011e0502677c395074633ba76ec4ed0c9e3b4276dc19d044d3b5e2d183c09da30cd435b4e2b89e638aa115c31304623b42113c22b05f6089a768c1cb03dd3b362d68e6e9d93173c1ec4ec3833a0aea75dc4e51cdd3ade31e827e9d570ca473741598a160d2c33581588dc7085437183f29c770c743bf863d0e161f0c71d4e3183b609f20acc10f0d7e38c40ac4e93842a3a1e38a873a9d0b1cdc10a4e7d839608d40f74e3b8b72136c0cb4e2b866a39ba6fcc3bb079937ae32886b68347068c7624de98b9a17042a64de5866637921dcc3b90df10f7e25e83de9bcf139435b47438e861c426f2c4e51bb91e0e38587829bc7061c1484de1885611d26efc3bb07e537762e88e6e9ba33a441f9457f8afe0e226e3c2fb03f5371625583cc9b770d3c114427184ba11820f8c27103e11dfe18b84d7012a03cc0a146e38dc61dfa6d9c7730e0d) (ReplayFast.packedGroup 6 0x21264148bd907ee20ec6358849026e04cc0338245017920ee41d882917b20fdc18382f5045e07ec424c4c9026212e41ec80a6907720a45ec804107ee12e426483d91d3920a641480d7175120a6066882917f520e628581569053016c72c47bd844a030a3c7cc67193a0574629460f83720fa41f38c928b8f1cc43ab4297852e171c06480cd1741171e5c080d117a50a5e5c18bb501ae2fd20dcc4c9098212e42638bf51cf20f945f84031826204cc0b5402f826204cc0b64027805e00c401380cb019e2e02013c031005e000400381b917022ed414b806700ca018c5e78bc3177a009c5e587a517ae0e7c2e34027826204cc013828b0c1e2f5a145c4551b15009e09a81310052009c1458bb6837300c40178001008e04c409980d901aa2e845c1806700ca018c5ce8b8d170e15bc0b68523174a11543c7876f0cda06e23c7cb8d0ade1ef20dcc13302ee08140614031805e000402e806100b606e43c787a500622f3c0658bf08f1f1e3c5da80d917e91e3e06580d317a506e65de80cb17cd00c6017800100b606e4098813302d60bf417a845506d2000402e84c1098e018423a803083732f5c0658bf880630bf4000805b060e017c111802f05ea255c11981b9127900be000830709820bf42638133178a00bc5f680c9019a2e4c633805d00be01843d28c1d0446318c634847508aa00c451580b3147d00c60578956805f016c03380631726035c6338c1d18c604c426084c7026605b40178c6908ea11543c78909082e00c2000c2f5000204c417e813302d607141b4481186b622523a4c09101622ed22cfc5a11e31010e18382fd0b3d000600080430e920a5c5d047498e922e0406c80008b3b0bd425c859b0b3a071a405c3a5074632623d3c2f505fa0da425c84c10a4a1e8e098813302dd1d260008043052d154e1d18c52832b0e8c64e40718c861ada021c553000201c418382f505fa187c02181f9032a2eac0d68b8d044a08240dd860a8b3f089478d4043800204dc09980430b3d1bee17a82fd06d1167e000855300e22e045d5830705fa167c0d682250376187c0d68b8d0412182e5cc82f505fa0da4305835b154918a616782928b3f2eac30f86290c3e2e2c0f181b317320bd417e83690c16167a314cb8b03c62eac18382fd171a0894104860b14c1167634c86b68aa7000403885a10c2e16740ca8b810196154c5c146078732181a022c2f509720112013c02b004e2efa021c0bf008516762b8830705fa3c522b2c35b114914be150835b110d0f1e1e18628852f036c06a8bd2832b39640008043819e03545da403b8b4215f2018c091136500be098813301ae183c6334001978a132409a84b9026e0004017802306d6318c0188c6707b60f1c1ca88ad007631a41da80d7172500ee23f8c67098212e42928517117d00c65e28137026a0004017802300620dac6318545007a01c42ad830705ea187c0218c69072e00ec0fc8c330bbe15641e183770ec61bac0ca87491725065609883b31022023c420403b86d6318c634803100760ecc5c981370266032405f8bec80770e5c2cd81ad037a311c5c98059007601ca021c61f06d6318c2a2855b060e0bd417e84b906060ec4413873f0d261a7435b8c7318be17740fc81ad10a2311c15b82a1111100be000803d00e2156c18382f5097205e42a381f9005e31a4021861f07621774022c73f0d6d010e17a830702f207e42a3817b00e2156c5e284c905fa12e463383db078e177c30a8c6f044a218446585f1117500be5e28179186600bc17a830703f2151c000803d00e2156c02285970bbe0f0c6c6839302f230cc1d48c630ab2010c3ae8376808b05ec623817918660bd418381f90a8e156c09a813105fa12e418180450c3e17742cd86b70d321a34327865118be0adc639810705423024139887c808b05e417a830703f2151c2ad80451b1a177a094c64f0d6d0116633847f098212e42ca85250a2e2362021c17b188e01642b78135026617f46da8195070a3074228812905361caa01ec135026e3c3a01dc3a50dce1b947368db51e1a1c8c638868d18e5000601280710ab60c1c17a829718d2011430a85a100022e4c01e803b03f230cc60485df0ab210ec1e1837b0ec61b6c0e28aa318bd0006022857100e2156c006800f0b42153430a829718d200945e283a500863a8c6318001009e0e9437386e51cda36d47868ef518e218b4639404380de31a45e28c671b1a010c41c4045852e31a40128bc50aca2e4c1d2804518ce0f1c0218c090a5e1bea021c3a5004a010c61987a70a5f1d8c3758000808b0a5c634856517260e94637802500e2156c5e2830705ea04c430f8045008607e4619855900021b9c73687191e1a0ddc1bc8d6b030a31c41e18095086a09a42ef85430cc61a3463986bd0b322842022c56517262f1418382fd008a06b4112852e8acb0a5c6348bc5060e0bd425c84c7007a00ec0fc8c09088e10ec0da8c6f060e04c417e8c47044a3c6c5f6820f14ba023c5014297978a0c1c17e82970ae215dc112852f17261e94405452f826e04cc0648f16852f0094006800f00e22f1418382f50606131c14b803b00862e4c0fc8c3302ea15643d18c6f1052035c633861f104e1cfc349869d0f2631c46398c5f0b3a18ac2b28c3b0db614ba414c3b110511e8e2ad84c9097218542d087a30bbe0ec41ed429780e2)))) (q (q (ReplayFast.packedGroup 6 0xaa435e8aa08db7017c15e82c684430af4110887d004d0886110804d0db6036c64446db804e1b6c43086e500991b6e02680670dc917ee2ba8f28844300b411043a7826204dc4284221857a017c01382c70442009c02683a70dca04cc226c0651bed0e9e18382fd0266089406186e48443009c026805f0ab6168430a83a70bb617741eb81f7089a017c1eb85710c2a16842fd82050db60884372c0db10ed1b6e02f83d70786013c06d8c531ab23914627444d81b6000a1d3c05f004e0af409881370146176405042c5802e37b2026c2c518ce0af40268c63073211342b983a700791136013802d009a318c1cc830705fa04cc22686e50e362fb403287bd002a005c02f855b05ea12e42d086150a9a042431685db0bba31c41e181d903ee155436d8c328e370b140688c668dcb009c1628862889b0b14633804d18c60e6442e83a798e603445f6806500c6311c3bb8c1c858b017c16283d7004d0b1615e8858809b013416283a518d10b1602682bd00be009c1b588290aea01bc09881370746319c1eb882701521a740fb81c6809b0b1417e836b057a20a418380670446311c026857500be00b403986e50bfa1c6c7948c6e858b0dac15e8829188e01342ba805f026a04c409b80010046086c01681791866156416280730dce39b438c8c4f1ad60f0c42442c58ab60e4c1d183a518ce31a430f83d7008a176a15ec05f000e000401f82c5057a0e641d183a518c6319c1d38c690aea113441342bd800e000401f82c51812010461980250e46318c50181b318be1f1c15e8c6900960a2460e4a03858a1c8c6318007000201bc02f89fb10c7319c068886117d91c8e0038001007e0b1460480411866009402f804f057a317c0d98a63188e31bc021847b17d90b1600380010082009402f82c5140629845158a6d03662a8c0278a5b10c601cc15e86e51b6a1c8a431c007000200fc4314a5b819e2fba15eca5b057a1c7a551c0cf17e129b60038a6590c20002530ca030aee2976789805e9407280c02f8a63000e010c0678bea94070b14003805f032601345328607140629740218f2514c21b942fe815d02ee15bc6494a61804a01ca52ec61f14c1280e0038001058a299430381930082017c2ad806f14ba0edc2d086150ae216745014a65858a017c515846714ba298e30a8a618ae23a323c8c56f0f2129760c980070086033c5f88bf50f422ff2233c00700020ec42334a2b800e00041c9846714230e641d18c8888cf187c1eb8420858b001c000806f00be0b140c989fb1e1600fc23380db181d119e405804d0082009423386e71cda036c0018d231931280e2ed809d0bb90b160038ea314060b140038001008200fc50880db036628aa52dc559154528fe0038ea09457303c0018c790f8e3262508c0071e15280e037805f13f6036c62949fb8aea001c00080410ab604d426084c70266187c1d48ead0b36071c34a82d50d3a047c23b48bf8d3a071a162c007058922ee0fb8041014121f6163805e90ef033c5fa48639812033c5f243a798ce0e9c6344861826637da42ec0d11d2d216674e802690a307dc050484983b202a23a2c0071cb11c8e5f4874518811c6e2b4815d02ee083c5f6469b8b4215ec30b85fa8d232bf42f48af6859702c40dc42c787ae3a72121c6210ab6177a10dc135026e15142a3802280bf017c10d8c9b04860ecc5d44243826204cc1218ca502da086c2918c9a84870b2c648804f048630f401b805f072601cc02f82cb1922090c61e8559006e0e4c17a84b90dce1b947368db51e1a0de43918ca9086a32ac2ae862d0d1a0b1a312c0631cb10b2e10d8c9b0752017a121c05f0726086c64d83b307620ea45d48ca5192200b402781b7035a01cc6358c590dca0b2c2fe8242858f39bc32e405f8d220b1c02f8ba90c4a31ac0328848858f189416386910d362ea401688510436326c6358c5917523244165871a90a31894635869b17521a4403388488597011c2b7828b1852018c1658bfa8d3731643128c6b058e1a4410d8c9b060e130417e84c700b6018402e87a517f6088c6488c29194a11d410384551555189616386910436326c26084c70c4a2ea4030805d0f4a32446148ca508ea3b62312c1b7058e1a4461e8559005a011c003813502621a6c65280730dce39b438c83791dbe061421a8c1104d2041a163c691000e005c10d8c9b10a22ea41cc802d074a32446528575105201ac62c8c2910ba30f442c862503821cfc63e8ca9053e0b1a42cc69100ce21645fd485d8d22019c5fd81b710b12146348806119220e5c652869b84361a6a41dc0370db7313c3b186db1ad51bfe18382f5026204dc05180a7008207ea348c21b19361bfc751883b19222ea43488399005a39645fd83eb194e186c21083c310a221660678c6a90a306dc0e08c3d18fa313c73188508d2320ec5d48bd91cb21a4242ac399070521462ac8131026e35ac55181d919ae304237fc21b19363a8c648883b175221440d881b718b230f4015821b1936189421083c307321bfc627485190762ea46358e591093033c5fd483b860e0bd40988137037a070c00081fb00720282414c135026e05ec036802284370fdc25c84c907b2086c5fd882917b23a7401c80d11751086e4248e5900ca316441d8c6b0266214410d80c290a332442b780591cb2016c5d4839d0266329c1f28b290185) (q (ReplayFast.packedGroup 6 0xdf6271841b0a490de6189823d06b90c2e26c8ee280c71374031430385ca153435382631c690b960cf85f51ca90b8e22e815481c3055c66680e0858f08fc3744221849e390c1b4421b890238da0fbc3531b55068e1dd84d70961065632886b48323137c0a0417781be1bbc3788e330eca37140ab41458bb211a2063c51302e1018e0488140809b0ce411881cb06ba0bb414e8210808b0b94171874c804b00942b88a5c804b2eac022802500be00f4310804d028a018c34986950c4a2e645d28b8d173a130417e8303098e2e1c15a8475053e11543488afa80c715cc0128b9d008a2e3402c805f007a18842ad81370266166c1c981c1173205dc5d083e50f221edc1028b8700c6031a0bbc03d00be156c310857303822e640db8b8b0b360e4c01284c10606131c09b8133104e02fc0618ba500c635740d184751aa62eba0a2c04d175601145c68025173a017c01e862109820bf418184c7026e04cc5d88145017e018c5c382bf08fa0aa422c8afb0bd22bf20a2c045004a18945d88b8d173a130417e8303098e2e1c15f847d0552116457b404d975600945ce8045171a15bc02c803d060e0bf45c1822d041e0fac6ac81b703821ca43b68387009a2aec34b868d174a114c5d8404d97322e2c17a8303175e0a4413a8a92808b06c401e4025807a06c402f803d0c420c1c17e8045161e0094026822c804b00f402f8045075207045cc8b8d161e2e0c028869b175615a410781770e4e1d7c012806b071a3ab45d88451054214b2012cb8d008a2c3c5c1805f0d362eac10780510ad205dc3928719007a0ea40e08b990aea06dc5c5855b0c42166c09884c105fa0c0c2638b87056a0a7c5008145000e00947568c3b175e1a5c3468476828b017c1638b81011e119a026c5751d1901162ba805f007a18845d08045032a2e0c1f48e8d175501160ca8ba1171a017c01e8621060e0bf45c18045175608b41078609157101162ba8a5c807b017c18382fd009a00f40228b93174a06445c181f7174205145ce85750742086c5c68223040e0c2c1108aa886170fa47948baa844301340228145173a017c17e8191060e086c1118b9303ee2e842fd8bab0b2e18344e2421b807a01340228ba503ee2e840138145173a0e841b58829035a00fc5c58b850f8e06cc5cc4145808a01340fb8ba103222e0c01e8ba51726009c1f3839b0e962e340d68b8b174a2e841cd837d0982131c2ac8037076e06cc5cc87c7170a05145c384750f6507de02f8191060e0bf410d82290c2e1684777822303ee0134022802707ae00f45d28b930616132409a82f50982131c09b855b035a3a8c56d85db17162e740ec8037072e16ec21a843908762ebc5c281b3007e356c5cc8369004619442b2421b83220134022805f0436187c2bb8f2903662e0c5c98bab0416182a10dc04d008a017c01e8ba503ee06445c18b8d00a2086c5ce861f072e11ec5d585711e39086e01383d707520dac09a81370ab615d430f89fb0436008c2ed81790b3907de013805f000e0b1a0c8c02700be299400382c7009a01145328067173a00f45d28063170e115426084c708ea12e45d0839b0a4a145c598859916d10116022802680c3156441d4045807a017c02282c7038a1e9a01ec1f7007a01841d6819083ef00f41d5805f007a009c1b5855b0aea28fc4148221074e22fc2cd4191843e0002022c00700720002021c0590f2100f601e8597009a00f41da8b9d17260ec41c9805f0ab6010c5c685530b4215c402281bb171600dc0c887170eba119c1e38c4e832315bc02c85fd1be205da022c57100be168402683b507622e840138393026204dc0c888bb00890646013855b038e05e40fb8041032217741bc86588087010c01e437997322e4c17a82fd06d218441ad88a0808b2e645c580370ab20c2c264813505ea130418184c705222ebc61d871f0ec20de429484351ab62e12021c1b3076a01341d88ba10b322e645c982f505fa0da4308835b164500f602682f505fa0c0c36d803d0aee06b4022873f036a06cc1488b93175e2e2c5cc836904ea0d6c56a8ad90d822b5a01ec05f14c6009c01e8007026204dc02181d90141010e02f803d000e01342ad86db0086011c37282c700b61c8c02f8131026e02840fb871a8e47132426084b9098e316c64e8c9315c639e238dc71b08ce1c5c2fe815d0f1e034c5f5471b8006034c5f446e5809a017c0988137004e2eac5c6815d0aa61c941eb8719015207640fb8b8b08cf00dc2ac8d6a807b013402f855b0db6010c000803d0072119c2a9403d80be000436d855b009a086c01e80450bb60f5c38d4043860e0bf41128303098e2e4c6318c6f188e1b94000804300722fb410d803d07d6083c2cd886510ce1e4a372cc6318de016c5f683eb041e254a36dc05f0c2a187c02686db00021c6c11080390dc91c6e021871b18c6319c6378c4717da01641ca847a8e37000410f85528dcb2e4c17a82fd173a2e845d583e5072a06cc5cc836906b62c2a36dc05f000e08840134553973a2e845d58b8d072a1e82110c131026e02842e980a2809b08840268607044201343d28a10857b0fac644404d809a009a0cac0671cb10136026806710c1013602f836b057a20a418382fd044617ec110839318aa0dac15e8829009a3c9417e8307044608841c983030db6154c4058195024e0afc1d18c251942) (ReplayFast.packedGroup 6 0xf362cc807682ef024c0bb437386aa28aa07ec6550f1d01f632a84ed01f90016002807d05db0eb432889e480fb27a403e89e685270d2405985f10a0e0ff41dd86e283db1b14590407d80fa1b144ca4151816e1c9a086c1cb0c0903a605780e881fb03f422440e9943a1c9a05bc71505d901f6002895913f6058c49f823313f624fc4f48925039602bc4e185f10e990016002890a80570da41a8816c800b0014149832f02a21d6c35a86b70b5a13bc391400593f6297c32d8ac7047e023c18e886905260cbc0a882690eb61ad435b8ac10b5a1334277830b15661c04383840d0de61cc43b982c7079a038c0f781ed0c5212bc03e804900560dcc1758181052a0a44078825f153a061438b85ef000a02dc08680e88cb70a4c19781510eb61ad442885ad0cb61c8e3db831d011e08cc0e587230f7b1e440f7465b82a20a4c19786b7099a1ad42d688510eb627ec52f8ab3011e1c8c38387730c522ada24ac193056d0a4e485817312b20c8c095815113f612545418a21063a08cc0e5829304b6196c5028a8303960d0423086a316f5196e18e87010e5a04ec32d81ea85270c741488293030203c4414449592b20c8c0a883210f6e023c11981cb0c161c1c39881eb03020a4412f87bc889312542244829961604ea3dec12b0d420c843db808f0396182c38087070e6207ac0c0829104b61c6c230465b81e220a2152c51102c105460b9890b0f7a05441a8865b064627ec4ac8a65127e0a740e58233139e27a44f1830b069217ac1524a0584be2c0a3dec6b904ae1ef24fcc511023a05823dec16d06a23a223dbc9fb127d1c6e1a08349160918162f6874c842b16b4234415196461ef432d8651064627ec57e815114a6287c05781cb04660c74047871b16ea2d7c26c830b0dd21c0438387370e62085430281ee8e371c9c38786f506162d720a8c85102a20a7612b836882a32bf41198151144627e43db8a170e4e024c38986f301be101c2cb8a0e82a30d340538afd039608cc095831d011e2ca438d87230e021cdc108815114aa28e4351829d08c1054671981510e4e2c12391c31d06161c8a3decb230cb62b04502830b0e0238cc5168acb06961ef2594c3611a5d2c8e3288a8193f62a02585c79103d52a8e3858aa295fb0d1c1a48a5495ef3a1c1084a219506023c5104a3f8e020d24719872693f728fc57b83ad147e2c2c3288afd13f62de2585c5cd147e19445904afd947e12b457b4afb87fa02cc06f4af78b9a05ca171c4290a0a0b8a572c3ad02e51736195825105ae0da40c382d704a20cac17c82fb06a21732571c5d115b7371c1b44ad9851a05320c6c34f048e0da204cc32b031a026256bc53f0a8a17da56ac651075a05b2555c35106d12aa6288811b02c12a96048813c94bb0c84031473d86421cf251fca5d147e0d7c51f8aa506a20bec17c832b030e1732552c361147d296e16b8368947f28fc4ca82d714b52a8e3e18196954333ac3568ce694b728fc4ca8a5b06560da2549ccbb1a12035c6b64a6d997632cc0668ce290c31b944304a658166270a530c5f116a1297651f899494b7094412984e69483017409247bf856e19a435f4217815e1c9c2f582170e25173614787bf1c7d063e2e6818e813302640fc4a3f8e3a279a515c67d023a0ae238ec6c513d11a4627686908c831c743204a1d8bd63a4a501c32f10a128062e8819493f71b245b948bf8cd2179c35f48bb8ca20eb243ec5ad03dd2196202886490ef0ff45a848658d36218e05887b282ef103426b817690c3030c6b445c786f2171c11544ad8ba238aa0a8ce33015e0544256815690bb02c416348598ce6018a42ac40501bd21462e78468909b174c0fd4849862a018a41dc4b509860f82414c18105290f7e25983de904f0be4147480b8d5207441864151825a38cc39b815108c11ef637288388e4f142c39342178e72085a3b6c76d158d1ede4fc80af14091ece72087128f5f1b8439947a784b611823d2c34702ad1d7e09a82611c6903ee05d875e813703ec04d47a1815e0d1c312479384561e4639887068ea31d442a681cb10d91d2e3a5870e8f1f0cb475c465989b616e432c476d815e29420cdc03f0335075618082f3060e07523afc0b900451d7613186388ea3212c426854c8e9b1b5c1a38e92854b3a14380415184220a940a8474b8dea182a0eace4903aa0c32070c33d01620382394c26306191c9e05781568e4728740318b3c8e372b240578a52850b0cac14246e58dca2adc0588a2c8dcb02bc0598a408db7006409246d98bfe0612319c6330a99075e04281d68d3702c42848156850b07ec142830c8d2303f40a64659812618a61fe8df8885b10b422245bb8b7216ea312c50502ad185e198809f03fd183e087860d8a0a05521ecc4c307b1182e26f8ee28bf7073471741a58a9a17cc0d282b68be719dc33d854c8b77024c0f7459d8ea21cca0c7c32b0492063c2b4c1cd03f515962f985f50a99154e1a386d884430d3c110452d874a3a3a294c31d1df10e3632a838c85cb0924172421b89f2086a264c3f70c1d131e0278854825f0fe477541158656378a02bc0570f5d0146028811481d304bc074448b863a0e9a0cac32f03290646190819088f701646ac445d874a3c32093c36b024d0f1e1948eba875b13cc76843a789ba3bf21cdc4dd09163bf21c6c25f01fa18a21c3c19d1d89))) (q (q (ReplayFast.packedGroup 6 0x1cda2f7c25d0c6114f61948128816f27a405b86c913c5133621784ca8637281410f42a78cfe11f205bc0b70b2a279210bc5d30c2d076e2f883f2832f0c6c0cb41778a7a3b9a05bc6b90bde05c44f281db066a02dc128871b0f7e278c4f482a7124a142c4ac823b0bd61c9c10b81770e2a1f3435f82a1130105de16e8860816f02dc4f240e98f5e07ba05bc3350f7e05dc4f480b712b2249451680e8816f00145738aff04ba02da0bbc33502521efc098834d0e6e08bc2668a8511be2dd45658a5516be2bf40578177139e2d22266c335069a04c41d687bf1c5615843a885df0b42133437280c3084621dc6bd40b78d46001453f8ac70eda2b9c528831703962bf438e812d016d1d463528e490c8615842e189cf0a7e20b443688d70ea203a24e7c6a51c92162439945ef8bde076a42cc8590d3501c6199807093870ccc18649b59c4e2bea49fc2d5056d18c618c8631027d1e8633987a09217006c00a80bc8683021c1e040c18032004c0604271868209c23a1c319027e396c3a146378c6e10c413343cd879a071a43ec0190016028a074c23b01d11c8e281872283b7076c0b6414586660512381c703027d076e0ed81728f6f1edc46d473785a60da2094c4eb02510fce1dd83fd07e518c60798a2a8313062404e81fc899b133456385e9156d13362f58a6083b7076c128832506a229941b444a58b9e1aca0edc1db127d0bae00d800d01410a0e277873683b705cc0ed890a84ff18b434142038e5e21f20edc16d14da0ca410180050c6209fc175832913f2076c35189e883b7093c194871b063a023c4288a1f0e0a1d0438387730e0228e416089b5011e0c740958283094a09740ed44a595ea2be426e8628850716b40f286b50c760a0a13fca6d065218c442880a70406001413f82eb8f7e2ba213fc32910a2093c047831d000a287c383827f0e620ba426681ef01e616b425289ce84ff0ca451c82c110a2093c047831d000a1c1c38287730e82283c175827f136b03cc4da89cf1386137427586290b5a3aaa13fc27f1a2618ec08184eb0d6d283e38387310e022f1c18e812b099a2a042304631942e29b41018631014e023c1258a0e943f018c4da46318c62285e11f89e293f327a41a2824b0e362602318c32909de1adc318830b150518c619484ef0d6e11a42ea85c30b5a0d3c3528133011e0c7438386f30e6207bc0e4830d0c6225bc5b9824b069e285c0568eaf01bd25be19487bf869e092c3cdc2dd06d11e4619486b68e6f175432686b28e6713bc23486b70b8617543cd4203840605b238dc34d0dab0b441b440e9868e03a2278c5750a990e9e32786b2853b001c0604203840605ca136c35513f107ae139826d0daa07aa135c31704d5084e73e8791074d080e49f8a6d06520d44101821304ae0da416e8a1e842729b4194820310a2029c109829d12b200144b784f10466072c5e3831d02560b441538981136a097434483a6899b0c7409d8d130e0e040c39884eb1d9a07ba252c4eb1d550a761b3821394da0ca410183510539080e4858a6d04260a9c1018a6506522aaa153c71b153a0d145654203854e0d9c10142a7845e0ca40028ae715d62a5456985eb1526072c047831d025607bc1538733094a38b4771420392b208bc10189e8842729b4194835105a20da410989e906922562109c22f05a2023c18e812b06520d4400284cd15ce2bac54a85eb0d46072c54981ef1a8a1cb4399825b0f8a1cdc71682131dc6064c25287be952716b42da846915b913364f482d112b2080e351808f063a04ac19480050396080c1858ee3099a1adc541c9cf0c9e2792101c3290e021c1c2308731040607bc0f585ad04de11a475580a709d6040c68a4a8184de07aa45fc8bf0449021610e808484fb1c0438284610e8238c20edc27d03b61182135c7010e0e1184398820385d609ac0f541f7833a080c761815b03ed29b64f285950d71299616e89e48c8b0994322870894bf157c0fe474381e63ada09fc31909b203cc09f460f8686183a282c7050e8209f2155c10f0a0a0aac3a181549473093c7414a2d839624fa515ce5b04fd288e26f832115460642510c01b001a028a176c19f0459025e18981ee800b00141768096800b05cc16b8004943b001c0804005800a0d3c04b832f1cd5285e111822915ae15f2507c4231a6221de59c8877168d28160088007014927ee1a78e6a9073007400780a09053142c1a581548e3b0d2c41c44e79daa359204bc8290e3a001412684e68117074c04b808a913b0ce41ae4869814a0532414c00504961c76414808105b61c72414c2d70e3b20a438e84e690531c742ca80808f6f227436288dc8f1f05f40bd8224889b08a422682248e53067c11347238cd61afa38ec0050b8f0c8c74145a986861a6a298c6a70e5113b61978dea83db13a47584085810a16a2040c1ed16ed001638e81710a6213b409889fb065e1a9400285c704be0d54040830c8cb729b454980c901a234c2040c4f3065e38ac1d6808115b1171e391878f0cb61c6c38e853109da13cc1978005058238ac1d685ad051a053404685c716411e3e32d8a808e47001416d8ac88e3b0b5c00244f1811e3af204dc4f1065a026a32dc2db000917be0b1899483db07b45bc453193ce13b429881630e3a2652298c00505ae05c2276c00505ae05ca224c62d0a6219720bbc5b502ed) (ReplayFast.packedGroup 6 0x28c1b583b70ad61394292850f0a8a14dc45b85df066605ac0e181c5037a29b40fc48e9880a238670980e18a1e13dc2f480e0916f15ac27285250a1e22861e3816a8ad7181c45b856b116e238447a859911412386360859911d922de30388b30b32238a45ac0b11af522c630387e091571b1445b48a58a1a11ca447c133111d0386455883704820382450c6c111e1116622c8e0288eb143423a4893869e320a448c1e508cd223e28784ca82bf005c00e815e8c0f181c1c9863e910f200436387f48eef1ddc45086cb11d11dde36988868c0f0e4c44686070eed22362ca87f890e3229436588f08eef1ddc438488b8ffa1b0c40048898ffa1b443ee48878d8e22aa408c4ef0d6d181e2128811072e20443bb836b1562181c5ce851c8c0f20443bb836b1562181c28e481186d62ac4408851d10e121ee46788d30d92226a28ec36d06de1472438c36b10e233d41ca8cfc90e30e8c1b583991c2920461b5860717491e4612b879a8a43138c776451d8a4214742654777874a0dac1d0839719e518fe00b800f00ed184612488e08bff0c8c552455f81621c72278c43d06f5116670684591b790abe157863e860b13943c8428b8cf211ca0dbc3e707ca2ffa0d6c3e917e506661cc83951745010e0d681bb008606f40db81990b12161c2b9858b05161a9459a8b370d822cca145c1790abe12fc18282ff056e0bdc4438ab306d218420ccc1790abe12fc0db819900860a2c0de86a90d4e0bfc35283050a9a204462885ff15621ddc15b8c97054213c23bbc6a70eed17fe3fc85ff18c920461cc86a50ff216542cc88b30ad722dc36088b889e3224444984f1111d0666021828b037a05e40db855f03322e3c5cb830905fe0c142c485730ae20adc5d9822511122eb20ccc4bf173e2e3c35486a70a9a15ac5d9819915621dde34984650d0106662b780590d4e1ddc34081990d051dde5cb85ff85ee0bfc2cc8369102115ae5c782ff060a19a415082b7111e224c352889109e31654360888c897f1aa4353836b09e1010e0de8b9b097e31dc1cc8c4d06120bfc0bc81b70abe31842b585870b1615c41128c7f0412010c55785e9155915ae6308c4d0d520c2435382ff0a9a15ac1128c7f0412010c43d885f0bd2165c438456b95ae14be2cb8595116912fe35486a702f20dac2af84f0851706dc18282ff056a06f418484bf098a05e42af8aab051616242c3858b0ae215d4112847d0a5e321c62e8c75185a32b414f8a9a8a5f0c2417f8225060a0ad42ff888b0a5e1ddc2b58c1a8eef0a843bb8af315e22a7c2f58c2a91170c2417f822518ca314464a888985422a6a2ffc30905fe089418282b518c231346108c7718fe0aa422c85fe8a5f0c1417f82b505ee221c1b4852f0c220e645cd461185421a945768b070d8a2c22297c2f705fe0da418282b5153231da145c179060a0bfc15a81bd0abe2aac35486a705ee12fc262854d06d611f4145859906d222244438ab30c2231dc2978c648c230e645cd8b8905421164445428b85160dac18282ff056a1844444888711622ace5d98399192d22c644782a105523082443cb8f07323142308c36b060a0bfc15a82f707260ec42cb88b106d218446248c1b18ba0d6c15188868c231844150888e8c2331d46168ca3053e184444648b1989a308463b8777190d0a2e1b5830505fe0ad455888890b3222c45cd8c4d184231ec1458c76916312fc262836b08fa22c460d8c5118ae317422982a3111522c61b58ab1116230b4613852b184522c614f888e851700b41454889897e13141b5847d060a0bfc15a8889116222e43358c8718ba0a7c6164ab195622e9c1cc8c8e95630e5c1d28b9e95571aa435384bf0ae61a2c341854d0d263bea54cc30905fe08946328c511846325414f820906b62a6254dc209153d17fe1048a9a8087082402144678ade01442ff8466954b0b6451c4aa38d1a3b1a54ec5d30c4d043605a810c952b0cbc2728dea88db11b42bf47038e060d72549c0f108952a162868de09507138425d8444950326dc4a08095121913a62748444943b004c50e4a7f864a2b6a536c2fb06d129962718ee90a49298619486b4930319444c04a558b9e0e9a528c32910a128b62ba83889457170c2d54605816a18122ebc4dd15490e3619985d6865b0cb41c64a1f860e00f42d682f503fd013639d804c87370c741cd4a17863a0502509c3370619283e67183991c011e9605787a4940b196c06780cb01a632da4fcc0db01b232ba035c06b071d278e00880070141260619786ba8d2305e44c0464b865a1a42131c2630c95273e26a86e8930305f40fd495989a2133c588492589a2133c55848df8b5a00f246bc9910902264a43bc9d50902277a436c4d509a2133c509486182f22182325c64b0e1121860bd81c6908f211c02f40ef82b603ba416c9dd0902274a3d7c237047a24ba36dc0110db50e9e27583a6842702542da821284fb04ac079827d027d14160798505027d0ab618682ad04451b5619386d48edb156c72b42c585a20b5c133429d92160b142a6400980120a723a8c009000e02fa326c019002602f2319ce3d0c66132a162c2c5003a02f22ebc5d70c9a1ad2155c63504cd09ae12e83430555076e28380b303b507ae095826b03d6050a391c3450e451c9e1a487268e6f3a441f946e58a223b8235cc67d024119fe1948617869a)) (q (ReplayFast.packedGroup 6 0x214a2dfc2c30bdd168e1fd8dde8813196c50289f91982035468644018a2610043e089b68803100420489ae807708a401d82228afb08a43c780fa8983130403145658d36100c431454d9482002c6b2454589fe1e9229bc08f0f7a07ca295c4e50c9e008221fc32f0d6d0e3626c80f3087d01c61998071071a39bc2e282cc821315e473785a102111486033838a8107168c04183c0801f003c39940fb801e03ea0eac00f03a90c0e00783028077003c01d44c9801e37a20d2c00f0349128e0078564888b003c2f94443801e128a1edc00f1ded0f160078ee486df003c2df436d801e15f21b5c00f0cad04260078108859b003c2a64023801e008a165c32308850af61678e7682bf057c64341b9808606e461c8c4304ee300a0dccc1504ea09ec60640258086009461a8bc903d231b20afc043188a09cc60b4075809e0e7c03a40c984f62eea012c0430192009461f40c983ca078c5ed402583ce2f02010c42b0922111200ec30105e60a3a00bc00b1da5003e00787f1003a22244388777004205ca007c00f06de009400e851b0a5605aa007c025002e003c0af87f9093a01dc0dc8523019106e600e88b9115622520afc0250a3e148c28d8e3d0266057a010c33510a200820dbc67d0d0103261b580c8803b223400e41ad859a39da0d5c34f048e39520d3c2570e35007600e88870fe10546194879a825b04b4351834b02a106663d3830c80c30c2440d401d804a147c012852300c2059c0128017003a146c05f815f1c7a1fa40cc81b7193e0fac5fb419980c20dac64a81ad1915057e00e8017017e00940af849d11a201841b584c903720af464e415f803a005c05f806106d618fc0af882b059622ba0afc36b142206ac5d040c98332322c1d18b9e80c301843f880c902d21f740af86c51001057e06480610fe200943fe851b0a55032603087f115ae0db4064841b09c614841ed85d31071032656b80c904ae03243f281a700c21fc4012815f0a3e146c71e82ff05ee0da434e88c6834f201c30c80c900c21fc40128ad70a8a14dc007801d0a3e146c05187e10bc6211c71e8091034e0f145ed48078c32032403087f1004a2b5c007801d0fca147c28d80a3100e1f8612a87e0900f20842a285370bc6201c42385b901262f6c71e47e58c362b5a064c00f003a032444c880f0146024403087f111360ff40d347e1802e000471e82f70612010c0fc461980c21fc4012851b0a3e2b5c00b800f003a1a946f28e3d01520bd400086191cdd032603087f1001e007405180c90fc2069c466809110491f8606488cd00c21fc43f080248193032403087f1004a1f943f0c4070fc212743fc40c9803a003c05180610fe21b140d380610fe22b5c06488151192023c6f28844819301843f88ad70122024c06441a7804a148c0128bd317aa147c28d8e3c80c3069c57781a700c2210456b40218042003c00e883690830084007801d111221c441bc33509e622ec2568129020a21a210ec21d050d069e289883702da144c56b81a7111520de44587f9106e0ca41a8879a906f095c56b482f89e6193c082814c8ad70c8c2b5406195ae186c56b80611115209e27d85189037010c0fd4213863a084a3fac7b302ad1c3612388928d030b54761444f8646113a303c765025d15261cc8d788a5f165c03b44f78e1a1462227c2d906d1110e4138368834f0eb471585d1066a13cc340814d02c629440d38a390b2e14ac27b87f10042003c29786070886113c45d81048a5f2104456882b0aa6217a0d3c3ad066a13cc340814d0a6e15240d386070a5d1e562e78e2a8d6b0ccc2e886b48f070ccc6ee406189de018221fc13f0f0610fa3a6c1cb016a1d323bdc4eb0e93174475545698ba215a2340c00f003a294425680a48cdf0cd40a6456b859a1e5229fc4ef09d914ae352813109e638f212fc25f059a14761a682b489830fcc3bd870081c316e429440259162165c01240c990423794403406186da3b22012c0610ad60dbc07083b3004a03221b7c4e50d4a0db41b7888e8193018407084171186233c2b586a5002e003c00e80bf105e02c428e81311d3a2ed4048881a804b15ac03080e1082e13942a2853f0a6e005c1b6836f0d0217dc295866f09820bd472c815f1cde16b42ef80250e9239e40648bdc8e9317a42f58867048e21ea340c06101c2105c2b5852b002e19bc72c81310266234c46688370e922092337c6a50a3914ae352800f1d3a1472070c0610ad6181c29f8537116610842cd8145108208fc45c88af0d92225419487bf10be059c086882a80c315ac272860706d6003c1b6801d00c214841ed85d9011a02840b287f501c20edc45788b9105621041a5823f10c903862b580610a4213941b683db003a003c2ec80a10fea005c0b280bf0a8a14fc2fb8607038606d411380e1115e3afc42f40e18ad613941b6806107b6007400785210bb202840b481b506de1a9409884cb0a1a152429f85990d0207142a285f700de1fd443d860706d61014070852b11c1057e00b800f1d3a0002030c5450a7e15ac2fb84e50c0e1494287815f00c222cc45788b9115a20ac2f483fb116901862b584e50a4a057c28685450a7e17dc29b836b076e01bc45b8169075a38ac33785df0b3207140da81bd03b2014c47188d109ca1494303836b11d201841fd80e10a57386470f8e230a5637ea45bc00f003a) (ReplayFast.packedGroup 6 0x27ec40188090aa713fc2a9463f8632018a28ec17f02f21bf2106c51d041918c647788730e4e20c230cc7f70bb32a5409045c582fa05e419481f900010e3e09986a5071d104e20584131181159e2a280af0f650a3e0bf817906560a3a297c2db0241008627080208a3b023c78844a58f42182a223c4290719077e09587530eaa118437a81df142d0f3647786c511d50ece118835c864f13bc252420b8a1a1244292415f841e082c6f741478002051c3ed414d8d86229a0a3c15f0fee000416d812102e6003400d8147064e0cd4279814d014a214405b83638da61b2c47342eb8da21b2c479414782be1fdc00082db024205cc0a3856705d6005419342eb82be1fdc16d812105d60c9e31f88dd0da223ca175c15f0fee000416d812115c909de047813a83c707141db417b8806209a0afc3cd0fed0566279866e823f09dc3ec4015801a007c417400180020d443e8800102b2005405ec2dd0799005600f8001069a00541a8811f069e006c05e85410a961a0c3ec817b015e057c11987d282bf35846b882a91a9905661a787d4819317c405a8158804b1a243bf4001804a0bac00080c911b1000600082eb0d4a23aa064c6c311dd009619381e300020bac006801b02be05a405080250b5a0d8c4408179103a023c51180c917810d8e35287fa864f214c175c2dd0002079e17b836883c7000417b8a5a8153215c42586cd109d0006006817d002a05fc00d81e30652195c186803d000216b423480a883c71f4c1b183270646078c17581e70b2a18620f3c5390a9605e432f81e70d5a23aa0f3c3b303d2079c6ec43b39a5a079469a436382fa05fc223830c83c700f4724836307661474193832302f214bc06c800303c61f4a297c1c5001a006c05085470a72005400f817900ee03fc1c98597076a17746958d3b1a821f1c68e43b3801a00541d9451d8a3a14bc1b1c36310c114be2a385390bba003400a852e8a3b0c9c006801b014234cc1b183cd0b890ece1d98076888f003400a801b02620284000443382fa05fc192869111be0c3220ec5d906661a421c7c3510652392215ac38f083a23ca0dcc81f10321b044114143914e227c36088a88243050c17e81208287050c3fd412182420b743ed4121824214740afc00d003e05a407f4121879a14740b381690fae050c29c8015003e152c1b28361056a39240dc866508660484223815f0fb114760a1851d0ff5178e05888548a3b0bf43ed44d7829e05aa1e6c17b001a00540bc83cc888f05ec0bf851c8867126c270842b088d107636488e4877309743a1438f8d9e1fca17ec6c50ffd09d6270849b0a49050e0a1849d001a005403b82fd0a82125c1c7849b003e041429187d70fbe0ee407987cf093a13942a08335075a053413a873e87730ee41cc83a31b390ee6663839519910bf60a1849b0fd5050e0a186571dba0cd4272800d003e04140b28169029a09d43ed87d1011a0cdc3f9824110ca1f9a13ac00d0036379442880a482871f5c006801f01fe050c17e87cf0fd60a84079814f0d4a005400d813f0e0238cc05f87e704ea02c419985e31a0909d60be817f01621a6c5f28a128287050c3e7420d900a024c4094143803e003407f87d70542050c32d87d1041a02443f1420d82f21f5c00f800d01fe09d4160820d02561394352854b02fe143c0b382770fd61f6407984d9027e0dcc5dc8d1b0e021ffc21987ed086e132c28183b885cf105c292414385420c64272865b05fa1f443f587e30a1e135c07980910a4a346c0a181670dea10e41b887db0eaa18c43ef82e7083a0d7412087f28cb70a842728541001a00540a287d10a1e149420b80771d360bf42f1817b02f21f7c3f580f31a1e344468d8cb11a2e00dc2418d8a85fb193c22542a1801a006c0508145144109d65db8273177d0836327816f8936112a0afc1010fae0ad410687db02be392435287ff0d8a1fea0afc7ff041a1f6c3e7825d02be09d43ea83570d8a1fec09487eb0c6218ec6f3816e84eb08343ed83390f9e0c640af86c50ff604a43f582370e0508363e7831904ba057c00f801504ea0cdc1a8834f023e1ffc3e8850b0faa05ec485812d0f4a02bc38a8d631a9e1f3410682a90d7d09d615a8e490d4a1fec3ff800d0f9e006c36083690fe6095405087d3011e2f320afc01f001a040407f82b5002a09d408f827706a2392432d869d03720bf4150868d02bd1a76352869d04ed196e3528277003e003407f865b0d3b221444181670d8621fa32dc17b180e0a8460b868d037109de3eb82c30fb509d608082770fae007c00680ff02f605e432d8d811afe0a8413a8d850d1a360a32dc17b02f20a7c1518d871b2609d43468d9085fb05ec0be817f02f20b0c13987db18620d441864277820205ec0bc82fd053e0a8c3eb827704e637243468dca85fb04040bd817905fa369c13987d685fb05e417e827704e636b434687aa85fb04043eb42b5801a007c098810101fe0bf43eb801f002a04cc15a811f02f605e432d8c4b186e307c60582a904f632143468c808cb705ec0bc865b04e6306414f8c2e8cb7301414f8c0085fb1f6415ac2fd026605ec00a801f02fe0ad2080c00d003e05fc0bc8291051e19540804569849215a232bc1310d4a0cd4724463f8d961b1446d42b5856a1ae415b46198fe616cc3fd45f385de0ad22f1c7cf011e1f4a2e2c81d011e))))) (q (q (q (ReplayFast.packedGroup 6 0x171604788648acb171c4c94015921225b44bf80151279152e05885090abe17a439b412f93b21714297812f0a961b2c4f0454b90a20c3c3ca8145141a29ac1708b1309aa023c0a084030dea2c743cc8a550a322c542428593161904be2e2812f02e50bb64da8848825f14bc2798e2b0f0616b44c986cb025e29f411e8b450a96293c5a780930ac904be2978b4514fa2dc4205823d0626024c0a38b4f025e1de437b873515f6037c0f78ac5015a07241ab85f505d9171e36489e08b8b171458c8b670d922daa2e2c5c50da61b2c5b645c596361b1c58f45bb86320502077c40d01dd16ce51f8a5c8b47168c049809113f9168e539808f1429167636680b68a5f14bc4ef457d85ae061c165456987fa02c413045678d4e3ad22a5c33f067a293a297c52f0b2a2772297c52f13c110ce12783250ba606340e681bb03f50b46168871b05e20e1a195c325086501262918048837f0d5c0b0418f8466072c0df409d86ae04cc2e9832b039a09240c786110a62018404e817d0ebe15f22a3ce29032109863d9871c81f308cc00640ef815e037c37786f11c661d946e287a4813309240e6833106ae04cc0c78531013205f4114857d01f21d7c13084c501dd1506046864a8887091c221453984aa113a297c6c113b514763118e2a89e313cc3a440a58b5a0292264c5090bda02d436b8e910b4512fe27e83f987f2128e1dd86d7016a17c46e8444589360df2221c2d90b8d10ce12a8616883b13ac08086b280030e9c00085c90b7a104e33c867501790fbe217875c87b714440a68160879b10c408c80f90f690bae28682ea878b1394292438f90a20b9e19a816a8433138c1734049847e023c26e85b509161ba46a187070de6038c02482191a810dbe1b780b3015e290a1b7cab9016228ba040c08106de1b443658b7e86df020459286c3164d0dae192879086cb170c05e40dd8776055c38986f30dbe03741cc83ee866f25cc16189988613072c119829285fb137437442cd8466072c32c859d037d0a3e17c8e4a84f709ec147429d8c5619c2147c641030900060008308821300040844071800201c2100c001097d06e60008632801f000400740fb800203ea0d2c0010401066e00084c882ff00040d2417d8002128a0bcc001088905360008442828f00041ed412180020f1208ac00106dd0406000836a817b000416640238002008a00fcf2f0d6d006e17886b10c7100362f8874c800300340a385470a7205f400f817f02f21fdc00085d9024214bc08a85951c5e0a3c71f86550336176a000c00100361fdc00680bc81530cbc33140a5812a1e4c245405f8a1a125c1be400d801a0bf4052400d801a017c12787da814b00043fd405f80020294125800d801a094402f80010149017e129800c803705343db400d80020e3c006816904ae02dc05488f30d8e2392006c001071e0d9c1b2833706c2151c2a0800d0036028420981b90bf2017c724810110ae23cc472808f0bd62f7a080c413020202dc054c6cd0839017e00085390a8e104c2ee800d003602842a0854b0266017c14e83cd020202a405b85b3083b1b0c473441384ae0e3a080c38f06ce0d940b3810110a618c43a5881c866f21d443c86c310d60cdc43943cd90ea215c40f8833011e02bc5da438f84b200042ca83cd11450d8e24e837c866f05a4080c10102410bae215849108ed0536175814d1151099633b826505710c26275864f074e17242de86b705e2160c38482cc8607092472342f78aba156c3594219874a0862092c00b000e049215ac0e70546044a156c6cb05431b0c4cd41598806056201ac03509e1043611a810c8417138410542978c2a1db20c6c325031906b61a681ac84fb1574551414385f6050a041c3d30105018617b80608487010c61a420d863a09f20f5c31d03d508060c78302809b1d6402641d586a60ab20d2c353034906fe18f85ba82930d3436a41438612075209ec2330acd047e35289c2814b0ad40a1406f866615a200ac2c30735000630c86a500020ccc00a8e490f460944219401580020ccc30c8179002a0e3c1af836115c6171420e80b70826023403787f30d8e08ec2b3883480df0d3c43c86c710dd005600083330c3205f40bc806f0ba2080471582a08003003400d80150142195c00080a502921864428806f823e02da000c3610001005603780150c3206fc09e80b6837f01bc00a8619023e04f609e885082b308cc05989ce80df18641c785c506c2195c0b640158d4a151c29c8147002a01bc194838f06c2392425c8eab0bbe188c127890b052d04f619a817280df051c2a3806f0c3205ca08fc36311521b1c44f406f848638aa00ac1470c3201bc0df815901e200543f7822f0c321344205820d01c61bc437986f50eae04f408f81730cb6201208fc61909e6195c19b836102e20d5428e87db06f21fdc276811e841b0834049865706c2147641f86cb10b500560a38619117a0054106865706c2147200ac619117a051c037822f0a8e14e432f85df0826038c37886f50cde13cc19a88c50d76260400a465f8c3222f412b851d912e1b2c4654159828e06fc037822f0c3214740ac820d0cbe038c34d88bd0d22104a34dc40b081a2354348c25702e5197e10686190de21bd4337865f10fe20f40f9880c8cdf22f4409884309aa285a32fc6f10dea186431f880502e6205c32dc329071e) (q (ReplayFast.packedGroup 6 0x2e63be81aa8017002c05c895086072584363895a817302e418183f30a7a002c4aa83710b32253a1f9c00b0d610c0e4ae800b801626f400580b90606154c732830302b2272a10bca91042e2a2a181c02f128d07c624580950f79009618f85b90d42122c04a87010e0e288c230873103e1002e363800b136e1654017800b017229d40128a3d02c628640ac8b3a804b08cc012420982561a247714025801a2cea005c3490d8e1a8c05c800b005e168c104835102c61ccc29e8151080208bc4e88941121a072c4e781cf015a16b41368195130600944b84209801600bc36389270aa62502005c00b0606172418180b902c60822181c0b900160c0c194868706a21e42199c93909462452181c6c3005e0c0c4e4815912890c0e50d830913fd082627e86c313920fe42fc400b8016250c103c309138d022619486a50a220d44099842b0eb613ac73786b7099616f41e08087011209b4694415f840e057c6b682091acd0bf64d6848513ad0bee4d6837113ad0b961a489168557272c4b086d71259081e7048dfb040e35ea07bc0f713510a8611e82fc84cf0ccc18142178c061672097c02f025d00d62aa803483fb0b7416b853483bf0c740ef404d862601320d2c24d0349073e18e85368357135428c40b983561b2c05c89608357253405cc0b9039e1b2c36889f50d9624b436586d313de26f44e586d70e1e1c4c37a86f303fa12b40d541fd8d960a84489848b128d073e05c891b131a267425f898e817302e436886cb13ea02e4365896101721b2c4de80b90d962bbc1508e2b0b5a272c4a381ab0126181c37841ab82ee251a0d4c92f091623ea0bbc09304662bea0a6c1ef02731e1428c40b9817204e44c7894d131a053c734802f061224ca05cc901131e253401781591265009618e812b04ba009203ec51d02e501be01e86ff143d018603e816c805f1d34150800b08660a84289874d09e61d6415083250016063416b82470e3607341a78513005e18dc3a682e509e614440b1806f0172056c02085d10b82066c1e086a7061a132c03084f50c9611f4249863280df063438681a900de1d0a030c2d7064a18d4155887d048a06a472681aa80170fcc00585970299002e1f9817700160a84279851302da09440a28325042e0bec37e400b85420c94128871b07e613cc28981330a220d440b183690ace002c0bb85d300c2189c2c7858703761a6c69381fc82ef0fcc0a6c4f3028a1b32005c32502c6159c1a8800b0a2204cc128871b0a7615e40bb85d304ce01840c4880b061a18040e7857b029a11e21f9c2a10a260fcc0b684f30ea61d323acc16d0ea713c43a1474b8be213021f9c74d0b2e0fca37ec74b06d10fce1508513064a0d4437e836907e613cc20f86270ba21d2a3a6c4f30e6919d633a8abb016228c22cfc58f01790fce2b8859f0dfa179c29d860103a20fca142c061064a0a141b443f385420c940fd84f30a2606ec1b4802b06a213c41f945799c9a15e477345dd96b61b0c5ac43f38bba13fc35889b90dee151438986df07e6271a3a5c9f10d8639d23a1c9f30d8627c2366c9f10d9a27aa020c247039a0c9402046ff8b5a1bfa39fc5e912a51cde26884cf167d1cd64f987338d8e27aa384c55b14bd032e6ba80cb1a711bbe0438ed68dab35d46ff80cf19e10106730804103f51a7619282dd04a200aa2f7c98912ee17bc4eb44f38dfa13cc15083250a261b5401540c1815e1bba00cc019015e1a7200cca49016628d2005c019001603041ed470388e611da25ecb550d862d5a239cc5508e512ce25984bd07c11bbe0588abc89e71bbc27980718b1201c237ec25105411bde05780b312411bbe2ca85d88dab0b7415046bb89fe13dc2a246b9930e1b0c4c446b192c21b0c4af456383fe158c0fc4637898a18dc186469d81622afa34dc42f0c6e202c05e469192b6258448b89530a96254233cc6cb13e519d605980af148919c654b8ac301e6281a150c6630ce2031c5778675054204e473346758cc619bc338c4ad15dd16fe4eb85bf122519be36586d113e9198e75486cb0da627ba1ecc4b507b101060208ea48cbf26f44bb863f12250ee616183b88cb708dc120895a8683169c1a046118c22292a19bc3371309195e0c382531c5d192e25a897a848b073412281f88c8310bc316847c8c73262416189768c673a2c6aa8e548c6310bc31c4431803210c46d843038ba20c0a311c4cf0c4509260e6824903f1188e2688b408c33100c2058b3a8c2318f451b45f9925a1b0c49545dd94b21b0c52b45d99d02168e36186c713d9019e0338022825f277429780150a26101c0b68351025d159e12882d700550abe157856702fa0892203c9dd0b2a101a2b2c35f05ae34a2082c013000e0412203c01502d202dc1c7c9db0d8e2782097c25102a100562978565002a0e3c297812f0aca00544ee841b09ca143c29285cf0d2e1aca00ac0150bb205aa00ac52f025e159400a8de5132608f449e4015825e143c2b285d9132614bc6f280a709ca00542928407093a2772203c9b30b46277454a849b1212040c4d184071a3225b407989cc802b14bc6f284e507ee186c2ee85f9002a2d0a2fcc52f065e187c73745dd9bca186c1fb8a951366005649e890905fa02b44f0833f138200541848edb12ad176e05887f48bb3277429785650b93160c0a345c78b8605e22b2c56513b5) (ReplayFast.packedGroup 6 0x47e08f894d125e2584351833f0f5e024c362895f02ee06a447d87070e1604ac26e839b0ee6257454a89490586252c4a983bb0a0e0ff42b4862909620a8448b85ad015a09b41d38015085225520bbc09312c2254c2b4851c823f047c4ce89330612263a08fc177023e1b1416689ca82ef07ac0db81eb039608c40ea823103960cec1038a9502ee1a8c1848907009225a20bbc9cb02ee197a103c20713e507ae0b281eb128e245439387130dbe076c49c41eb839608c40f5892d052624820f5c0930462072c0ea8e2b0b5a08ac3968e330e4e0aaa0eac9f5052627220dbc4f3127223e411b82ec82ef389c0bb411f8d8a251a020c1cd04aa0c9435284f10e92174413386b5147212e4020887d03aa1592084c23303e103be19481a6812b0254585848a80e327942ca801e8093137404a81eb0735007e05b804900e2042400f816901de26dc486895b13de13741e385ad02ce249c39380910e1e1d942b340ef82d2042400f811f152a14f40778951137a24144b389b1027e1c0471981998e4e136a077c11f0a7a05a454a81030212007c1e381670a76030c34884bd0dee08ec0778d491ade07d41b38d5f04e635da08fc9b90212007c0b3840c803f0c141e3856106521394352834f048e07340c6806f023e007c0b3803b08de0b12084c109128226dc1e385ad012605a4486848509ba15e2084c3c7060a15842ef85a50b420ca43528109152a14f40db8169020608b449b8951137a24144b389b1046a072c2f583490d4604ac18e813f01e636643808c1306c20662116ca950a7a040c05384f3045a24bc4a388f9126224ec2f580f31a3d08b61fd82350426072c48386051cfd06de4b78109937205a42bd4071809201c419e8941132e26dc4f786a3067e155c54a89710a9624342428a8109ba1c0438386f50ee61d54084895b039608c40f58312821338cc26e812b152a25c419f86a309ca08f41bc82c103d60b0c0e489830212249c0db89db0a0627141dd86290df216b421483a713a104260ce835310521c7408580ad0d020e1c11682f10211152e4a089b702ca249c049823d0a95155e19e89ea8a9715a44e243fb8b6a254c47d83fb035110ce3648912867b0cf44c689330b6a024c2a5890109ba10cc245454b867a26340b2891b133a152c4c7433d8ac60cf436489470b6a1b24279891309ba122c383877308f10cf60b282410d92155c4a3833d012621944e5457b9286124c48789c70b6a0fee38384dd012a0eec1fd8dae8a3b059448b40718092139428e807113d515e638387730acf18a44e245638d9226f2290c5210991155e48d86c9125914de25e873f12c11476256804909ca01c227ac901132203cc4b144c98af63a2c11344bd8bda17ac4e544ad93321b244f944318476196c4a6440d92ba24a426489c681df24642648968809302dc21184ad097a108c07785e1095a01244a08169090a1c1c3b98430809316c43608169014e13cc4a38913081a288c69f863b009113ce049809111f103be25680ef0979136e0b3891e897b26dc36089bc81df05a407784bd01de12b44868a5d0e0238cc19289ef0e4e27ac3df895a897b059c49340ef895a1b040b480ef0887059c49640ef8b62136c22180ef0122244a221c5b1064a091c4f9891314ba110c30b80910e0225dc4c48a231c6618f4307863b13ae00844f040ef92c208ec07744ad93ea27b44dd81671256152c4e4443782ce24aa219c7070ee618a44c744318cb22712211c31f076726744f783738d9e27d218fc31f0d821b244cd431f932e1b144f6427b8aae09ea189c31306760eca17dc5b9063e07c20a8ce7b0979040651286c3144d022638a87cd0e45002e27c84fb169d0006000800b131a1b2c4de400b801600044db86c71379002e005824f069e00044de86c3137605444dc400188160004044866281ef1b4c4f54089800203dc01785d902c602240ee853d029e040436385b51cca14a44e541018a26108c05384d1138a27bc540890d090a274427d83bb0d462f4438086f5020107764a086c7128d02264a189eb0b6a271c294890e8003022407081dd13e600044eb83710b2626b20eec0890d9603844cc800113220dc42c9898a81c30ab4337899c811300bc00580f706ae058c070808903ba0bec2c989f283bb093c35184fd02a213444e38493121e274c1dd87010dea04ac080c6f90f3210dc0d540e1849e058c01784510e8617fc08081dd1396251c48980e113e9077626886a309fa1b0c4a289c9122225d44c38093077614a4095831d09160d1412e85b70e021c1c37a82090df21bcc3cc81dd0356038c1d284371cbe3c7a0dbc11d036d02263528511026613ac0448eab0b7a10c2080c2d30c2e0bc41b940f781ee040448d86cb1259040607b800b069e17e449683290d8e24a43c8892681ef002c07b81010bb21cd44f786d312de2672080c51302e2002c289834f086627cc07bc00b0d961b1c07b85d90e6a25bc4cb40f78a2605c40058513069e10cc27f84d10a26102c0b684ad0a3204042cb80f6897f15a44e341018e8638ac2de8101075912b63cb8e330abe271a249c9430916243a242c9410916243223cc629139510ce2c0879085af0b5c4fd43f9849a17d439443f3951e1b2c53742178a262a2410b42af951e1b1c54341018b0e0402124ca8f0d862a32021c1cd0492287c2b18043055d))) (q (ReplayFast.packedGroup 6 0x133c5a540c792920114289895d15aa1ac204ac0c7008b02540228302814b1df40f94095808a02544a480a5000225444b084d1081613f40b186c312be1d6c0e7895d0a32075c3cc86f50351029652886b0812b0114052894c808b02540228972812b011404a80b992ee1b1c4b84095814a01144b1835106d602940228963012a14f4528800112ce058c436896d126223f44b5840b09f23b8c24080b8812b0294022896302c602540c0815914161b0c504418194ce1b0c534409595c21b0c56f40918466072c27d80b308063b2c371873b094e1dd40bd4045808a02441a8832302c6244c363890f0f222432048c0a5008a24044ce82ad11762662022c0a503d607bc04a875b000213ec26a812b02b2100c0c081f10d4601145008195126e24f449d85ad01220eec68340458be202cc4dc89dd13a60eec0ed84c108521b7c02241f182b2144c4ce85cd128d07be0ac81f50d8607c42ec874303de266a0fac15903e217643a1894703ae26720f8c32f028a14fc42882ae83d702940f880950302271c50081950b5a07ac115893283d716b41a8844f045e066c49c41818eb6000426a84010e6a198c328819506a20b642d6844f045e066c0fa84fd0d8e26dc4ed894103d606020fac00109aa26f44f0894709f207540c0c1f50a320a543cc80f10dea175a04ac0010a5e13e43a185d90002135411886a306921b0c15689bb06a20c8c0eb82d9081602442278945142e08bc18e81cb04121bd404a825b0f3206040d582910caa21da118c9bd133a27d41a881d7089e251c11785b9033507c64e586c703e20cbc277814508d221442768a870b5a08ae119819a83e3272c36189c883df075c4a241eb89021b1c4e841d786a214e20eac48113ad073e4aa848112ad07262b88600814b029433c419b8396073a0ccc6770c89029636883590cc61b2c0cc89771176280429f819512c2251c48980a51379066636589f4832f04942f240ff800e03fa0c7c4c91d3505de17885f2807704a41d382f3007504262c4800e81bb162405e40719d0e3b2a037c2b3057d018e37b89530162245a024c34b05c9010e3358984804b12b44f5401f803e01c4024802500c6063402182dd1371010e0b3806304aa01bc19280430f7e24a2021c3250f7e3794192825502ce0d3c0b4818d00860d2c48780dd064207aa06ec0911bca0c9412a8167069e05a40c680430696142c0e689c9046202c442c80dd063226ac4ba85850a62066c1424043839a272c4fa89130a1202c419084c110b2179c1a1844d00862622031c17702ce09546f2810902d2018c48b88f71256248437b83210a0e1d2a031c50b0696018c0f885b3120e0754251410982ce24b40b48108823f261c33589de821309546f280631226053c52e87011c660aaa031c9c90a12018a077c6730f49018e488895f0f4a1c3c37a863f0bae25d4078857c804b0124038801f02d2018c08481ef004a24dc48289bb0c161c0471989af0abe136a012c10901de17fc0b4802511f209cc498834b0632216449c402581de05a40f781090bfe093c1a78359023e122c3838773004a059c495865912410096245870b0f861c04719831d09ba04ac1a5871d015a21644e489690b7238ec0cb8025137e18ec0e4849b0452186c541411f9222241c32c87711c66157c357410981de05a44de8947045605a448985ff049e0ca429e83050cfe28e431d82c10bdd018e4dc8943009201c4031810902ce24a2084c1690696243c18e81ea80c70124038816909e6244c18e80630e0e1dcc1158169122613741e385ad08f103be0cc80ef02d2047c0c7810904e6075c0e5823306b2059c35782fb125504260c78167122a042448b418f869607bc0c7895f03e323ec190885912a5063e285818f11f216cc4a241ef878e0c143218583024103be0778199926e25440e5823302d224144de81ef0e1e06620f7c31d011e1bd4397860b03de26ec2d683c681df099c0b480a701de07c4139c167122907c6077835903e2075c084c3c70b5a0d640e586af063a04220f8c6af12ba0c740e5823303e216e421b41d782ce245a077c14f0a160a4c28582a101de1a9419483c7060a16b42de81d703521c04719827283af0d2c285814f09e6072c12b803d015e08cc3d28d090e1e1c4c326878103ae1bd439c85651a42122c1088d2f053e23fa077c50b029e0a4c28580ef054325740c7c7a50e1e1bd4397848b031e2442149c92f12720ff4199426782d2047e133811e84e7254c2d4894a823f251c4b0891313ea0c742dc811e84cf0f1c4a38961122616b418e811f83960422024c071003e012408f859513310226044860e846b18f41c6423187fa2722116c1651225047e2ca811f13e507561fe8906823f37940ea404980e2007c08f8595137216540248998845727d448989cb091636cc32c42078ea21872024c595009207de4f981d58d8a27c2024c943009213944f9833f03aa13cc26b8929121e124c11e870707361dcc16081f70b5a39bc178832f066e04741c341f789ba18a44e34049928600544f981d509ae0934494890f092608f4380870b0f8a01220d1c6490241012609585030d4601244b9875b13a610a40d189c680930cfc1cd82c106ae1a8c1348049066e07240ce88bf03ed07ae42c89c683ab059449489f3012608f425f41b78a420e2208fc071003e047c0bbc5951371) (q (ReplayFast.packedGroup 6 0x123a0b6c001160105660008a5282a300044ca414d800227a20a4c00113cd04f600089e4827300044d2412f80021052096c001159104060008b5281f3000456540e1863a09da063c5010d7e1f243e586dd0dbe04f422d40b99de217da05bc17d028608a2057c6a70d5202f200fc001003d029617784b68133094c2e98188812f1b5406980db1979024e3088a56800b000400240738d8a2d8a038c399018d01261c980728083000405b402f9d320a62006c00d146500ae120823d1281003605980af148d0006006802b000202e2015c00d0b2a25cc000c02b0002198a005c577057500060208099012e012401580a501c2133c017814502c60e3c0058ecf02a2000424081010a3206343cb82d31c66183c07c40418132025c1948049014a058c3df810100820006267802b00023b3c0a88093071d0106024809706521efc08082330132058c16e8e2b075a158401585c300821b1c49684bd00e101064f789270e4e3a1c02040998092025c19487bf0a261a740158099014a0384080822b0b5a2984234863b000205ec1c7410180560c0a070c02b03b9029602480970a7a00ac0c04099805624343638912812f00ac2ec404980561cd2020c0af06920c5c11981cb025a096c12e898304220d340bc8494805700ac2ca8158805706a4015810105ba06a4020816312522944000840700560404160824f0292010c0ca4041835229444dc84d108160004005802b0082243c31f86f50f3214644a1882d09d63aac2d68529138d00ae024812f00561b2c04c86b50ba21e0c31d8e2b09d6244c0bd89d680570124097802b01321ad42e887830c7638ac275890102f62642049c4810d75012604986cb0092258204ac2c30325024e024802b12990126015804912661b2c4a34049812a012401582330396038436580991dba1e547158623000226f42d68015014a102c04984f90272025a070c1cb04660c5c04a80490056026476e87951c562564000898d0b5a0b8446b840b0126053204cc02b01c102560158aee80930564015c1a9005601243bd84f10d6a04bc31d88fb02f62552024c02b0352025404c816d0a7a2494000896112a2255420384fd0816120428c879702c638cc48b804900c6189204cc02b035202540b6853d000223ec497896112a225544ab84fd013105b64ae802b8352144c015877b09e21ad431d869d02da04ba015c1a9012a00ac0b18595035500ae19481a704ae144c053800100560b7448789b902560c64279863f0e02250c342823303962f1c69b8271008625fa0d5c9b91252154c4a141a98b2a1d0a04ac595012906964f1821e83431e54528817280e31514057834700e1066e71485ba832b09ac4c240998902102c04c4193862222720c0c9d10d8e275a0bdc481088d05c615c82bb05e20684007416d88a220b4487844713a5056633c899882ab10a411a41519d82249a09ec4af07d9047e18c8504821b180c2184101865228e2020ca51008100ce019827a81fb0bcc6dd40fb874633ea07bc4ef0d1e0a0c2e386b2818f013c77984c6814b07544f0406186960d0c4c4400d8a2601840b882690122003204dce250bed026605281aa80c30184134800d0132026c45d816301c1026e289824b02e502660308269001a0d5c22780991176038204cc06104d200341ab844f15dd002e27e800a8117073432b85c1034901f611382230ae2050a030c0610eb61d0a030c269001a018433c8999049e15ac0458269001a018404d804308a21a143a1882d0a26127c30c8e2101323834127807c813309a40068061018e02640b18999047a0fca063c269001a144c04881728137018450187428087010c4f9406184d20034048806081172774045873500020256528874281230c8c16b408b84d200342898015000205cc022c357079a026c07d808b07b5003600684f9018e011428980950646024407b834702022b5407e832b0c2e08bc0b6832d021a064c12f81ad021619a40aa87110dba086c4ea86c313ad04361a3811f0d8604344a3411f868e2514086c0af0a8a072c57b40fd8122040412b851315aa0b641918451089e00ac17c80fd021a21dc36181d4821b0b6419185130056113c17c80fd01ee2b5435c810f0a8a38cc3cb834709f2043426986c30a32100c4e5410d88a227d44ea811f05c50406048851315aa176207cc9830d8e262207bc51315aa17e2048c9290e6a1d0c3ad8a510c32114441684f90a8a1cdc27b406181ee2662006c12f00c2003404a80c7008a14bc52889b301f2248a030c12f018e011404a800d00c2024407cc5531279024602280c7012a0034030852f136614fc53d89db021a2d32030c323149a101c29789f7047604bc51482130336085451d400d83520254063800d018e0114048800114a200bc289810102a2135428a806101f20922080c00114a200bc28980610a2e09242ee815901f304f42a08100812300bc0008a5101f2054426984cf030229e40488b6481f30004528874301f21b0c2c982fc81f3000452889c9000229443a1859305fa03e44a2415189fe1e94719879714a206540bd85dd02a21b0c2c98b2c82a329442c98b2a801b00bc0eb821702a208cc086800d13dd075e000853f0e69073e2d580bc835301140d481cf0d8624b20e7c0010a7e24aa048c3490be202420d4c0451251065620786ba80ff01fc011418189a6) (ReplayFast.packedGroup 6 0x3e46e7804f19a60ed408d8523009e334c09783b5084a05062ca813c825f013c66983b501f2373c08dc0ff0005013e07c8dcf009e000c1d88118809f03e46e7804f023600b4097852703ea072a097c0f91b9e046c2c58141005a013c0e9818b0ece1da4736874f03ea064c09786090372375a0e9c02d0236013c1f28dd707fa06e40e5c1930ec601263758048837315447468dd480e300b402780710092149c3738e6d0325050607c8dcf0b2e046a07cc0f90282000a07cc52301f105061d583e3028106de74581c681f30f8c0dc8d5701f206da0dcc57507560a620dbc00301a2334a0a0c13919a503e602083ab161e186c6eb8d57024e3a2c6ed8dc3044e1af410780f881b3057437440438246243c00f8a5113e2137c19089850c1e1c3c37a8141021e106c34280431b823b8c06c894304aa36fa0d9c49d043106061c9818083430e4c1ba419387260dda0bec39302f905ee1c9817a831f0e4c1c2418b87260e0a0c1c393070104be1c9812e814b0e94052415d87fe02920a1c411014904e61d180a4826f120c0524125873e029208dc39d014904661cc80a4822b0e5c05240ff872a0292041c4eb0105001609b800481f72a5400240db815e06e2038c02d00e1034e56886c5159d030600980fe801b030400640cf87420292066c3f509560fc2065cee1085611ca054ce6f01521aca05dc45908aa114c6df40999b72116422b8e06812f0734192834f0619022e0158996810b15c427282f70a3612642cd86150d6610742208ef08107191c21640238046029203ac37f014901561ab8e9903ae06dc14c8aa8808b172c0228114803b00742cb80a4808b02bc26640358db60494050401d8726011409e84e30836059c16f8083003a1a1425082630b0e045471281d4803b020c09e80450836059c16f8a030a1e093400e80bb07260f0c2488ea10b0e163c0dd81b3038a0b7c13483570266022c1028099012e00d42aa83950732000c66e80370db211ea01ac1c5012e02bc1348357026615540f8805500ea0e8c0168003030a1c5c38f85fd0ec2060c01a8e19043a367202ac555015e09a41ab813319b6335401b81850e2e1c7c2fe8761006a331c1438085028633e41f7815d08ca015204cc4490cba18bc390847c812f025c07d8e1a812f0e541cc8d02810704f4287837c808b011400e80ad06ae04cc09e8167066e022c5018165138e26644f88943121e0ffc11e8e38808b032c0f586ab012e020c00e80bb072601dc10f809907ba06d414b82210089032e00e80bb07263a840418167012e093400e80bb072601dc10f809907ba173c0658dfd072a37fa065c0cb13e61b144cc40cb933608f45464097803a02ec04183931d42008a041c41b0279007606d801d07260d5c099824d010604f419b808b012d020e00e8393049a0d5c099808305be022c00280978a1e106c0b281610db6049405081dc810700741c9824d036e0d5c022850f083605842a68096808b07ac3558080803b093400e402399de072a00ec3570a220a94085813d0836138c0b3804507f2046c1c9818f023204cc065833701160074204858f03de02bc21784cb077e020c0678023032607ec0c5820d06b6034c00181e514dd00761ab82a5021604f40b3811b0726063c022841b01960cdc3308077031600740da822281970e4c04b821f019a032c06980d91a1503366ff8d2f019a077a04bc0970271011602282df01b7059c09e404586ae0a9408d8393031e04cc04580050836280c0e28357008a102406d80a103a606cc11140db831606cc11382970342033e10880cf01b61522108c3a3141d06860c981fb03420836670839519c507ee65f839519810686069800319e6224466e41399bfe337c1ce8dfc816f099405b40f183420102043c3710149019e0438066814b07ec0528965135a08344818211027e268400f813901e2269c528841b13560644305808d126a174c4d483df04e903c607886c1135503c629e89a8814b03c410880a5041a240c00f89a1028a0c2c49a40a581e226ac4d489ad041a240c1088191011a007c4d0830b126a1b044d3853904aa174c05240f1841a240c108821501e21cf43ad89aa842b04e44d4865502dd084609c87011c66059c48e82111359084e33e87028423157c4cf420d83f605a409c41fb83f6262a104c335001d07ee4d681fb0d8a26aa0fdc1fb0d92269a0fdc147135107d61e1801e839f12d425d4147828e173c00f4147803e160c2c68147064e214432182f3039d051e35581eb03ea13940fd85250a1e160c30a8147114107ee30a869701d507d635581eb0836007a0b9ce2b14c203ac0b941f38d2a11da0f8cce1074638020f7c35707f202da0f5c041029206860d0801e83bf35a40ad8db683bb359420441db86aa0aec15b815b051d075e74c8e9a80df0d4c03741d58b0e167a0e5ce0f073233c20d6c5d506c905fe5b7820b16c104ee16a817e823f0b0c12e811f09b208340ef8094826f139421f40c78cd6031a09ac49d082e0f12071c0e31c4e04ea098c329021103a62f182e901d1026e746809a804f092c013834f04961d1409a8131026e008c4f1803d0b5a0c1c17a81fb03760da20d5c08f04c106a620b801e80cb019405f4195864a0954426419399fe0e5467b407587460e646f94001800201d20c4c00109110606000848c82fb0004243417b8002)))) (q (q (ReplayFast.packedGroup 6 0x24b402c89f514a2014c4f740599396016401d892d0a12258401a8947029a05a448984df01de3b8a02cc035128e272c02c89ef0076014c4964059829a05a44898035128e272c00f824f02ce294449689f50a12137c77180b10e0238cc0ab815300c2042c1684035829a110c03680591cc202340a681691226007c0a289f51396142405881910e0238cc0ab803500c101b612889cb007624b4284896100b2007c0a6814513ea0c940b489130f4a1c3c37a8191011a07fc0e8806d0836072454e406d8a7627bc4b089cb016a053c29b80c3047635ba02cc01f0ba627bc4e5803b125a014c4a3832513e61efc01d892d0162180c4b0853b0a6e030c02ac23b04a235ba029c14d02d2244c18e84050162023c11f854710ca178c4fa82e90de2080c1e3403b82ce053201ac24713e600ce19286168037019c03680330a46007c287835702c2125c0b2814509de051c00d803505aa067407b81db0b12026a00dc0330a46007c73983dd09860ef414185890d26003c00d80bc8067019c036850f06ae058400f813518aa019c287806d06ae05840b2801f050603ec01983a70252193c29580830896170c178813b032d00ce00f84ef00ce143c29280fb028a015c0a3803f00da014c01d813502860d5c0b0816502661a94019808d07ae0f440758469099603b431d830f084e047402a8eb30d9216fc4bb405592c624044c884f5071a029407140539d3e24ca019c0550386040c0298059024a00ca029c0531a2d016602a80531a350156035808f086500ee287835702c2007c141813502ca04cc0a28057028e00fc27780fb00b2394401d810300de11a4179806900aa0db41de8ef108be0f840d28079022a046467240799c0636542968ce080df051c02c85891d1901b600f80670a1e04d40b2814500ae051c01f80fb04b214ec29b806d0936193c2958e0b02de030405281150a9e0e2c670406d82063664029c4f50d92014c4bb406b811e2402033c58900cd01a6177823880cf007c02b82e7001d0166113819f001e0bbc74a40578262007a029c9d701e6244a027c3e507ce35da025c5c301d5012619281a6808f07dc4cc403f811600ac11f8932806732d408a8cb8805b0d4c312860d015a042c05b402999f603fc681400583460012009c4e10856378403384ca800300a45168451005200cc587802d0aea00040ba8e9b18aa011c01f80a5172a2e446738cbb199e00dc2ac8013198a10ec07381890f121e1c7368ea7072203141bd80ab01ea01e403d866702220f2413782790b760d0c3444013814a15d474d80070ab200dc7458cd918aa333c6738013161e05d4024804b19da013c6758699051a041c71585348097336465d86951ca6186c6748227041e04b4561841b010e2ad2024c0a50ab200dc7458cd918aa333c6738b97172605d4299855d19d610e4025804f009233b2027c439055215b4315829d0f6239b43d68f2305920dea025cce70e1232cc1e581e914e229dc259883b03e501262ba8e9b000e0044024846307aa052c051404987a20f0201fc029006600b405285751d1631545878b93172e00fc34a846d0092012c136816104fe1a0c1af802101060202025cb0f172e2e4c2ba8e9b00223a2c025846309c2107a025ccbb0562089c33a40498d2a10ac27481ed0aba18b41de81d51ca500fe66c8ccf19761b9467682eb055200fc34c8aa103d500fe080815902da02d4037812c805b00a4000802d0067033c0528ce2805b156c2ba861f0b360b6c16e86950d3202942ba8ced005a114422b806b199d00b6675862b0c3e01042ba855b040216b401e801f079e005474d81cf087204140198cc48053029408a8ce0800300a46e6805319a6015c6d4804b009e374c0168ddb0f7600041518dcf009206041d48787000617f40628df5056a044c6e18d8901ca035c068806d1a4a355c01f807e8093013c6e9805319a600b46ed80011b9e00a40db402d80a6334c0278dd3014a014c01481c70b3200b400f8417027900b6016811b08a201a2016c04f1ba6015c6d4813d1b9e11540c989dc8053014c669804f1ba6029402b8da9005a36240298cd30052012c0278dd3087605ec024878c805b013c6e9805319a6029402c8dcf00a6334c0278dd30752000c016818b1bb204bc21a8116825f0a340298cd301ae1e74692411b809e374c0298cd3003e04f427183c3005a15d41218c3302fa277421c84631bb20ef42ae862d017901660298cd300ae36a40278dd3024a1154000801f1bb61a5409e89dd0a1a086202bc05319a601640278dd3014a0edc00f841700ad045e0bd87891cda07d40d04059809e374c0298cd3014a0ea400180d71a4a03440d44057825e04f2029c0530396013c6e980591a4a045c6e7818f00ae06e43b5405780a6046c00181cb009e374c02b81831b520f9c0d4cb7d1aad063e08b8dcf0ade06d46e14117875e072a02cc1cb075e074c6ab804f0396014c08d8dcf03c606d46e68dc300b215bc0c7876f0cda1cac23d8117053608143c08da882fb06a40be41d38236000c046879e83731e2c0c041a99cba0682029c1cb00a60ebc6e7405382361144029804f0372374a08dc1cb0352007c08d81cb809e374c0e581151b9d073e28681ec839715d437641b988aa16bc6d44193839e11d20c5c43908ba39740bd412f8b26010208dc419008103e60b380c2809f) (q (ReplayFast.packedGroup 6 0x34360836e81b3036400f410b8b2a271a084c0ab024503fe07f8139023235e207fccc101fe32fa052c0a5003d04163ca804681f30fa46b9406d87ca0fac6ba4005800a01b2070c08901c1039e0a1804c818f013400d85e901f2263a062c0b502c102de07c898f12f201d40ae85e9068a031a044c089016d03060e181b5040e089a05bc6930d2e039c05b80c1018a28b400d8015020e26444c7807502ba386c70e843d0d7a367470c810514c6266c3568e16820f165407c4105818a03ec1d6810281f3006c364804c81cf030401640bd999204646ce40978186009c1a780bd048e07342268571008202bc04b846f0ea2021c752818d03760b140ca8e50817b0c940618247039a07e40dd818c808702f402140c98a6a00a205ec0ff02723382041c01f014a108a028c02d084500de05e80c904a6189c01b80f90c620be41808223010500de12981870bf61802001c1b5037a07140208d9d1a8e363c6cb80031b3615bc02887250e322b3468c821f00ba04542ac80371122119c6d08c3b030a368c0ec8da504d2069418d8697010e0cdc00582bb0b9e09f2039c07301cd040604a8a2c81f31a5c29a40d98132028c066859501b2173c016804681ef0334051406d9ce201b207ac1b300d903ce542806c8097012c0364013802601b2078c0f900d90216042806c81df06bc03640ed9bce01b2075c21900d9039e0bf806c81cb09d403640e38a5601b2070c3c500d9037e175806c8043008403640d994ca01b206bc37d00d903461e3806c819f379403640cd8a1a01b2064c49100d9031624d806c8183125c03640bb89c201b205bc49d00d902d6287806c8157059c03640a5883601b2051c52500d9027628f806c81371394036409989c601b204ac20b00d90236452806c81170f7400f40898a4601b201dc03b00d9021e0b4806c81070724313408183c20a0203fc16901e1002e03d800b0b3501ee0208e5280f328742a7406f82ca058c078815102921b1400d406781760262020c58f0082156c2ae858f0b22019a035c2ef1b8d019e0758d4a80bf381408a8e0a80b314dc0264049998602946be4017802e3592021cce302323802014c0291c3604646814029827200a201ac67d057900ce0358932805b01640368167005a1654494402d803e0164528806d0a5e00b400d816702d200cc01a890f0086157c38786f50c1601244a140358b2a0162019c01f14a216544f8402d80360164036816702d2270448380331272007c52889c909be24841a58257094a3b8c4a987011c6620a401a89c705a6160c2c6802c8067007c0b3892104ae106c54e85e7011225f401989c680b3006c02c804d0d82271c02b89c880b301b40b3804d02d201bc02f803b080a251402b80590035017e0ec806d02ce01340b48067080a140402f406f809a1b0400d406d82820102033c1690a5e006c02b8167080a016202fc01b00ce015c02f4067880a05a402c405f809a1b044888945125608fc047834b0bb50166494890f128602c411f81aa80a724444ea89451256136442e404d80360104029804d132e007c351833f00b2260c18f814513d6250401f80fb02ca25c44868095023e1d544e886f50936193c54980e080b3014c1aa80410a1e013400f831f028a05944f5803f121a04d4141805913b6017c02581790082379c17889c513b601d407d897105aa243400f817119a21a7c24d893f13a2040c0d880f31b29017e07d89710c76193c4e88137088d016616a8355023a19f40b84053809a007c02989eb02d6015619a810880a7006c18f804d803601040b4890d009a249c4e2803b0abe2504387808f0dea06444f6805713d501360b380408077007c0a28d4b00360c7c19287bf003e051400d831f0a76030c031803b0a6e1b0402a895e8077018c061853b003e051400d831f12b6249c4e287270be21c4c6a586df0076276c2868497036635f40ae8115019900ee49380c913060944019403592fa043c490402b821a196c4cb401b93e600ec00d80ad029a014c496850f006a267400f805913ea051c0b28135028a244c16a804d128e00ac37484d913ae126c0cc83a70c9e1a7c33d81ac80b301644bb89f3029a014c496850f006a267400f86cf13de017c1be844502ca278423f89d702aa244a02cc9f300a624b401d8355003605342878035133a007c07d82cf13ea1b3c4f7837d02b61a4c3a3404d82ba272a01dc05913de013401d89f4809b01bc489805913de006c029892d009a272c01a899d015a0534287801f0d56137c0338977013a251c02381b3047a0362033c06f122601644f78035133a26240a68053125a143c00f83b913e611144eb405980a624b40a6822d006a26741b98035133a0c541208989067201641ae863901f627ca02cc035133a006c4e58405048202b400f87570de6037c0478145128d01364c4801b015a00d44ce896100da01644f7814300de244c0268947006a019c4ce404d825608dc04782c701be12a4370804c80df014c4968165029901b60a68053125a143c00f806d06c627ca036c9ef029a007c20b8035133a258411b89cb0a6e14ec2028e0904b2051401a83b2803701644f78035133a053436789f5003627ca033c01f028a0dca029c035133a014c4fa80590d9e27ba030c595008d01662ca89f280a7053c03389f28077051c4f94035803e272c01a89470076) (ReplayFast.packedGroup 5 0x7c052800307ba161c0088027013a00dc1df8013038a06f40d280390f7229fc03583db02d5000e085815d003e173c2ca80470c2a001c00984350b2a0294055802900f207140de81b5006a0304165800302be19c2014c0ab004e007c2c38011013a00dc30a83d30b9e042c1df8007002610d40528043007a017c07880bf00ca088450e81fd017a10f4014403d814a001c08c80d51a7900de02880a501de16b401e4027814a0362008c435014a019c06c4007945a007c00980a51d42001c1ee802713c60144067858705323a2c04c858f014a035c07b8036800f004c75080070022161c14c86ed014a18842e980a1081101167278044808301c408c403f813602a201dc089010900be0528040803b165400e402b814a189a013c0991c490086044869e803302641f0401380a2021c00f810d020900360288089001a00fc000400d80a2022400c803b01ca02ac05280130186003429d801f01d6139c02680630a6e0122006c051011200fc01680510076008432980e5014a108400980ab018614f405d842b01be104c29d800d077a016473c402180760084016401381560064015846f0e421d44028802700760224125804f002600b2015c02f00ae00ec044824b0f7e00ac079802c80af014401d80e5014a02ec00c81090856092c03686fb0b1202e2017c051005d014e0288089098a0a2c057403b80a20224043801f00ae006c07580d70156039c026803b00a500660288089005a19f434f8591003e015c07580190426032c317866480db1efc12580fc80a30334016805080d308fc2e2405180d2014405a801f020a05aa034c02500a3165405a816b019a007c2c4820900a1019e04484a080bf330467983eb1a0100be07a801e80573a2c17782f3005e01a2000c00100be007a000c1c10b2a0b540dd82dd0d2a022400a8a2d0002048c0154001816a022400f8099014607140dd82d50b2a0b7402681c100ce02c40004067803602dc00a405f8d321a5402f806710220a0c02582f10c620372033c0cd0112026404180a280bf0334044809901461a640108087015602941fb804d003600ec02b80538d82014c4e4404f85fe079a022c53b1ca20d4c03e403d807a0112020c10b0082383c0368e128083013c07c8e10807f03ac00f401781a62a9a005c02d037a070c00b80150056002c03d402b803e05ac033803f00560cc404f82448017162400581c30d1600ec728803f018e017a005c041036a07140e1801700160aec0bb868d01da1c6c21140b1814a00fc00f81450105024e058809281ef15fc09380f6821b022406b40979bee025c4f140358156081a00cc56b069a06c401a400d8032))) (q (q (ReplayFast.packedGroup 4 0x112005c003001500be02880e08057000c211402980060132013c0031a95008e02880da803b0144265401380a2028a008c0030b4e17da003c05101e9001602881be8007165c00280a5012a000c2ca89d2800b00b400280270062001c00f80610076173c015400580a2161c2c780af0046009c04e801302d600c4003800300ce1144008800502b6007401481210dde1332014c0510b2a00fc0b9802b0682354200ec0510b2a173c1938641007d00162c380030b1e004c0b5802700ce114400880050046165413682df066e00bc30a803f0a8610bc00e801e80470144013801302d6000c2c3828905320584177802300ce11440088851003d008e0528100802f016c02e80c4800f095c003801302d500462ca80a500e62c5a003c051000e095c0138067013a00c4052858f0b0e1884057801f07b2132c1de841d00c1001e085806f049a094c052800713c6069479080951d4209340018595014a03fc0598ac2800f029400f862107b9000e05280030c42022c00180070022004c12b816b021602940e181c1004609341298595014e278c79080ff04da0cdc50180b3002d000e00880070b0e004c21a8595014a009c04e801f006e130c1de810b03aa000c1ee802b005200740b58a51012e180407f80910126032200ec0510c02007408e82a68053) (ReplayFast.packedGroup 3 0x153415b8035145605e200ac10701f600142288007145a00340448589001e0cd408183c3132213d409b8ccb1b3e01d40204005804e007c0a28025000e003400a80e30056264401b8001050600bc1fb80fb013600c40b584f50052258c4c78901126600cc00d80b102560c6409f84d90d4617a40cd87010e0e1c1405680b30f521d04136894d12f200141a2825d003a1184010863b0102184a00ec47108d6007201bc025003e0154013402b820e0092013c025001a00aa012c027000600a400f814500fe02ac06885ad121e250c4e38929047e0c7404780e900d10076044808d00a6104c1de801c8007000c01240358006)) (q (ReplayFast.packedGroup 2 0xb4001801f004e001c00080890132004c00682830062002432783a7009600841e78573004500260448145000a11440038a2d002a002c0da81c30b1201bc00781a505de0bcc00b807700360314004822514c6004400c401b800a11440038a2d011200542c4800f05e60bbc17881c3036a002c141800102b6) (ReplayFast.packedGroup 0 0x508a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23577 : (runProg 6 (evenMask 217) (s23577,get4 s23577 0) p23577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  intro h8 h12 h34 h60 h64 h72 h76 h80 h84 h98 h103 h116 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s23577 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4120 u12 12) u76 76) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1146,Z5103,Z1146,Z1146⟩,⟨Z2038,Z6170,Z2038,Z2038⟩,⟨(R (R Z2839 u103 103) u127 127),Z7652,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4458 u60 60),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1332,(R Z5500 u60 60),Z1332,Z1332⟩,⟨Z2243,Z6522,Z2243,Z2243⟩,(R Z3046 u127 127)⟩,⟨⟨(R Z507 u76 76),(R (R Z4910 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1493 93),(R Z5699 u60 60),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2393 45),Z6859,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3451⟩,⟨⟨Z883,(R (R Z4997 u12 12) u76 76),Z883,Z883⟩,⟨(R Z1786 u33 33),Z5954,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2617 113),Z7175,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4184,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1193,Z5185,Z1193,Z1193⟩,⟨(R (R Z2079 u72 72) u103 103),Z6252,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u116 Z2879 116),Z7801,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨(R Z294 u72 72),Z4540,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1369,(R Z5531 u127 127),Z1369,Z1369⟩,⟨(R Z2292 u76 76),Z6622,(R Z2292 u76 76),(R Z2292 u76 76)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z560 u76 76),(R (R (R Z4929 u12 12) u76 76) u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1510 29),(R Z5744 u60 60),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2476 80),Z6920,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3496⟩,⟨⟨(R u84 Z971 84),(R (R Z5014 u12 12) u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u34 Z1829 34),Z5998,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2708 113),Z7265,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4332,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u8 Z1221 8),(R Z5287 u103 103),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2165,Z6386,Z2165,Z2165⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4606,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1413,Z5567,Z1413,Z1413⟩,⟨(R u109 Z2321 109),Z6740,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u64 Z3266 64)⟩,⟨⟨(R Z695 u16 16),(R (R Z4962 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5801 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z7017,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3566⟩,⟨⟨(R u116 (R u84 Z1033 84) 116),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u116 (R u84 Z1033 84) 116),(R u116 (R u84 Z1033 84) 116)⟩,⟨(R Z1920 u103 103),Z6048,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2764,Z7375,Z2764,Z2764⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4386,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),Z5427,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2223,Z6452,Z2223,Z2223⟩,Z2995⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4710 u60 60),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5631 u103 103) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2356 109),Z6820,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3337⟩,⟨⟨Z776,(R (R (R Z4978 u12 12) u76 76) u127 127),Z776,Z776⟩,⟨(R u80 Z1640 80),(R Z5850 u60 60),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2553 113),Z7095,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3639⟩,⟨⟨Z1102,(R (R (R Z5046 u12 12) u76 76) u127 127),Z1102,Z1102⟩,⟨(R Z1975 u98 98),Z6090,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2784,Z7537,Z2784,Z2784⟩,(R (R Z4084 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4134,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1155,Z5125,Z1155,Z1155⟩,⟨Z2044,Z6186,Z2044,Z2044⟩,⟨(R u64 Z2848 64),Z7663,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u65 Z239 65),Z4476,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1345,Z5504,Z1345,Z1345⟩,⟨(R (R Z2265 u12 12) u60 60),Z6570,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,(R Z3050 u127 127)⟩,⟨⟨(R Z511 u76 76),(R (R Z4915 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1497 93),(R (R Z5706 u60 60) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2397 45),Z6889,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3456⟩,⟨⟨(R u84 Z921 84),(R (R (R Z5001 u12 12) u76 76) u127 127),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1812 u103 103),Z5968,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u116 (R u84 Z2663 84) 116),Z7203,(R u116 (R u84 Z2663 84) 116),(R u116 (R u84 Z2663 84) 116)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4196,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1198,Z5216,Z1198,Z1198⟩,⟨(R u45 Z2084 45),Z6274,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2893⟩,⟨⟨Z298,(R Z4550 u127 127),Z298,Z298⟩,⟨Z1380,(R Z5543 u103 103),Z1380,Z1380⟩,⟨(R u45 Z2300 45),Z6678,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z564,(R (R (R Z4934 u12 12) u60 60) u76 76),Z564,Z564⟩,⟨(R u93 Z1530 93),(R Z5762 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2492 49),Z6951,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3505⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z5018 u12 12) u60 60) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 Z1850 116),Z6010,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2720 113),Z7308,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4340 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1231,(R (R Z5291 u103 103) u127 127),Z1231,Z1231⟩,⟨Z2185,Z6404,Z2185,Z2185⟩,Z2979⟩,⟨⟨(R u8 Z354 8),Z4616,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z5578 u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2326 109),Z6756,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u64 Z3273 64)⟩,⟨⟨(R u80 Z711 80),(R (R Z4966 u12 12) u76 76),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1568 29),(R Z5810 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2518 113),Z7049,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3586⟩,⟨⟨Z1042,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1042,Z1042⟩,⟨(R u34 Z1941 34),Z6056,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2771,Z7498,Z2771,Z2771⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4401,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1307,(R Z5442 u127 127),Z1307,Z1307⟩,⟨Z2230,Z6466,Z2230,Z2230⟩,Z2999⟩,⟨⟨Z429,(R Z4720 u127 127),Z429,Z429⟩,⟨(R u29 Z1474 29),(R Z5644 u60 60),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),Z6825,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3357⟩,⟨⟨(R u80 Z819 80),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1654 u128 128),(R Z5854 u60 60),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2588 49),Z7107,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3645⟩,⟨⟨Z1114,(R (R (R Z5050 u12 12) u76 76) u127 127),Z1114,Z1114⟩,⟨Z1987,Z6114,Z1987,Z1987⟩,⟨Z2795,Z7543,Z2795,Z2795⟩,(R (R (R Z4092 u12 12) u76 76) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4152,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1169,(R Z5156 u127 127),Z1169,Z1169⟩,⟨(R u8 Z2049 8),Z6214,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u64 Z2860 64),Z7701,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u8 Z262 8),Z4508,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1355,(R Z5508 u127 127),Z1355,Z1355⟩,⟨Z2269,Z6582,Z2269,Z2269⟩,Z3082⟩,⟨⟨(R Z534 u12 12),(R (R Z4919 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1501 29),Z5718,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),Z6904,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3463⟩,⟨⟨Z934,(R (R Z5005 u12 12) u76 76),Z934,Z934⟩,⟨(R Z1817 u103 103),Z5981,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u116 (R u84 Z2669 84) 116),Z7224,(R u116 (R u84 Z2669 84) 116),(R u116 (R u84 Z2669 84) 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z4242 u60 60),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1203,(R Z5232 u60 60),Z1203,Z1203⟩,⟨(R u109 Z2122 109),Z6352,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u8 Z309 8),Z4568,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1396,Z5552,Z1396,Z1396⟩,⟨(R u45 Z2312 45),Z6714,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3202⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4953 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),Z5774,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),Z6974,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3531⟩,⟨⟨(R u116 (R u84 Z1022 84) 116),(R (R Z5022 u12 12) u76 76),(R u116 (R u84 Z1022 84) 116),(R u116 (R u84 Z1022 84) 116)⟩,⟨(R u116 Z1861 116),Z6022,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2748,Z7320,Z2748,Z2748⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4356,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1238 84),Z5303,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2189,Z6416,Z2189,Z2189⟩,Z2985⟩,⟨⟨(R u8 Z360 8),(R (R Z4640 u60 60) u103 103),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u84 Z1444 84),(R (R Z5585 u60 60) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2331 45),Z6770,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u64 Z3280 64)⟩,⟨⟨(R Z745 u16 16),(R (R Z4970 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1582 93),(R Z5828 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 (R u34 Z2528 34) 49),Z7059,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩,Z3613⟩,⟨⟨(R u93 Z1077 93),(R (R Z5038 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1954,Z6069,Z1954,Z1954⟩,⟨Z2775,Z7504,Z2775,Z2775⟩,(R (R Z4054 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4408,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1316,Z5474,Z1316,Z1316⟩,⟨Z2235,Z6482,Z2235,Z2235⟩,(R Z3023 u60 60)⟩,⟨⟨Z459,(R (R Z4728 u60 60) u127 127),Z459,Z459⟩,⟨(R u93 Z1485 93),Z5668,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),Z6831,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3393⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4987 u12 12) u76 76),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u34 Z1723 34),(R (R Z5861 u60 60) u127 127),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7116,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3671⟩,⟨⟨Z1120,(R (R (R Z5054 u12 12) u60 60) u76 76),Z1120,Z1120⟩,⟨Z2000,Z6134,Z2000,Z2000⟩,⟨Z2807,Z7579,Z2807,Z2807⟩,(R (R Z4104 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4174,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1180,(R Z5162 u60 60),Z1180,Z1180⟩,⟨Z2068,Z6238,Z2068,Z2068⟩,⟨Z2870,Z7772,Z2870,Z2870⟩⟩,⟨⟨Z290,Z4520,Z290,Z290⟩,⟨Z1359,Z5521,Z1359,Z1359⟩,⟨Z2279,Z6602,Z2279,Z2279⟩,(R u116 Z3093 116)⟩,⟨⟨Z551,(R (R Z4924 u12 12) u76 76),Z551,Z551⟩,⟨(R u29 Z1506 29),Z5738,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2457 u16 16),Z6909,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3489⟩,⟨⟨(R Z960 u20 20),(R (R (R Z5009 u12 12) u60 60) u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u34 Z1822 34),Z5986,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u116 (R u84 Z2674 84) 116),Z7234,(R u116 (R u84 Z2674 84) 116),(R u116 (R u84 Z2674 84) 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4314,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1210,Z5253,Z1210,Z1210⟩,⟨(R u34 Z2150 34),Z6360,(R u34 Z2150 34),(R u34 Z2150 34)⟩,Z2942⟩,⟨⟨Z340,(R Z4588 u127 127),Z340,Z340⟩,⟨Z1409,(R Z5562 u103 103),Z1409,Z1409⟩,⟨(R u109 Z2317 109),Z6724,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z671,(R (R (R Z4958 u12 12) u76 76) u103 103),Z671,Z671⟩,⟨(R u29 Z1554 29),(R Z5791 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),Z6984,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3540⟩,⟨⟨(R u84 Z1029 84),(R (R (R Z5026 u12 12) u60 60) u76 76),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1871,Z6035,Z1871,Z1871⟩,⟨Z2754,Z7334,Z2754,Z2754⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4364,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1251 u72 72),(R (R Z5311 u60 60) u127 127),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2209,Z6430,Z2209,Z2209⟩,Z2990⟩,⟨⟨(R u8 Z369 8),(R Z4698 u60 60),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1452,(R Z5607 u127 127),Z1452,Z1452⟩,⟨(R u45 Z2336 45),Z6806,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3320⟩,⟨⟨Z750,(R (R Z4974 u12 12) u76 76),Z750,Z750⟩,⟨Z1606,(R (R Z5835 u60 60) u103 103),Z1606,Z1606⟩,⟨(R u49 (R u34 Z2532 34) 49),Z7084,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩,Z3618⟩,⟨⟨Z1095,(R (R Z5042 u12 12) u76 76),Z1095,Z1095⟩,⟨(R Z1971 u98 98),Z6082,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2780,Z7509,Z2780,Z2780⟩,(R (R Z4074 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4418 u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1324,Z5492,Z1324,Z1324⟩,⟨Z2239,Z6502,Z2239,Z2239⟩,Z3033⟩,⟨⟨Z491,(R (R Z4906 u12 12) u76 76),Z491,Z491⟩,⟨(R u93 Z1489 93),(R Z5682 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z6852,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3401⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4991 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R Z5867 u60 60) u127 127),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2612 113),Z7137,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3679⟩,⟨⟨Z1142,Z5068,Z1142,Z1142⟩,⟨Z2032,Z6142,Z2032,Z2032⟩,⟨(R Z2835 u127 127),Z7603,(R Z2835 u127 127),(R Z2835 u127 127)⟩,(R (R (R Z4112 u12 12) u60 60) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4122,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1147,Z5108,Z1147,Z1147⟩,⟨(R u8 Z2039 8),Z6180,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2840,Z7653,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z227 65),Z4462,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1333,Z5501,Z1333,Z1333⟩,⟨Z2244,Z6524,Z2244,Z2244⟩,(R Z3047 u127 127)⟩,⟨⟨(R Z508 u76 76),(R (R Z4911 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1494 93),Z5700,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2394 45),Z6860,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3452⟩,⟨⟨(R Z906 u20 20),(R (R Z4998 u12 12) u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1788 u33 33),Z5958,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u116 Z2659 116),Z7185,(R u116 Z2659 116),(R u116 Z2659 116)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4186 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1195,(R Z5186 u127 127),Z1195,Z1195⟩,⟨(R (R Z2080 u72 72) u103 103),Z6260,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2882,Z7813,Z2882,Z2882⟩⟩,⟨⟨(R Z295 u72 72),(R Z4542 u60 60),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1370,Z5532,Z1370,Z1370⟩,⟨(R Z2294 u76 76),Z6624,(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z561 u76 76),(R (R Z4931 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1527 93),(R Z5747 u60 60),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2479 80),Z6946,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3498⟩,⟨⟨Z979,(R (R Z5015 u12 12) u76 76),Z979,Z979⟩,⟨(R u34 Z1831 34),Z6000,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2713 113),Z7267,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4334,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1223 u20 20),(R Z5288 u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2178,Z6392,Z2178,Z2178⟩,Z2973⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4608,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1414,(R Z5569 u60 60),Z1414,Z1414⟩,⟨(R u109 Z2322 109),Z6744,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 Z3267 64)⟩,⟨⟨Z696,(R (R (R Z4963 u12 12) u60 60) u76 76),Z696,Z696⟩,⟨(R u29 Z1565 29),(R Z5804 u60 60),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),Z7028,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3575⟩,⟨⟨(R u116 (R u84 Z1034 84) 116),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u116 (R u84 Z1034 84) 116),(R u116 (R u84 Z1034 84) 116)⟩,⟨Z1924,Z6050,Z1924,Z1924⟩,⟨Z2768,Z7489,Z2768,Z2768⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4388,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),Z5434,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2224,Z6458,Z2224,Z2224⟩,Z2996⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4712 u60 60),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u29 Z1471 29),(R Z5635 u60 60),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2357 109),Z6821,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3339⟩,⟨⟨(R u80 Z806 80),(R (R Z4980 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1644 80),(R (R Z5851 u60 60) u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2555 113),Z7096,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3641⟩,⟨⟨Z1107,(R (R Z5047 u12 12) u76 76),Z1107,Z1107⟩,⟨(R Z1976 u98 98),Z6094,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2785,Z7539,Z2785,Z2785⟩,(R (R Z4086 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4136,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1158,(R Z5126 u127 127),Z1158,Z1158⟩,⟨(R u8 Z2045 8),Z6190,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u64 Z2849 64),Z7669,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z244,Z4492,Z244,Z244⟩,⟨Z1347,(R Z5505 u127 127),Z1347,Z1347⟩,⟨(R (R Z2266 u12 12) u60 60),Z6572,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R Z3051 u127 127)⟩,⟨⟨Z512,(R (R Z4916 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1498 93),(R Z5709 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2398 45),Z6890,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3458⟩,⟨⟨(R u84 Z923 84),(R (R Z5002 u12 12) u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1813 u103 103),Z5974,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u116 (R u84 Z2664 84) 116),Z7207,(R u116 (R u84 Z2664 84) 116),(R u116 (R u84 Z2664 84) 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4216,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1199,Z5229,Z1199,Z1199⟩,⟨(R u109 Z2110 109),Z6280,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z299 u72 72),(R Z4552 u127 127),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1383,Z5545,Z1383,Z1383⟩,⟨(R u45 Z2303 45),Z6682,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3158⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4935 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),(R Z5766 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2494 49),Z6954,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3506⟩,⟨⟨(R u84 Z1018 84),(R (R Z5019 u12 12) u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u116 Z1852 116),Z6014,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2731,Z7312,Z2731,Z2731⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4350,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1232 84),(R Z5295 u60 60),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2186 u98 98),Z6406,(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z2982⟩,⟨⟨(R u8 Z356 8),(R Z4618 u127 127),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z5580 u127 127),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2328 109),Z6757,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 Z3274 64)⟩,⟨⟨Z715,(R (R Z4967 u12 12) u76 76),Z715,Z715⟩,⟨(R u29 Z1569 29),(R Z5821 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),Z7054,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3589⟩,⟨⟨(R u29 Z1044 29),(R (R (R (R Z5035 u12 12) u76 76) u103 103) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u34 Z1943 34),Z6058,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2772,Z7499,Z2772,Z2772⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4402,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1309,Z5458,Z1309,Z1309⟩,⟨Z2231,Z6474,Z2231,Z2231⟩,Z3018⟩,⟨⟨(R u65 Z434 65),(R Z4722 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1477 29),(R Z5646 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),Z6826,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3359⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4984 u12 12) u76 76),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5856 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),Z7109,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3647⟩,⟨⟨Z1116,(R (R (R Z5051 u12 12) u60 60) u76 76),Z1116,Z1116⟩,⟨Z1996,Z6118,Z1996,Z1996⟩,⟨Z2796,Z7544,Z2796,Z2796⟩,(R (R Z4094 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4154,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1170,Z5158,Z1170,Z1170⟩,⟨(R u8 Z2050 8),Z6218,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2863 u52 52),Z7708,(R Z2863 u52 52),(R Z2863 u52 52)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4512 u127 127),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1356,(R Z5513 u103 103),Z1356,Z1356⟩,⟨Z2270,Z6586,Z2270,Z2270⟩,(R u116 Z3086 116)⟩,⟨⟨(R Z536 u12 12),(R (R (R Z4920 u12 12) u76 76) u127 127),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1502 29),(R Z5726 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6905,Z2435,Z2435⟩,Z3464⟩,⟨⟨Z936,(R (R Z5006 u12 12) u76 76),Z936,Z936⟩,⟨Z1818,Z5982,Z1818,Z1818⟩,⟨(R u116 Z2671 116),Z7225,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4246,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z1204 8),Z5233,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2133,Z6354,Z2133,Z2133⟩,(R u113 Z2933 113)⟩,⟨⟨(R u8 Z310 8),Z4576,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1406,Z5554,Z1406,Z1406⟩,⟨(R u109 Z2313 109),Z6719,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4955 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1535 93),(R Z5783 u60 60),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),Z6977,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3533⟩,⟨⟨(R u116 (R u84 Z1024 84) 116),(R (R Z5023 u12 12) u76 76),(R u116 (R u84 Z1024 84) 116),(R u116 (R u84 Z1024 84) 116)⟩,⟨(R u116 Z1863 116),Z6024,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2749,Z7323,Z2749,Z2749⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4358 u60 60),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1240 84),(R Z5304 u60 60),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2197,Z6418,Z2197,Z2197⟩,Z2986⟩,⟨⟨(R u8 Z363 8),(R (R Z4648 u103 103) u127 127),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1446,Z5593,Z1446,Z1446⟩,⟨(R u45 Z2332 45),Z6794,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u64 Z3284 64)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4971 u12 12) u76 76) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5829 u60 60) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),Z7060,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3614⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5039 u12 12) u60 60) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1960,Z6070,Z1960,Z1960⟩,⟨Z2776,Z7505,Z2776,Z2776⟩,(R (R Z4062 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4410 u60 60),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1321,Z5475,Z1321,Z1321⟩,⟨Z2236,Z6486,Z2236,Z2236⟩,(R Z3024 u60 60)⟩,⟨⟨Z478,(R Z4730 u127 127),Z478,Z478⟩,⟨(R u93 Z1486 93),(R Z5671 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),Z6848,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3395⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R (R Z4988 u12 12) u60 60) u76 76),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u34 Z1729 34),(R Z5863 u60 60),(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7119,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3672⟩,⟨⟨Z1121,(R (R (R (R Z5055 u12 12) u60 60) u76 76) u127 127),Z1121,Z1121⟩,⟨Z2001,Z6136,Z2001,Z2001⟩,⟨Z2817,Z7597,Z2817,Z2817⟩,(R (R Z4106 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4176,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1184,(R Z5170 u103 103),Z1184,Z1184⟩,⟨Z2070,Z6244,Z2070,Z2070⟩,⟨(R u116 Z2872 116),Z7773,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z291,(R Z4524 u103 103),Z291,Z291⟩,⟨Z1360,Z5526,Z1360,Z1360⟩,⟨Z2280,Z6610,Z2280,Z2280⟩,Z3094⟩,⟨⟨Z556,(R (R Z4926 u12 12) u76 76),Z556,Z556⟩,⟨(R u29 Z1507 29),Z5739,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2468 80),Z6910,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3491⟩,⟨⟨Z962,(R (R Z5010 u12 12) u76 76),Z962,Z962⟩,⟨Z1823,Z5988,Z1823,Z1823⟩,⟨(R u116 Z2675 116),Z7240,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4316,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1211 8),Z5279,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u34 Z2151 34),Z6372,(R u34 Z2151 34),(R u34 Z2151 34)⟩,Z2946⟩,⟨⟨Z343,(R Z4590 u103 103),Z343,Z343⟩,⟨Z1410,(R (R Z5563 u60 60) u103 103),Z1410,Z1410⟩,⟨(R u109 Z2318 109),Z6736,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3209⟩,⟨⟨(R Z692 u16 16),(R (R Z4959 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5793 u60 60) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),Z6987,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3542⟩,⟨⟨(R u116 (R u84 Z1030 84) 116),(R (R Z5027 u12 12) u76 76),(R u116 (R u84 Z1030 84) 116),(R u116 (R u84 Z1030 84) 116)⟩,⟨(R u45 Z1873 45),Z6036,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2757,Z7335,Z2757,Z2757⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4366 u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,Z5422,Z1254,Z1254⟩,⟨Z2210,Z6434,Z2210,Z2210⟩,Z2991⟩,⟨⟨(R u8 Z372 8),Z4702,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u84 Z1454 84),Z5613,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2337 45),Z6809,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3328⟩,⟨⟨(R u80 Z755 80),(R (R Z4975 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u64 Z1624 64),(R (R (R Z5836 u60 60) u103 103) u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7086,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3620⟩,⟨⟨Z1096,(R (R Z5043 u12 12) u76 76),Z1096,Z1096⟩,⟨(R Z1972 u98 98),Z6084,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2781,Z7510,Z2781,Z2781⟩,(R (R Z4078 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4420 u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1327,(R Z5496 u60 60),Z1327,Z1327⟩,⟨Z2240,Z6508,Z2240,Z2240⟩,Z3034⟩,⟨⟨Z502,(R (R Z4907 u12 12) u76 76),Z502,Z502⟩,⟨(R u93 Z1490 93),Z5694,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2384 45),Z6853,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3413⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4992 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5868 u127 127),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2613 113),Z7148,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3680⟩,⟨⟨Z1143,Z5093,Z1143,Z1143⟩,⟨Z2033,Z6150,Z2033,Z2033⟩,⟨(R Z2836 u103 103),Z7608,(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R (R Z4114 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4130,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1148,Z5110,Z1148,Z1148⟩,⟨(R u8 Z2040 8),Z6182,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2843,Z7656,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z232 65),(R Z4466 u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1335,(R Z5502 u127 127),Z1335,Z1335⟩,⟨Z2253,Z6526,Z2253,Z2253⟩,(R Z3048 u127 127)⟩,⟨⟨(R Z509 u76 76),(R (R Z4912 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1495 93),(R Z5701 u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),Z6884,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3454⟩,⟨⟨(R Z907 u20 20),(R (R (R Z4999 u12 12) u60 60) u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1789 u33 33),Z5962,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u116 Z2660 116),Z7186,(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3719⟩⟩,⟨⟨⟨Z35,(R Z4188 u127 127),Z35,Z35⟩,⟨Z1196,(R Z5190 u60 60),Z1196,Z1196⟩,⟨(R (R Z2081 u72 72) u103 103),Z6262,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R u116 Z2885 116)⟩,⟨⟨(R Z296 u72 72),(R Z4544 u60 60),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1374,Z5538,Z1374,Z1374⟩,⟨(R u45 Z2297 45),Z6634,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z562 u76 76),(R (R Z4932 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1528 93),(R Z5750 u60 60),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u128 128),Z6947,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3500⟩,⟨⟨Z980,(R (R Z5016 u12 12) u76 76),Z980,Z980⟩,⟨(R u34 Z1833 34),Z6002,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u113 Z2714 113),Z7269,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3816⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4336,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u84 Z1228 84),(R (R Z5289 u60 60) u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2183 u98 98),Z6396,(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z2975⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4610 u60 60),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5576 u127 127),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2323 109),Z6752,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 Z3268 64)⟩,⟨⟨(R u80 Z708 80),(R (R Z4964 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1566 29),(R Z5806 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),Z7039,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3581⟩,⟨⟨(R u116 (R u84 Z1035 84) 116),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u116 (R u84 Z1035 84) 116),(R u116 (R u84 Z1035 84) 116)⟩,⟨(R u34 Z1936 34),Z6054,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2769,Z7492,Z2769,Z2769⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4390 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),Z5436,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2225,Z6460,Z2225,Z2225⟩,Z2997⟩,⟨⟨Z406,Z4714,Z406,Z406⟩,⟨(R u29 Z1472 29),(R Z5637 u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2358 109),Z6822,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3351⟩,⟨⟨(R u80 Z807 80),(R (R Z4981 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1646 80),(R Z5852 u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2586 49),Z7098,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3642⟩,⟨⟨Z1108,(R (R (R Z5048 u12 12) u60 60) u76 76),Z1108,Z1108⟩,⟨Z1983,Z6102,Z1983,Z1983⟩,⟨Z2786,Z7541,Z2786,Z2786⟩,(R (R Z4088 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4138,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1161,Z5142,Z1161,Z1161⟩,⟨(R u8 Z2046 8),Z6192,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2850,Z7671,Z2850,Z2850⟩⟩,⟨⟨Z247,Z4500,Z247,Z247⟩,⟨Z1349,(R Z5506 u60 60),Z1349,Z1349⟩,⟨(R (R Z2267 u12 12) u60 60),Z6574,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,(R u116 Z3080 116)⟩,⟨⟨Z524,(R (R Z4917 u12 12) u76 76),Z524,Z524⟩,⟨(R u93 Z1499 93),Z5711,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),Z6893,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3460⟩,⟨⟨Z926,(R (R Z5003 u12 12) u76 76),Z926,Z926⟩,⟨(R Z1814 u103 103),Z5978,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u116 Z2665 116),Z7218,(R u116 Z2665 116),(R u116 Z2665 116)⟩,Z3732⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4236,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1200,Z5230,Z1200,Z1200⟩,⟨(R u109 Z2115 109),Z6288,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z300,Z4556,Z300,Z300⟩,⟨Z1388,Z5547,Z1388,Z1388⟩,⟨(R u45 Z2304 45),Z6696,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4936 u12 12) u76 76) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),(R (R Z5767 u103 103) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2496 49),Z6956,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3527⟩,⟨⟨(R u116 (R u84 Z1019 84) 116),(R (R (R Z5020 u12 12) u76 76) u127 127),(R u116 (R u84 Z1019 84) 116),(R u116 (R u84 Z1019 84) 116)⟩,⟨Z1853,Z6016,Z1853,Z1853⟩,⟨Z2734,Z7317,Z2734,Z2734⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4352,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1234 84),Z5299,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R Z2187 u98 98),Z6408,(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z2983⟩,⟨⟨(R u8 Z357 8),(R Z4620 u127 127),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1440,(R Z5581 u60 60),Z1440,Z1440⟩,⟨Z2329,Z6766,Z2329,Z2329⟩,(R u64 Z3278 64)⟩,⟨⟨Z722,(R (R Z4968 u12 12) u76 76),Z722,Z722⟩,⟨(R u93 Z1580 93),(R (R Z5825 u60 60) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),Z7056,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3594⟩,⟨⟨(R u93 Z1070 93),(R (R Z5036 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1948,Z6060,Z1948,Z1948⟩,⟨Z2773,Z7501,Z2773,Z2773⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4404,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1310,Z5460,Z1310,Z1310⟩,⟨Z2232,Z6476,Z2232,Z2232⟩,(R Z3021 u60 60)⟩,⟨⟨(R u65 Z447 65),(R Z4724 u60 60),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1483 29),(R Z5660 u60 60),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2362 109),Z6827,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3382⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4985 u12 12) u76 76),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5859 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),Z7110,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3649⟩,⟨⟨Z1118,(R (R Z5052 u12 12) u76 76),Z1118,Z1118⟩,⟨Z1998,Z6122,Z1998,Z1998⟩,⟨Z2797,Z7569,Z2797,Z2797⟩,(R (R Z4098 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1172,Z5159,Z1172,Z1172⟩,⟨Z2051,Z6224,Z2051,Z2051⟩,⟨(R u116 Z2867 116),Z7769,(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨Z267,Z4516,Z267,Z267⟩,⟨Z1357,Z5516,Z1357,Z1357⟩,⟨Z2271,Z6588,Z2271,Z2271⟩,(R u116 Z3087 116)⟩,⟨⟨(R Z537 u12 12),(R (R Z4922 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1503 29),Z5732,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u64 Z2449 64),Z6906,(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3465⟩,⟨⟨(R Z957 u20 20),(R (R Z5007 u12 12) u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u34 Z1819 34),Z5983,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u116 (R u84 Z2672 84) 116),Z7229,(R u116 (R u84 Z2672 84) 116),(R u116 (R u84 Z2672 84) 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z4250 u127 127),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1205,(R Z5234 u127 127),Z1205,Z1205⟩,⟨Z2136,Z6356,Z2136,Z2136⟩,(R u113 Z2934 113)⟩,⟨⟨Z320,(R Z4580 u60 60),Z320,Z320⟩,⟨Z1407,(R Z5556 u60 60),Z1407,Z1407⟩,⟨(R u109 Z2314 109),Z6722,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4956 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1536 93),(R Z5786 u60 60),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2508 113),Z6979,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3534⟩,⟨⟨(R u116 (R u84 Z1025 84) 116),(R (R Z5024 u12 12) u76 76),(R u116 (R u84 Z1025 84) 116),(R u116 (R u84 Z1025 84) 116)⟩,⟨(R u116 Z1864 116),Z6030,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2750,Z7324,Z2750,Z2750⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4360 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1242,(R Z5306 u127 127),Z1242,Z1242⟩,⟨Z2198,Z6420,Z2198,Z2198⟩,Z2988⟩,⟨⟨(R u8 Z365 8),Z4694,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u84 Z1448 84),Z5604,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2333 45),Z6797,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3317⟩,⟨⟨(R Z747 u16 16),(R (R Z4972 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5833 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z7082,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩,Z3615⟩,⟨⟨(R u93 Z1083 93),(R (R Z5040 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1965,Z6072,Z1965,Z1965⟩,⟨Z2777,Z7507,Z2777,Z2777⟩,(R (R Z4066 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4414,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1322,(R Z5478 u60 60),Z1322,Z1322⟩,⟨Z2237,Z6488,Z2237,Z2237⟩,Z3028⟩,⟨⟨(R Z481 u12 12),(R Z4732 u127 127),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1487 93),Z5675,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2381,Z6849,Z2381,Z2381⟩,Z3397⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4989 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z5865 u127 127),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7120,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3675⟩,⟨⟨Z1134,(R (R (R Z5056 u12 12) u76 76) u127 127),Z1134,Z1134⟩,⟨Z2002,Z6138,Z2002,Z2002⟩,⟨Z2820,Z7598,Z2820,Z2820⟩,(R (R Z4108 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4178 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1190,Z5173,Z1190,Z1190⟩,⟨Z2073,Z6246,Z2073,Z2073⟩,⟨(R u116 Z2873 116),Z7774,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z292,Z4534,Z292,Z292⟩,⟨Z1362,Z5527,Z1362,Z1362⟩,⟨Z2285,Z6614,Z2285,Z2285⟩,(R u116 Z3098 116)⟩,⟨⟨Z557,(R (R Z4927 u12 12) u76 76),Z557,Z557⟩,⟨(R u29 Z1508 29),(R Z5740 u60 60),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2470 80),Z6912,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3493⟩,⟨⟨(R u84 Z967 84),(R (R (R Z5011 u12 12) u76 76) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1825,Z5994,Z1825,Z1825⟩,⟨Z2681,Z7257,Z2681,Z2681⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4318,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u8 Z1215 8),(R Z5282 u60 60),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u34 Z2156 34),Z6382,(R u34 Z2156 34),(R u34 Z2156 34)⟩,Z2965⟩,⟨⟨(R Z347 u72 72),Z4602,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1411,(R Z5564 u103 103),Z1411,Z1411⟩,⟨(R u109 Z2319 109),Z6737,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 Z3216 64)⟩,⟨⟨(R Z693 u16 16),(R (R Z4960 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1556 29),Z5797,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),Z7001,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3543⟩,⟨⟨(R u116 (R u84 Z1031 84) 116),(R (R (R Z5028 u12 12) u76 76) u127 127),(R u116 (R u84 Z1031 84) 116),(R u116 (R u84 Z1031 84) 116)⟩,⟨(R u109 Z1905 109),Z6038,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2762,Z7336,Z2762,Z2762⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4368 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1255 29),Z5424,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2212,Z6444,Z2212,Z2212⟩,Z2993⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4706 u127 127),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u84 Z1457 84),Z5620,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2338 45),Z6810,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3333⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4976 u12 12) u60 60) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1627 u16 16),(R Z5844 u60 60),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7087,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3632⟩,⟨⟨Z1099,(R (R (R Z5044 u12 12) u60 60) u76 76),Z1099,Z1099⟩,⟨(R Z1973 u98 98),Z6086,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2782,Z7514,Z2782,Z2782⟩,(R (R Z4080 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4422,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1328,(R Z5498 u127 127),Z1328,Z1328⟩,⟨Z2241,Z6514,Z2241,Z2241⟩,Z3035⟩,⟨⟨Z504,(R (R Z4908 u12 12) u76 76),Z504,Z504⟩,⟨(R u93 Z1491 93),(R Z5697 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2385 45),Z6856,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3422⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,(R Z5869 u60 60),Z1765,Z1765⟩,⟨(R u113 Z2614 113),Z7154,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3684⟩,⟨⟨Z1144,Z5096,Z1144,Z1144⟩,⟨(R u8 Z2034 8),Z6154,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7634,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,(R (R Z4116 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4132,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1154,(R Z5112 u60 60),Z1154,Z1154⟩,⟨(R u8 Z2043 8),Z6184,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2844,Z7658,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z233 65),Z4472,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1336,(R Z5503 u60 60),Z1336,Z1336⟩,⟨(R Z2263 u60 60),Z6528,(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3049⟩,⟨⟨Z510,(R (R (R Z4913 u12 12) u76 76) u103 103),Z510,Z510⟩,⟨(R u93 Z1496 93),(R Z5705 u60 60),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2396 45),Z6887,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3455⟩,⟨⟨(R u84 Z920 84),(R (R Z5000 u12 12) u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1791 u33 33),Z5966,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u116 (R u84 Z2661 84) 116),Z7202,(R u116 (R u84 Z2661 84) 116),(R u116 (R u84 Z2661 84) 116)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4194,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1197,(R (R Z5191 u60 60) u127 127),Z1197,Z1197⟩,⟨Z2083,Z6268,Z2083,Z2083⟩,(R Z2890 u128 128)⟩,⟨⟨(R Z297 u72 72),Z4546,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1375,(R Z5539 u60 60),Z1375,Z1375⟩,⟨(R u45 Z2299 45),Z6674,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z563 u76 76),(R (R Z4933 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1529 93),(R (R Z5751 u60 60) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2490 49),Z6950,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3503⟩,⟨⟨Z988,(R (R Z5017 u12 12) u76 76),Z988,Z988⟩,⟨Z1849,Z6004,Z1849,Z1849⟩,⟨(R u113 Z2719 113),Z7307,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3823⟩⟩,⟨⟨⟨Z88,(R Z4338 u103 103),Z88,Z88⟩,⟨Z1229,(R Z5290 u103 103),Z1229,Z1229⟩,⟨(R Z2184 u98 98),Z6402,(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z2978⟩,⟨⟨(R Z352 u103 103),(R Z4612 u60 60),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5577,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2324 109),Z6755,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 Z3272 64)⟩,⟨⟨(R u80 Z709 80),(R (R (R Z4965 u12 12) u76 76) u127 127),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1567 29),Z5807,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),Z7045,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3582⟩,⟨⟨(R u84 Z1036 84),(R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u34 Z1937 34),Z6055,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2770,Z7493,Z2770,Z2770⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4392 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1304,Z5441,Z1304,Z1304⟩,⟨Z2229,Z6462,Z2229,Z2229⟩,Z2998⟩,⟨⟨(R u1 Z408 1),(R Z4718 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1473 29),Z5643,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),Z6824,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3352⟩,⟨⟨(R u80 Z813 80),(R (R Z4982 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1649 80),Z5853,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2587 49),Z7099,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3644⟩,⟨⟨Z1111,(R (R Z5049 u12 12) u76 76),Z1111,Z1111⟩,⟨Z1984,Z6106,Z1984,Z1984⟩,⟨Z2787,Z7542,Z2787,Z2787⟩,(R (R (R Z4090 u12 12) u76 76) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4148,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1167,Z5152,Z1167,Z1167⟩,⟨(R u8 Z2048 8),Z6202,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u64 Z2855 64),Z7697,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4504 u60 60),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1354,(R (R Z5507 u60 60) u127 127),Z1354,Z1354⟩,⟨(R (R Z2268 u12 12) u60 60),Z6576,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3081⟩,⟨⟨Z531,(R (R (R Z4918 u12 12) u60 60) u76 76),Z531,Z531⟩,⟨Z1500,Z5713,Z1500,Z1500⟩,⟨(R u109 Z2412 109),Z6903,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3462⟩,⟨⟨Z927,(R (R (R Z5004 u12 12) u76 76) u103 103),Z927,Z927⟩,⟨Z1815,Z5980,Z1815,Z1815⟩,⟨(R u116 (R u84 Z2667 84) 116),Z7219,(R u116 (R u84 Z2667 84) 116),(R u116 (R u84 Z2667 84) 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4240,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1201,Z5231,Z1201,Z1201⟩,⟨(R u109 Z2121 109),Z6350,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u8 Z308 8),(R Z4560 u103 103),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1391,(R Z5550 u127 127),Z1391,Z1391⟩,⟨(R u45 Z2306 45),Z6713,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3183⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4952 u12 12) u76 76),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1533 93),Z5770,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6971,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,Z3528⟩,⟨⟨(R u84 Z1021 84),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u116 Z1854 116),Z6018,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2742,Z7318,Z2742,Z2742⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4354,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1236,(R Z5302 u127 127),Z1236,Z1236⟩,⟨(R Z2188 u98 98),Z6414,(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z2984⟩,⟨⟨(R u8 Z359 8),(R Z4636 u103 103),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1443,(R Z5584 u60 60),Z1443,Z1443⟩,⟨(R u45 Z2330 45),Z6767,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 Z3279 64)⟩,⟨⟨Z724,(R (R Z4969 u12 12) u76 76),Z724,Z724⟩,⟨(R u93 Z1581 93),(R (R Z5827 u103 103) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,Z7057,Z2522,Z2522⟩,Z3595⟩,⟨⟨(R u93 Z1076 93),(R (R Z5037 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1953,Z6066,Z1953,Z1953⟩,⟨Z2774,Z7503,Z2774,Z2774⟩,(R (R Z4050 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4406,Z141,Z141⟩,⟨Z1315,(R Z5461 u60 60),Z1315,Z1315⟩,⟨Z2233,Z6478,Z2233,Z2233⟩,(R Z3022 u60 60)⟩,⟨⟨Z455,(R (R Z4726 u60 60) u127 127),Z455,Z455⟩,⟨(R u93 Z1484 93),Z5666,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z6830,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3392⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4986 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5860 u60 60),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),Z7114,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3651⟩,⟨⟨Z1119,(R (R (R Z5053 u12 12) u76 76) u127 127),Z1119,Z1119⟩,⟨Z1999,Z6126,Z1999,Z1999⟩,⟨Z2803,Z7570,Z2803,Z2803⟩,(R (R Z4102 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4170,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1173,Z5160,Z1173,Z1173⟩,⟨Z2067,Z6228,Z2067,Z2067⟩,⟨Z2869,Z7771,Z2869,Z2869⟩⟩,⟨⟨Z282,Z4518,Z282,Z282⟩,⟨Z1358,(R Z5518 u60 60),Z1358,Z1358⟩,⟨Z2274,Z6596,Z2274,Z2274⟩,(R u116 Z3092 116)⟩,⟨⟨Z550,(R (R Z4923 u12 12) u76 76),Z550,Z550⟩,⟨(R u29 Z1505 29),(R Z5735 u60 60),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u64 Z2452 64),Z6908,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3488⟩,⟨⟨(R Z959 u20 20),(R (R Z5008 u12 12) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u34 Z1820 34),Z5984,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u116 (R u84 Z2673 84) 116),Z7230,(R u116 (R u84 Z2673 84) 116),(R u116 (R u84 Z2673 84) 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z4252 u127 127),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u8 Z1209 8),(R Z5244 u60 60),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u34 Z2138 34),Z6358,(R u34 Z2138 34),(R u34 Z2138 34)⟩,(R u113 Z2939 113)⟩,⟨⟨Z326,Z4584,Z326,Z326⟩,⟨Z1408,(R Z5561 u103 103),Z1408,Z1408⟩,⟨(R u109 Z2315 109),Z6723,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4957 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,(R (R Z5787 u60 60) u127 127),Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z6980,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3536⟩,⟨⟨(R u116 (R u84 Z1028 84) 116),(R (R Z5025 u12 12) u76 76),(R u116 (R u84 Z1028 84) 116),(R u116 (R u84 Z1028 84) 116)⟩,⟨(R Z1866 u98 98),Z6034,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2753,Z7332,Z2753,Z2753⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4362,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1245 84),(R Z5310 u60 60),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2199,Z6424,Z2199,Z2199⟩,Z2989⟩,⟨⟨(R u8 Z366 8),Z4696,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u84 Z1450 84),Z5606,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2334 45),Z6798,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3319⟩,⟨⟨(R Z748 u16 16),(R (R Z4973 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5834 u103 103) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),Z7083,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3617⟩,⟨⟨Z1091,(R (R (R Z5041 u12 12) u76 76) u127 127),Z1091,Z1091⟩,⟨Z1966,Z6074,Z1966,Z1966⟩,⟨Z2778,Z7508,Z2778,Z2778⟩,(R (R Z4070 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4416,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1323,(R Z5491 u60 60),Z1323,Z1323⟩,⟨Z2238,Z6500,Z2238,Z2238⟩,Z3029⟩,⟨⟨(R Z483 u12 12),(R (R Z4904 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1488 93),(R Z5681 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,Z6851,Z2382,Z2382⟩,Z3399⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4990 u12 12) u76 76) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z5866 u60 60),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7124,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3677⟩,⟨⟨Z1140,Z5067,Z1140,Z1140⟩,⟨Z2030,Z6140,Z2030,Z2030⟩,⟨(R (R Z2834 u103 103) u127 127),Z7601,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,(R (R (R Z4110 u12 12) u60 60) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4182,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1191,(R Z5184 u60 60),Z1191,Z1191⟩,⟨(R (R Z2078 u72 72) u103 103),Z6250,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u116 Z2878 116),Z7799,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z293,Z4538,Z293,Z293⟩,⟨Z1368,(R Z5529 u60 60),Z1368,Z1368⟩,⟨(R Z2291 u76 76),Z6616,(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z559 u76 76),(R (R Z4928 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1509 29),(R Z5742 u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2474 80),Z6913,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3495⟩,⟨⟨(R u84 Z969 84),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1827,Z5996,Z1827,Z1827⟩,⟨(R u49 Z2682 49),Z7258,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4326,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1217 8),(R Z5286 u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2159,Z6384,Z2159,Z2159⟩,(R Z2967 u60 60)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4604,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1412,(R (R Z5565 u103 103) u127 127),Z1412,Z1412⟩,⟨(R u109 Z2320 109),Z6739,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3237⟩,⟨⟨(R Z694 u16 16),(R (R Z4961 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1557 29),(R Z5799 u60 60),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),Z7011,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3547⟩,⟨⟨(R u84 Z1032 84),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u109 Z1906 109),Z6046,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2763,Z7341,Z2763,Z2763⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4384,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1281 93),Z5426,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2219,Z6450,Z2219,Z2219⟩,Z2994⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4708 u127 127),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R Z1462 u76 76),(R Z5630 u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2339 45),Z6818,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3335⟩,⟨⟨(R u80 Z759 80),(R (R Z4977 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u80 Z1638 80),(R Z5846 u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7091,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3633⟩,⟨⟨Z1101,(R (R Z5045 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1974,Z6088,Z1974,Z1974⟩,⟨Z2783,Z7531,Z2783,Z2783⟩,(R (R Z4082 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4450,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,Z5499,Z1330,Z1330⟩,⟨Z2242,Z6520,Z2242,Z2242⟩,Z3041⟩,⟨⟨(R Z506 u76 76),(R (R Z4909 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1492 93),Z5698,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2386 45),Z6858,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3427⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4996 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,(R (R Z5872 u60 60) u127 127),Z1770,Z1770⟩,⟨(R u113 Z2615 113),Z7174,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3688⟩,⟨⟨Z1145,Z5100,Z1145,Z1145⟩,⟨(R u8 Z2037 8),Z6156,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7635,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,(R (R (R Z4118 u12 12) u76 76) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23577 ok23577)
