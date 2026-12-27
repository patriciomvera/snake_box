import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s26253 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033983072) (lf 57349) (lf 57349)) (node (lf 101716168335497) (lf 8265060179407863906358) (lf 101716168335497) (lf 101716168335497)) (lf 130305886871693) (lf 16175194287)) (node (node (lf 9740061023700435124228) (lf 9371900831738748370960) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12282388627) (lf 8560172030501967134728) (lf 12282388627) (lf 12282388627)) (lf 103367511432038939215151126) (lf 1112522164304265398)) (node (node (lf 79724190736521) (lf 116560447045686) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023593) (lf 118758396592166) (lf 66524816023593) (lf 66524816023593)) (lf 1843423) (lf 3162391)) (node (node (lf 1843345) (lf 9371864810638310735902) (lf 1843345) (lf 1843345)) (node (lf 8412670172896167502018) (lf 1153056759033544792) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577781959) (lf 3408225))) (node (node (node (lf 1335435) (lf 1008911880586788928) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 8855446071655795523656) (lf 11745468587) (lf 11745468587)) (lf 16040681615) (lf 141303419363565)) (node (node (lf 13624270987) (lf 94569274638376) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573461) (lf 81373390077966) (lf 134702322573461) (lf 134702322573461)) (lf 8191327264458147414166) (lf 1007731)) (node (node (lf 46732801122309) (lf 117661166649416) (lf 46732801122309) (lf 46732801122309)) (node (lf 516123) (lf 130854232637496) (lf 516123) (lf 516123)) (lf 17248821465) (lf 3326247)) (node (node (lf 95119098552453) (lf 7896026211044618059816) (lf 95119098552453) (lf 95119098552453)) (lf 15503777927) (lf 128108474212521) (lf 3408241))) (node (node (node (lf 11074117765) (lf 1144037463741677664) (lf 11074117765) (lf 11074117765)) (node (lf 11068532865973856010252) (lf 1144037459111116896) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 1080987069563076752) (lf 1108019665060905138)) (node (node (lf 11611021453) (lf 105564659515436) (lf 11611021453) (lf 11611021453)) (node (lf 65424633258007) (lf 134150351650836) (lf 65424633258007) (lf 65424633258007)) (lf 123709622509781) (lf 140754603131102)) (node (node (lf 10256777044238822162438) (lf 123159664394326) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228243487) (lf 135254426697816) (lf 4228243487) (lf 4228243487)) (lf 8929278100447367282850) (lf 3391803)) (node (node (lf 88859811120682653817520134) (lf 8264952087519248678956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 15638012103) (lf 62129722662989) (lf 3408255))) (node (node (node (lf 4765048839) (lf 6420178585559972954128) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 91268592222216) (lf 96218744414351) (lf 96218744414351)) (lf 119311307530437) (lf 69827109511283)) (node (node (lf 10671497359) (lf 123156980039726) (lf 10671497359) (lf 10671497359)) (node (lf 135801968320663) (lf 1153012775078117412) (lf 135801968320663) (lf 135801968320663)) (lf 104576584825608356753915930) (lf 3416479)) (node (node (lf 1220749) (lf 8264916051025648255006) (lf 1220749) (lf 1220749)) (node (lf 1614019) (lf 1153049060304551992) (lf 1614019) (lf 1614019)) (lf 15369543845) (lf 3342663)) (node (node (lf 8486322024707295297670) (lf 7896125293534955274286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12175328511995280900106) (lf 1957999) (lf 11677491246)))) (node (node (node (node (lf 548871) (lf 1597560) (lf 548871) (lf 548871)) (node (lf 128105521160329) (lf 8855446061760190873654) (lf 128105521160329) (lf 128105521160329)) (lf 130305886822541) (lf 17114718439)) (node (node (lf 110512261111943) (lf 95668115193886) (lf 110512261111943) (lf 110512261111943)) (node (lf 1482805) (lf 1153030365385375752) (lf 1482805) (lf 1482805)) (lf 122610110881991) (lf 66528440295513)) (node (node (lf 1187981) (lf 12214796342) (lf 1187981) (lf 1187981)) (node (lf 106115288703145) (lf 135251071254566) (lf 106115288703145) (lf 106115288703145)) (lf 14967038111) (lf 3408159)) (node (node (lf 319523) (lf 963857189729648670) (lf 319523) (lf 319523)) (lf 8412670172895966150788) (lf 1908841) (lf 3514795))) (node (node (node (lf 1089541) (lf 963882483530252364) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 963882478497087564) (lf 15772016811) (lf 15772016811)) (lf 1679561) (lf 141303419347177)) (node (node (lf 24740152582155) (lf 105564391079976) (lf 24740152582155) (lf 24740152582155)) (node (lf 134702322458773) (lf 101164599672846) (lf 134702322458773) (lf 134702322458773)) (lf 9076798001593970114710) (lf 2097396)) (node (node (lf 14295408787) (lf 139651399532616) (lf 14295408787) (lf 14295408787)) (node (lf 1466539) (lf 108864805060676) (lf 1466539) (lf 1466539)) (lf 942181) (lf 3457325)) (node (node (lf 99517413499013) (lf 7822320299542938452008) (lf 99517413499013) (lf 99517413499013)) (lf 57729259987013) (lf 8855486620552901755048) (lf 3309941))) (node (node (node (lf 13221798021) (lf 95667175669776) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 2097179) (lf 130303739076749) (lf 130303739076749)) (lf 14430150867) (lf 66528305913909)) (node (node (lf 112711552835717) (lf 117659287601196) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104703966975552176150) (lf 91269531746326) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 123159866687700) (lf 17249067233)) (node (node (lf 118208171532435) (lf 131956428636256) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187619047702584) (lf 17181769832) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047258149) (lf 3375425)) (node (node (lf 127005338443943) (lf 954857687056285740) (lf 127005338443943) (lf 127005338443943)) (lf 14564270277) (lf 132507057873069) (lf 3539327))) (node (node (node (lf 13355786375) (lf 7379454313390888255504) (lf 13355786375) (lf 13355786375)) (node (lf 96218677297294) (lf 107761266884616) (lf 96218677297294) (lf 96218677297294)) (lf 134704738771093) (lf 69826975031351)) (node (node (lf 11745222795) (lf 100067638165556) (lf 11745222795) (lf 11745222795)) (node (lf 1107986675685179542) (lf 118758262374436) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 14899888330) (lf 3547567)) (node (node (lf 10551960965571011592206) (lf 7895990176750040891422) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 8560181070686570725444) (lf 1613893) (lf 1613893)) (lf 7449927751) (lf 3490125)) (node (node (lf 57727112241189) (lf 1008901982096457774) (lf 57727112241189) (lf 57727112241189)) (lf 1925323) (lf 62129856897071) (lf 12214362166)))) (node (node (node (node (lf 1204357) (lf 1008913529518686238) (lf 1204357) (lf 1204357)) (node (lf 8560118005452542083208) (lf 9371846814931498893376) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1663119) (lf 9372026984762366017710)) (node (node (lf 900799099506311300) (lf 109961766567966) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 93091568025198314593337380) (lf 90169349013516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 119311441649815) (lf 66528306077753)) (node (node (lf 10134659219) (lf 116561118134336) (lf 10134659219) (lf 10134659219)) (node (lf 105565532881064) (lf 9076770953051996094502) (lf 105565532881064) (lf 105565532881064)) (lf 1843297) (lf 3178789)) (node (node (lf 1466531) (lf 9371954882630858309662) (lf 1466531) (lf 1466531)) (lf 98531217821732469624815622) (lf 66528037642281) (lf 3178857))) (node (node (node (lf 4630585349) (lf 1008922871206674499) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 1008922872817385556) (lf 24741897609229) (lf 24741897609229)) (lf 1843401) (lf 1153054011731837160)) (node (node (lf 9887652990688889487364) (lf 117659019165736) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1098977826827436180) (lf 127552879132686) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 66526426882133) (lf 14093884496544902529086)) (node (node (lf 14295670933) (lf 131955086458956) (lf 14295670933) (lf 14295670933)) (node (lf 4094074925) (lf 118760544075846) (lf 4094074925) (lf 4094074925)) (lf 1990885) (lf 3457327)) (node (node (lf 8412526040113757855906) (lf 7822338313941447966760) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 57729259986953) (lf 16040960235) (lf 3449251))) (node (node (node (lf 1543577607) (lf 109960827043856) (lf 1543577607) (lf 1543577607)) (node (lf 1062944631225090188) (lf 972885279906660420) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14430134419) (lf 16443662517)) (node (node (lf 17043571204107) (lf 139649520484396) (lf 17043571204107) (lf 17043571204107)) (node (lf 101717107957911) (lf 118757322850326) (lf 101717107957911) (lf 101717107957911)) (lf 761939) (lf 17248821441)) (node (node (lf 118209782210711) (lf 139654083887216) (lf 118209782210711) (lf 118209782210711)) (node (lf 175926223028280) (lf 135256305746036) (lf 175926223028280) (lf 175926223028280)) (lf 16443580645) (lf 3506497)) (node (node (lf 100617059360903) (lf 9371954890327439704108) (lf 100617059360903) (lf 100617059360903)) (lf 128106595131529) (lf 132507057823917) (lf 918841536031588368))) (node (node (node (lf 11208417415) (lf 6715398548333900709904) (lf 11208417415) (lf 11208417415)) (node (lf 1071952929991475342) (lf 130851011411976) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1098997070630109332) (lf 135805995245751)) (node (node (lf 11745353871) (lf 117659824472116) (lf 11745353871) (lf 11745353871)) (node (lf 31339772813353) (lf 134151425392676) (lf 31339772813353) (lf 31339772813353)) (lf 1826911) (lf 3326217)) (node (node (lf 10671546511) (lf 7896026205547059920926) (lf 10671546511) (lf 10671546511)) (node (lf 97926681079912863791333380) (lf 1153040265016705092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6912794663) (lf 3424599)) (node (node (lf 31338833158153) (lf 8264961099116549947444) (lf 31338833158153) (lf 31338833158153)) (lf 59928551661581) (lf 140203907735787) (lf 13423370312)))) (node (node (node (node (lf 1204359) (lf 1008913530458210348) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 8265105220901695832128) (lf 3154485291) (lf 3154485291)) (lf 1958111) (lf 202317723713644)) (node (node (lf 9597722763) (lf 123155906297886) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740181) (lf 17181016076) (lf 101716973740181) (lf 101716973740181)) (lf 135804116164759) (lf 13872496543863466033208)) (node (node (lf 14161207443) (lf 12885884992) (lf 14161207443) (lf 14161207443)) (node (lf 499739) (lf 108863999754296) (lf 499739) (lf 499739)) (lf 193520556818524) (lf 3211559)) (node (node (lf 55528894341157) (lf 7895981175048344272936) (lf 55528894341157) (lf 55528894341157)) (lf 13490512007) (lf 108807751456828358694338600) (lf 3359083))) (node (node (node (lf 10000343173) (lf 1008923977362178134) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865973856059428) (lf 9372026971011221946454) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1843345) (lf 16443662515)) (node (node (lf 13758472331) (lf 139649252048936) (lf 13758472331) (lf 13758472331)) (node (lf 65424767508519) (lf 7969822180245194080270) (lf 65424767508519) (lf 65424767508519)) (lf 53332287332425) (lf 141304358953199)) (node (node (lf 47830836371475) (lf 123159530176596) (lf 47830836371475) (lf 47830836371475)) (node (lf 8523358271) (lf 127557845188696) (lf 8523358271) (lf 8523358271)) (lf 1892547) (lf 3408183)) (node (node (lf 1368103) (lf 8855446054063609479208) (lf 1368103) (lf 1368103)) (lf 57730333745161) (lf 15772246187) (lf 3219847))) (node (node (node (lf 2617368583) (lf 123154966773776) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 7305586267904576503816) (lf 61026049777679) (lf 61026049777679)) (lf 48933972254741) (lf 16443416757)) (node (node (lf 25840603766799) (lf 109962840309806) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669463) (lf 9076770944255903072278) (lf 135802102669463) (lf 135802102669463)) (lf 778315) (lf 3219847)) (node (node (lf 963870386419851410) (lf 8264898036627138740254) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 565315) (lf 8560172056890246201400) (lf 565315) (lf 565315)) (lf 15906676933) (lf 3195205)) (node (node (lf 6715398561535624495238) (lf 8264961095818015064110) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 128107668906121) (lf 15906676909) (lf 13087522846))) (node (node (node (lf 1122313) (lf 7822320286348798918672) (lf 1122313) (lf 1122313)) (node (lf 7717953587) (lf 8560117987306438590472) (lf 7717953587) (lf 7717953587)) (lf 65426915254343) (lf 135805189939383)) (node (node (lf 1224988445433233416) (lf 139650057355316) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524279136297) (lf 1153022670682914852) (lf 66524279136297) (lf 66524279136297)) (lf 8523604055) (lf 3490065)) (node (node (lf 1302673) (lf 7822338308443889827870) (lf 1302673) (lf 1302673)) (node (lf 125908377215173) (lf 1153056757825585222) (lf 125908377215173) (lf 125908377215173)) (lf 15638257831) (lf 3391835)) (node (node (lf 10920940896786378440740) (lf 8855446060660679245876) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 12249124504285601103884) (lf 16175194343) (lf 14362001475))))) (node (node (node (node (node (lf 155653) (lf 16107044931) (lf 155653) (lf 155653)) (node (lf 128104447402121) (lf 8265105215404137693238) (lf 128104447402121) (lf 128104447402121)) (lf 15906480325) (lf 17114718443)) (node (node (lf 79791760605864921497911300) (lf 1080943083460100112) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16308953267) (lf 1153029265873731592) (lf 16308953267) (lf 16308953267)) (lf 119311441748167) (lf 1144050110474928310)) (node (node (lf 9731956877) (lf 117659958689846) (lf 9731956877) (lf 9731956877)) (node (lf 106115288719541) (lf 127554489745446) (lf 106115288719541) (lf 106115288719541)) (lf 17114603743) (lf 3211543)) (node (node (lf 1843393) (lf 9371900839435329765406) (lf 1843393) (lf 1843393)) (lf 7822338331541218279556) (lf 16577781927) (lf 3440993))) (node (node (node (lf 1597579) (lf 1008913531800387648) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 1008916275747618888) (lf 11611234443) (lf 11611234443)) (lf 14966907023) (lf 141303419363561)) (node (node (lf 13624500363) (lf 95668786282536) (lf 13624500363) (lf 13624500363)) (node (lf 101716973625493) (lf 82472901722126) (lf 101716973625493) (lf 101716973625493)) (lf 9076798002144061571222) (lf 1007723)) (node (node (lf 1243039680132456466) (lf 123158724870216) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1007679) (lf 134152767569976) (lf 1007679) (lf 1007679)) (lf 1843417) (lf 3457321)) (node (node (lf 125905692598437) (lf 8264961092519480180776) (lf 125905692598437) (lf 125905692598437)) (lf 8486466154191170060422) (lf 132506789159081) (lf 3457393))) (node (node (node (lf 13221601413) (lf 86871082516496) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 12348489755) (lf 95119232770189) (lf 95119232770189)) (lf 1728595) (lf 2007157)) (node (node (lf 13758505101) (lf 109962706092076) (lf 13758505101) (lf 13758505101)) (node (lf 65424633159703) (lf 135249863294996) (lf 65424633159703) (lf 65424633159703)) (lf 119311441764553) (lf 140754603065566)) (node (node (lf 10256777044239291965446) (lf 131955757547606) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8523341871) (lf 17181638744) (lf 8523341871) (lf 8523341871)) (lf 1876069) (lf 3506491)) (node (node (lf 88859811120685952352403462) (lf 7896026213243641315372) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 13490512009) (lf 62129722662957) (lf 3441023))) (node (node (node (lf 9597689991) (lf 8855148803294062952464) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 7305658325498614562824) (lf 131403384971431) (lf 131403384971431)) (lf 134704738771155) (lf 69827109511255)) (node (node (lf 11745239183) (lf 131953073193006) (lf 11745239183) (lf 11745239183)) (node (lf 828762948696850582) (lf 101166076067876) (lf 828762948696850582) (lf 828762948696850582)) (lf 1827027) (lf 3449251)) (node (node (lf 1212556) (lf 9371720695450234617886) (lf 1212556) (lf 1212556)) (node (lf 1630403) (lf 9076897063737167347768) (lf 1630403) (lf 1630403)) (lf 7986815079) (lf 3293515)) (node (node (lf 1384489) (lf 8265105211006091182126) (lf 1384489) (lf 1384489)) (lf 1679563) (lf 69826572574827) (lf 13087653934)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17046683715) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 828755251310133384) (lf 1008906380142968886) (lf 828755251310133384) (lf 828755251310133384)) (lf 1062962225558880396) (lf 140203773452463)) (node (node (lf 92918464454789) (lf 98966650126366) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339638464533) (lf 8560262102494514708488) (lf 31339638464533) (lf 31339638464533)) (lf 135804653084887) (lf 66528440295481)) (node (node (lf 1187977) (lf 139650191573046) (lf 1187977) (lf 1187977)) (node (lf 105565532897460) (lf 17181229094) (lf 105565532897460) (lf 105565532897460)) (lf 2089183) (lf 3440927)) (node (node (lf 1351843) (lf 9371909846634584522782) (lf 1351843) (lf 1351843)) (lf 12027736550504451858498) (lf 66528037642343) (lf 3539297))) (node (node (node (lf 872488965) (lf 1008918473160097859) (lf 872488965) (lf 872488965)) (node (lf 15771984011) (lf 9371909871923351961676) (lf 15771984011) (lf 15771984011)) (lf 1843405) (lf 16175177961)) (node (node (lf 42332338626571) (lf 109962437656616) (lf 42332338626571) (lf 42332338626571)) (node (lf 828761849185206420) (lf 107761669537806) (lf 828761849185206420) (lf 828761849185206420)) (lf 1777753) (lf 2097388)) (node (node (lf 117110136283283) (lf 116561923440716) (lf 117110136283283) (lf 117110136283283)) (node (lf 1458346) (lf 118760409858116) (lf 1458346) (lf 1458346)) (lf 106994141370981130044981282) (lf 3506477)) (node (node (lf 125906229502117) (lf 8265042157312772997160) (lf 125906229502117) (lf 125906229502117)) (lf 40136939708425) (lf 1080992019110232232) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 98965710602256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119165653132) (lf 140749836845083) (lf 95119165653132) (lf 95119165653132)) (lf 16309199059) (lf 13724918087124272185396)) (node (node (lf 13758734477) (lf 123156845821996) (lf 13758734477) (lf 13758734477)) (node (lf 93696104730989123407757334) (lf 7305658333195195957270) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 123159866687688) (lf 17249067201)) (node (node (lf 118209782145171) (lf 15033368672) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047702584) (lf 135255768875116) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315693605) (lf 3408193)) (node (node (lf 100616656707719) (lf 963864886311043116) (lf 100616656707719) (lf 100616656707719)) (lf 15638012101) (lf 15906726093) (lf 9664225296))) (node (node (node (lf 10134610055) (lf 7527028265980833103888) (lf 10134610055) (lf 10134610055)) (node (lf 130853629149350) (lf 108860778528776) (lf 130853629149350) (lf 130853629149350)) (lf 134704470204565) (lf 113038991888536552793096246)) (node (node (lf 96217938911367) (lf 105565196386356) (lf 96217938911367) (lf 96217938911367)) (node (lf 1107986125593821334) (lf 127554355527716) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6510321749) (lf 3383707)) (node (node (lf 10551960982613777399830) (lf 8264925058224903012382) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 1153030369411907652) (lf 46734412161093) (lf 46734412161093)) (lf 7449927719) (lf 3539277)) (node (node (lf 31338833174537) (lf 9371954891426951331886) (lf 31338833174537) (lf 31338833174537)) (lf 1663115) (lf 69826572574767) (lf 12885426211)))) (node (node (node (node (lf 1335429) (lf 1144021518340046878) (lf 1335429) (lf 1335429)) (node (lf 1044936279962468488) (lf 7822338327135587500096) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1827015) (lf 1974385)) (node (node (lf 7379454313395251101828) (lf 112160789856286) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 93091568025198314593337364) (lf 101164465455116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 135804250415255) (lf 66528305946681)) (node (node (lf 12013707411) (lf 117660629778496) (lf 12013707411) (lf 12013707411)) (node (lf 516157) (lf 1153040263003439142) (lf 516157) (lf 516157)) (lf 1585320401457348696) (lf 3195173)) (node (node (lf 1351717) (lf 1080950780041494558) (lf 1351717) (lf 1351717)) (lf 12027736550504384708614) (lf 62129453998121) (lf 3211625))) (node (node (node (lf 4630618117) (lf 1144030866671910996) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 9372026969911710318676) (lf 59926403964965) (lf 59926403964965)) (lf 1974473) (lf 7986913395)) (node (node (lf 9731940491) (lf 123156577386536) (lf 9731940491) (lf 9731940491)) (node (lf 1098979476296204436) (lf 134149948997646) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 53332287348809) (lf 14093884496544902398014)) (node (node (lf 117110136283269) (lf 13691191372) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592311) (lf 127556637229126) (lf 4362592311) (lf 4362592311)) (lf 1876163) (lf 3506479)) (node (node (lf 8412490009117514285188) (lf 7896125290236420390952) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 57730333745221) (lf 15906726091) (lf 3506553))) (node (node (node (lf 2617319431) (lf 112159850332176) (lf 2617319431) (lf 2617319431)) (node (lf 129753983254668) (lf 78074452492296) (lf 129753983254668) (lf 129753983254668)) (lf 8929188018558074372242) (lf 134706483601589)) (node (node (lf 25839664226315) (lf 98967723868206) (lf 25839664226315) (lf 25839664226315)) (node (lf 135802102669491) (lf 134150485868566) (lf 135802102669491) (lf 135802102669491)) (lf 761931) (lf 1157564758318907584)) (node (node (lf 118209782145159) (lf 17046683768) (lf 118209782145159) (lf 118209782145159)) (node (lf 175926223011896) (lf 17181868148) (lf 175926223011896) (lf 175926223011896)) (lf 15638241477) (lf 3522881)) (node (node (lf 127005875364007) (lf 7896017207143898185774) (lf 127005875364007) (lf 127005875364007)) (lf 15638143177) (lf 16175177933) (lf 1080971122617221136))) (node (node (node (lf 13355901063) (lf 9371729694952907980816) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 134149546344456) (lf 1466419) (lf 1466419)) (lf 1098995421161226388) (lf 140204310323415)) (node (node (lf 6420178585566483398790) (lf 123157382692916) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 66524279136309) (lf 135250937036836) (lf 66524279136309) (lf 66524279136309)) (lf 6510338135) (lf 3178765)) (node (node (lf 14966579351) (lf 8264961087021922041886) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115941660810297348) (lf 8560262136579375169606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040927463) (lf 3490135)) (node (node (lf 57728185999397) (lf 7896125296833490157620) (lf 57728185999397) (lf 57728185999397)) (lf 12249124504285601153092) (lf 16175194347) (lf 13690830915)))) (node (node (node (node (lf 1335431) (lf 918833285130903604) (lf 1335431) (lf 1335431)) (node (lf 3020251147) (lf 963875881427320896) (lf 3020251147) (lf 3020251147)) (lf 1826959) (lf 202317723713640)) (node (node (lf 11476770955) (lf 131951999451166) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025331) (lf 7969822179145682452492) (lf 134702591025331) (lf 134702591025331)) (lf 135804653068487) (lf 13872496543862660726840)) (node (node (lf 945853788350218387) (lf 139650862661696) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1007677) (lf 118759604551736) (lf 1007677) (lf 1007677)) (lf 193520556818520) (lf 3227943)) (node (node (lf 88255274378863047984037892) (lf 8264925063722461151272) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 127008023060679) (lf 132506789404841) (lf 3162479))) (node (node (node (lf 11074084997) (lf 1080981571400237142) (lf 11074084997) (lf 11074084997)) (node (lf 11068532857727317475340) (lf 1144031961552978006) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1974417) (lf 16577880275)) (node (node (lf 112711552835723) (lf 95669054717996) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424767508503) (lf 1153022669206519822) (lf 65424767508503) (lf 65424767508503)) (lf 66526963769429) (lf 141304358953183)) (node (node (lf 47832446984211) (lf 131955623329876) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228309039) (lf 129756868477016) (lf 4228309039) (lf 4228309039)) (lf 1990891) (lf 3424567)) (node (node (lf 30239724216359) (lf 1008898683561574440) (lf 30239724216359) (lf 30239724216359)) (lf 13490512069) (lf 1071986469458493610) (lf 3416479))) (node (node (node (lf 4764852231) (lf 131951059927056) (lf 4764852231) (lf 4764852231)) (node (lf 11142112669538808283150) (lf 90169080578056) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 102762974726248130400632900) (lf 134705544077493)) (node (node (lf 25840603750411) (lf 112161863598126) (lf 25840603750411) (lf 25840603750411)) (node (lf 100617327796375) (lf 1153040261929697302) (lf 100617327796375) (lf 100617327796375)) (lf 1007711) (lf 3293443)) (node (node (lf 963870385950048390) (lf 8855193846986918133790) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 581699) (lf 7969885253729721565240) (lf 581699) (lf 581699)) (lf 15906676901) (lf 3342661)) (node (node (lf 8486322024707362447522) (lf 9371765740242601426990) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 8560262138234951729288) (lf 130307497500845) (lf 11274838056))) (node (node (node (lf 22541129293831) (lf 7822338300747308433424) (lf 22541129293831) (lf 22541129293831)) (node (lf 12282405043) (lf 1153022668803866632) (lf 12282405043) (lf 12282405043)) (lf 65426915254295) (lf 1144050111280365782)) (node (node (lf 149534722342924) (lf 105565330604086) (lf 149534722342924) (lf 149534722342924)) (node (lf 35737953542185) (lf 1153049058962374692) (lf 35737953542185) (lf 35737953542185)) (lf 6376054815) (lf 3522833)) (node (node (lf 1581215) (lf 7896125284738862252062) (lf 1581215) (lf 1581215)) (node (lf 117111478853765) (lf 9076843038133824847960) (lf 117111478853765) (lf 117111478853765)) (lf 16577847527) (lf 3440987)) (node (node (lf 10920940896786378424328) (lf 1008905280631341108) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 15906480331) (lf 132507192058031) (lf 14362894422))))) (node (node (node (node (node (lf 155655) (lf 16107724912) (lf 155655) (lf 155655)) (node (lf 101716168319113) (lf 963870383869182006) (lf 101716168319113) (lf 101716168319113)) (lf 13758931085) (lf 140203773485231)) (node (node (lf 9740205152082650513412) (lf 92369580261406) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308920467) (lf 7969885227341442498568) (lf 16308920467) (lf 16308920467)) (lf 135804250415315) (lf 66528440393833)) (node (node (lf 9731956873) (lf 123157516910646) (lf 9731956873) (lf 9731956873)) (node (lf 101717107974313) (lf 130853024677926) (lf 101717107974313) (lf 101717107974313)) (lf 1827031) (lf 3277079)) (node (node (lf 123158188507280) (lf 8265105202209998159902) (lf 123158188507280) (lf 123158188507280)) (lf 8412634141899923931268) (lf 15503777959) (lf 3473761))) (node (node (node (lf 1597587) (lf 954875276826345539) (lf 1597587) (lf 1597587)) (node (lf 15772000427) (lf 954875279242330188) (lf 15772000427) (lf 15772000427)) (lf 16040648847) (lf 16175194345)) (node (node (lf 909820592747806859) (lf 98967321215016) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702591025317) (lf 90169483231246) (lf 134702591025317) (lf 134702591025317)) (lf 9076770979996205891734) (lf 17248985325)) (node (node (lf 1243039680132456452) (lf 131954818023496) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 417835) (lf 135252279214136) (lf 417835) (lf 417835)) (lf 17248821465) (lf 3375405)) (node (node (lf 99517145063557) (lf 819747499211669544) (lf 99517145063557) (lf 99517145063557)) (lf 1646665) (lf 1080992019110461640) (lf 3482023))) (node (node (node (lf 11074183301) (lf 92368640737296) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 12349038648) (lf 130303739125925) (lf 130303739125925)) (lf 5839167571) (lf 66528306159701)) (node (node (lf 11610988677) (lf 112161729380396) (lf 11610988677) (lf 11610988677)) (node (lf 93696104730989123407855654) (lf 17181081620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 123709622509769) (lf 140204243271902)) (node (node (lf 84023517546408279781031942) (lf 14362280022) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8523341855) (lf 130857453863016) (lf 8523341855) (lf 8523341855)) (lf 7852597349) (lf 3522875)) (node (node (lf 100617059377319) (lf 8264961094718503436332) (lf 100617059377319) (lf 100617059377319)) (lf 119310502125705) (lf 62129722466349) (lf 3473791))) (node (node (node (lf 10134560903) (lf 9371657637358869921808) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 1153012773199069192) (lf 131403384971407) (lf 131403384971407)) (lf 134704470319253) (lf 69827109511223)) (node (node (lf 96217938911371) (lf 11677925422) (lf 96217938911371) (lf 96217938911371)) (node (lf 1107986675685277862) (lf 107763145932836) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1827019) (lf 3482023)) (node (node (lf 1302559) (lf 7379481342685233922078) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 1153056756886061112) (lf 1663171) (lf 1663171)) (lf 7047274567) (lf 3375437)) (node (node (lf 31338833174565) (lf 9371909855430677545006) (lf 31338833174565) (lf 31338833174565)) (lf 15772262603) (lf 62129856929839) (lf 12080021539)))) (node (node (node (node (lf 1106053) (lf 17047249022) (lf 1106053) (lf 1106053)) (node (lf 1044936279962468516) (lf 9371954895824997842998) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1663175) (lf 16040911023)) (node (node (lf 110512261111941) (lf 100066161770526) (lf 110512261111941) (lf 110512261111941)) (node (lf 64325255864357) (lf 1153040260990173192) (lf 64325255864357) (lf 64325255864357)) (lf 122610110881943) (lf 66528440164409)) (node (node (lf 1543675923) (lf 109964048269376) (lf 1543675923) (lf 1543675923)) (node (lf 101717040857256) (lf 7969822193439333613606) (lf 101717040857256) (lf 101717040857256)) (lf 1826975) (lf 3473695)) (node (node (lf 1368227) (lf 8855446048566051340318) (lf 1368227) (lf 1368227)) (lf 12027664485213765386246) (lf 66528037642341) (lf 3195235))) (node (node (node (lf 1409359877) (lf 1008918479804039244) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 1008918474770874444) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1974477) (lf 17248952557)) (node (node (lf 24740152582149) (lf 112161460944936) (lf 24740152582149) (lf 24740152582149)) (node (lf 1098979476296319140) (lf 108861181181966) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 53332287348821) (lf 1999084)) (node (node (lf 12147925125) (lf 117661435084876) (lf 12147925125) (lf 12147925125)) (node (lf 4362575925) (lf 127556503011396) (lf 4362575925) (lf 4362575925)) (lf 1892581) (lf 3522861)) (node (node (lf 125905692565637) (lf 900812292504485928) (lf 125905692565637) (lf 125905692565637)) (lf 57730333745223) (lf 1080992018976014504) (lf 3342711))) (node (node (node (lf 1105927) (lf 100065222246416) (lf 1105927) (lf 1105927)) (node (lf 129753983303844) (lf 891820483057057819) (lf 129753983303844) (lf 129753983303844)) (lf 14295916691) (lf 13724918087123332661300)) (node (node (lf 7527046280383705464964) (lf 131952938975276) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104730988573316399126) (lf 101165136543766) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 123159866671304) (lf 141304358904001)) (node (node (lf 100615985488007) (lf 139653010145376) (lf 100615985488007) (lf 100615985488007)) (node (lf 1441187619047702584) (lf 17181802604) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 6778560549) (lf 3440961)) (node (node (lf 127005875314855) (lf 9371909854331165917228) (lf 127005875314855) (lf 127005875314855)) (lf 13490495625) (lf 15906726061) (lf 878288798419763216))) (node (node (node (lf 11208351879) (lf 8855193839290336739344) (lf 11208351879) (lf 11208351879)) (node (lf 130853629149326) (lf 118756383326216) (lf 130853629149326) (lf 130853629149326)) (lf 1098997070630109380) (lf 140204310421719)) (node (node (lf 10671480967) (lf 112162266251316) (lf 10671480967) (lf 10671480967)) (node (lf 1515577) (lf 129753378816036) (lf 1515577) (lf 1515577)) (lf 6510321741) (lf 3178761)) (node (node (lf 10551960982613777399822) (lf 8855220868584682405918) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 55531042086981) (lf 8560262135479863541828) (lf 55531042086981) (lf 55531042086981)) (lf 7986798663) (lf 3391829)) (node (node (lf 57728185999399) (lf 9372026949020989390894) (lf 57728185999399) (lf 57728185999399)) (lf 1679437) (lf 69826438291503) (lf 12885450816)))) (node (node (node (node (lf 1597573) (lf 954857684640227372) (lf 1597573) (lf 1597573)) (node (lf 1044936279962452104) (lf 8265060184905422045248) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1958087) (lf 62129856946281)) (node (node (lf 900812294115631238) (lf 116558836432926) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 93091568025198314593222676) (lf 118756651761676) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 135804116164807) (lf 66527500640313)) (node (node (lf 14161191059) (lf 123158187999296) (lf 14161191059) (lf 14161191059)) (node (lf 499763) (lf 1153049059096592422) (lf 499763) (lf 499763)) (lf 1585320401457348696) (lf 3326245)) (node (node (lf 29140078370853) (lf 9372026940224896368670) (lf 29140078370853) (lf 29140078370853)) (lf 14430052551) (lf 66527500509225) (lf 3309929))) (node (node (node (lf 4630814725) (lf 1008923970718318627) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 8855446079352376918102) (lf 59926403915789) (lf 59926403915789)) (lf 1646737) (lf 16577896691)) (node (node (lf 95117487743115) (lf 131952670539816) (lf 95117487743115) (lf 95117487743115)) (node (lf 1499191) (lf 135249460641806) (lf 1499191) (lf 1499191)) (lf 66526963769431) (lf 14093884496544365527102)) (node (node (lf 954862087049461892) (lf 139651667968076) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592303) (lf 134153707094086) (lf 4362592303) (lf 4362592303)) (lf 1925351) (lf 3391797)) (node (node (lf 8412526037914533249156) (lf 963862687287787560) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 48933166948361) (lf 15906726059) (lf 3539321))) (node (node (node (lf 4764803079) (lf 116557896908816) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 6124994647185017716744) (lf 1433647) (lf 1433647)) (lf 1744981) (lf 16443547861)) (node (node (lf 17043571204103) (lf 100067235512366) (lf 17043571204103) (lf 17043571204103)) (node (lf 101717107859607) (lf 135249997512726) (lf 101717107859607) (lf 101717107859607)) (lf 1007709) (lf 3162371)) (node (node (lf 819742003734659206) (lf 6420223629252828135454) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17248559289) (lf 17181884534) (lf 17248559289) (lf 17248559289)) (lf 15638241445) (lf 3547567)) (node (node (lf 127005338427527) (lf 8264952088618760306734) (lf 127005338427527) (lf 127005338427527)) (lf 14564270217) (lf 16175177901) (lf 1144021517400522768))) (node (node (node (lf 13356032135) (lf 7379562399781945344016) (lf 13356032135) (lf 13356032135)) (node (lf 3691421747) (lf 17180983304) (lf 3691421747) (lf 3691421747)) (lf 1098997070629994644) (lf 140204310323383)) (node (node (lf 1187857) (lf 131953475846196) (lf 1187857) (lf 1187857)) (node (lf 35737953558569) (lf 17181212708) (lf 35737953558569) (lf 35737953558569)) (lf 8523620447) (lf 3244303)) (node (node (lf 14966579343) (lf 8855256897381701435422) (lf 14966579343) (lf 14966579343)) (node (lf 97926681115943859833552900) (lf 9076770970644182138950) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577798375) (lf 3539287)) (node (node (lf 57727112224777) (lf 8265105214304626065460) (lf 57727112224777) (lf 57727112224777)) (lf 12249124496039062568972) (lf 132507192090799) (lf 13691805772)))) (node (node (node (node (lf 1597575) (lf 954870335600754742) (lf 1597575) (lf 1597575)) (node (lf 7181017131) (lf 1008911877701107776) (lf 7181017131) (lf 7181017131)) (lf 1958031) (lf 202317723697256)) (node (node (lf 13624254603) (lf 10604183582) (lf 13624254603) (lf 13624254603)) (node (lf 99517816152213) (lf 1153022669072302092) (lf 99517816152213) (lf 99517816152213)) (lf 135804116066455) (lf 13872496542763149099064)) (node (node (lf 1220629) (lf 112163608428616) (lf 1220629) (lf 1220629)) (node (lf 516147) (lf 127555697705016) (lf 516147) (lf 516147)) (lf 193520556802136) (lf 3260711)) (node (node (lf 88255274414891845003001860) (lf 9371729708147047514152) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 15503909063) (lf 128108608430249) (lf 3285391))) (node (node (node (lf 13221568645) (lf 1080987068958376032) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865973856059404) (lf 1080987063925211232) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 16174915785) (lf 16577880243)) (node (node (lf 9731940485) (lf 98967589650476) (lf 9731940485) (lf 9731940485)) (node (lf 30239992635415) (lf 82473304375316) (lf 30239992635415) (lf 30239992635415)) (lf 66526426865737) (lf 1153061708850118878)) (node (node (lf 47832447049751) (lf 14228062292) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 130856380121176) (lf 4228309023) (lf 4228309023)) (lf 1925315) (lf 3522871)) (node (node (lf 88859811120685952419553314) (lf 9371954888128416448552) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 110514274869385) (lf 1941613) (lf 3359103))) (node (node (node (lf 2617434119) (lf 9664659472) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594852390) (lf 7969732104954111623176) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 102762089264516544363790356) (lf 1103514964915290292)) (node (node (lf 25840603750407) (lf 116559910174766) (lf 25840603750407) (lf 25840603750407)) (node (lf 135801968418983) (lf 1153056754604359702) (lf 135801968418983) (lf 135801968418983)) (lf 778267) (lf 3318163)) (node (node (lf 963870386419851398) (lf 9371702681051725103134) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 614467) (lf 9002983986652628320312) (lf 614467) (lf 614467)) (lf 16443547845) (lf 3162439)) (node (node (lf 8486285992611741450374) (lf 9371810776238875213870) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1663051) (lf 15906480301) (lf 11543085091))) (node (node (node (lf 40133315338247) (lf 8855391997673941401616) (lf 40133315338247) (lf 40133315338247)) (node (lf 12148170899) (lf 7305793433487435923464) (lf 12148170899) (lf 12148170899)) (lf 65426780905495) (lf 1144050111280365750)) (node (node (lf 149534722342920) (lf 109963377180726) (lf 149534722342920) (lf 149534722342920)) (node (lf 66524816023605) (lf 101166210285606) (lf 66524816023605) (lf 66524816023605)) (lf 8523603999) (lf 3195157)) (node (node (lf 1843359) (lf 8265060166213724373022) (lf 1843359) (lf 1843359)) (node (lf 125907571875973) (lf 1153049062452035672) (lf 125907571875973) (lf 125907571875973)) (lf 16040911047) (lf 3318163)) (node (node (lf 101716168335525) (lf 9371954894725486215220) (lf 101716168335525) (lf 101716168335525)) (lf 13758980237) (lf 17114734831) (lf 15033172003))))) (node (node (node (node (node (lf 286727) (lf 983107) (lf 286727) (lf 286727)) (node (lf 128104447385737) (lf 9371909859828724056118) (lf 128104447385737) (lf 128104447385737)) (lf 15906480269) (lf 16040943791)) (node (node (lf 92918464454791) (lf 94568603549726) (lf 92918464454791) (lf 92918464454791)) (node (lf 8929043885775664726162) (lf 8560181037701221892104) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 119311441748119) (lf 66528440393785)) (node (node (lf 9731940489) (lf 131953610063926) (lf 9731940489) (lf 9731940489)) (node (lf 106115288719529) (lf 134151559610406) (lf 106115288719529) (lf 106115288719529)) (lf 17114587351) (lf 3359007)) (node (node (lf 303139) (lf 8855401012569777553438) (lf 303139) (lf 303139)) (lf 8412670170696942895236) (lf 9076870068535266164902) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 954875284275494988) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 9371900864724097204300) (lf 11745452171) (lf 11745452171)) (lf 1071978770662473870) (lf 17248952559)) (node (node (lf 1155085) (lf 100066832859176) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 91268994875406) (lf 134702591025301) (lf 134702591025301)) (lf 9076798002144061472918) (lf 17181868268)) (node (node (lf 12147925139) (lf 13422755912) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124558540946620442) (lf 17181376568) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 2105569) (lf 3391789)) (node (node (lf 125906229469349) (lf 7379562412976084877352) (lf 125906229469349) (lf 125906229469349)) (lf 48933166964805) (lf 1080992019110461608) (lf 3539313))) (node (node (node (lf 13221666949) (lf 94567664025616) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 14496522328) (lf 130303739125901) (lf 130303739125901)) (lf 5704933395) (lf 66528306159669)) (node (node (lf 13758472325) (lf 116559775957036) (lf 13758472325) (lf 13758472325)) (node (lf 93696104730989123407855638) (lf 90170020102166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1008925627905638600) (lf 17249067249)) (node (node (lf 100615985488019) (lf 139652339056726) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581121) (lf 135255500439656) (lf 1581121) (lf 1581121)) (lf 7047258181) (lf 3350935)) (node (node (lf 96218610196615) (lf 7896161321232462676012) (lf 96218610196615) (lf 96218610196615)) (lf 128106595147913) (lf 16175177963) (lf 3506559))) (node (node (node (lf 11208302727) (lf 6420223621556246741008) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 101164197019656) (lf 131403384938639) (lf 131403384938639)) (lf 134704738771141) (lf 66528440148023)) (node (node (lf 10671480971) (lf 139649654702126) (lf 10671480971) (lf 10671480971)) (node (lf 1107986675685277846) (lf 108862657576996) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1728715) (lf 3514795)) (node (node (lf 10551816850382935736334) (lf 7822203200455068467230) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1728707) (lf 7969885260326791331908) (lf 1728707) (lf 1728707)) (lf 7047274535) (lf 3391821)) (node (node (lf 22542605918217) (lf 8855446057362144362542) (lf 22542605918217) (lf 22542605918217)) (lf 13758980235) (lf 69826572574823) (lf 12080144436)))) (node (node (node (node (lf 1138821) (lf 783713201077731358) (lf 1138821) (lf 1138821)) (node (lf 1044928033423917192) (lf 8265042170506912530496) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1958091) (lf 17114718383)) (node (node (lf 756683911430455428) (lf 105563719991326) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 64324987297813) (lf 1153049057083326472) (lf 64324987297813) (lf 64324987297813)) (lf 135804250415303) (lf 66528306077785)) (node (node (lf 5570224147) (lf 112163071557696) (lf 5570224147) (lf 5570224147)) (node (lf 105565532897448) (lf 1153022670817132582) (lf 105565532897448) (lf 105565532897448)) (lf 17114587295) (lf 3490079)) (node (node (lf 1400995) (lf 1008893186003435550) (lf 1400995) (lf 1400995)) (lf 12027736542807803314182) (lf 66528037642313) (lf 3309923))) (node (node (node (lf 2483101701) (lf 112158239719491) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 9371954907919625748556) (lf 1417261) (lf 1417261)) (lf 1679505) (lf 17248952553)) (node (node (lf 42334217707533) (lf 116559507521576) (lf 42334217707533) (lf 42334217707533)) (node (lf 1098979476296319124) (lf 118756785979406) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 48934106603593) (lf 14093884496544902529118)) (node (node (lf 14295408773) (lf 123158993305676) (lf 14295408773) (lf 14295408773)) (node (lf 4362575917) (lf 17181474884) (lf 4362575917) (lf 4362575917)) (lf 1925349) (lf 3359023)) (node (node (lf 6641602578041397330052) (lf 9371846801737359360040) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 48933166964745) (lf 109412288176133265261412394) (lf 3424633))) (node (node (node (lf 1006706695) (lf 105562780467216) (lf 1006706695) (lf 1006706695)) (node (lf 129753983303820) (lf 972885277557686299) (lf 129753983303820) (lf 129753983303820)) (lf 16309215443) (lf 16443662549)) (node (node (lf 1171471) (lf 11543707692) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 108861718052886) (lf 101717107957927) (lf 101717107957927)) (lf 778333) (lf 17248952513)) (node (node (lf 118208171532423) (lf 16107110512) (lf 118208171532423) (lf 118208171532423)) (node (lf 175926223028284) (lf 17181818990) (lf 175926223028284) (lf 175926223028284)) (lf 15906709733) (lf 3473729)) (node (node (lf 127004935774343) (lf 8855446056262632734764) (lf 127004935774343) (lf 127004935774343)) (lf 119310502109321) (lf 16175177957) (lf 878297594512916496))) (node (node (node (lf 13355835527) (lf 9371702673355143708688) (lf 13355835527) (lf 13355835527)) (node (lf 130853629116558) (lf 127552476479496) (lf 130853629116558) (lf 130853629116558)) (lf 972894631594852500) (lf 140204310421687)) (node (node (lf 11745222791) (lf 116560312827956) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558581) (lf 130852890460196) (lf 35737953558581) (lf 35737953558581)) (lf 6241820749) (lf 3211529)) (node (node (lf 86441664369572064459407374) (lf 7896017198347805163550) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 46734412128261) (lf 9076770969544670511172) (lf 46734412128261) (lf 46734412128261)) (lf 7986798631) (lf 3359063)) (node (node (lf 57727112241161) (lf 7896026217641687826484) (lf 57727112241161) (lf 57727112241161)) (lf 42336231399437) (lf 13503584176538450182190) (lf 13422362691)))) (node (node (node (node (lf 1138823) (lf 963877534184423468) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 8265096213702441074752) (lf 1400875) (lf 1400875)) (lf 1630351) (lf 1657386792662171752)) (node (node (lf 900812294115631236) (lf 117658348077086) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 101716973740197) (lf 135249326424076) (lf 101716973740197) (lf 101716973740197)) (lf 118211661586583) (lf 13872496543863466164280)) (node (node (lf 12013723795) (lf 131954281152576) (lf 12013723795) (lf 12013723795)) (node (lf 499755) (lf 107764488110136) (lf 499755) (lf 499755)) (lf 1585320401457348696) (lf 3162407)) (node (node (lf 29140078338053) (lf 1144001175227400222) (lf 29140078338053) (lf 29140078338053)) (lf 15503794375) (lf 108807456308923179341512744) (lf 3342697))) (node (node (node (lf 9463472261) (lf 1008923970718318659) (lf 9463472261) (lf 9463472261)) (node (lf 11068316684945203691532) (lf 9371954913417183887446) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1974497) (lf 16443662547)) (node (node (lf 11610988683) (lf 11275272232) (lf 11610988683) (lf 11610988683)) (node (lf 31339772698647) (lf 17181032462) (lf 31339772698647) (lf 31339772698647)) (lf 66526426882121) (lf 115457101795695841518534718)) (node (node (lf 1237015) (lf 117661971955796) (lf 1237015) (lf 1237015)) (node (lf 4362592287) (lf 17181491270) (lf 4362592287) (lf 4362592287)) (lf 1990887) (lf 3359031)) (node (node (lf 8412526040113556504708) (lf 9371909852132142661672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 57729259970569) (lf 16040943787) (lf 3187075))) (node (node (node (lf 1543626759) (lf 117657408552976) (lf 1543626759) (lf 1543626759)) (node (lf 61026049810471) (lf 82472499068936) (lf 61026049810471) (lf 61026049810471)) (lf 64327403610181) (lf 16443547829)) (node (node (lf 25839664226311) (lf 105564793733166) (lf 25839664226311) (lf 25839664226311)) (node (lf 135802102669479) (lf 17181098006) (lf 135802102669479) (lf 135802102669479)) (lf 761883) (lf 3195139)) (node (node (lf 963857191810515078) (lf 7527028273677414498334) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17181450424) (lf 7969876246530466807864) (lf 17181450424) (lf 17181450424)) (lf 16443613413) (lf 3178821)) (node (node (lf 127005875298439) (lf 7084369475098456277038) (lf 127005875298439) (lf 127005875298439)) (lf 15638012041) (lf 15906676941) (lf 10603749406))) (node (node (node (lf 7305658333200028598407) (lf 8855301925681393827856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3557187603) (lf 7969822176946659196936) (lf 3557187603) (lf 3557187603)) (lf 1761367) (lf 140204310192311)) (node (node (lf 9346855575561) (lf 12080578612) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524816023607) (lf 7969822192339821985828) (lf 66524816023607) (lf 66524816023607)) (lf 6510338079) (lf 3457297)) (node (node (lf 122056462221454) (lf 7896107270340352737310) (lf 122056462221454) (lf 122056462221454)) (node (lf 117111747322053) (lf 1153040265150922822) (lf 117111747322053) (lf 117111747322053)) (lf 15638257863) (lf 3359067)) (node (node (lf 57728185999369) (lf 9371909858729212428340) (lf 57728185999369) (lf 57728185999369)) (lf 12249124504285601153036) (lf 140203907735783) (lf 14227767363)))) (node (node (node (node (lf 1204363) (lf 1008913531129298998) (lf 1204363) (lf 1204363)) (node (lf 7181033515) (lf 9371954901322555981888) (lf 7181033515) (lf 7181033515)) (lf 13624729743) (lf 132507192107241)) (node (node (lf 11476787339) (lf 139648580960286) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573477) (lf 9002983962463372509196) (lf 134702322573477) (lf 134702322573477)) (lf 9076798002144061571270) (lf 1040507)) (node (node (lf 46732801122323) (lf 116561655005256) (lf 46732801122323) (lf 46732801122323)) (node (lf 516139) (lf 129754720993336) (lf 516139) (lf 516139)) (lf 1843423) (lf 3309863)) (node (node (lf 99517413531813) (lf 7896017203845363302440) (lf 99517413531813) (lf 99517413531813)) (lf 14430036103) (lf 132506789388457) (lf 3375473))) (node (node (node (lf 10000375941) (lf 123158389522528) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238057828838834188) (lf 9372026976508780085344) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 16174915729) (lf 16309182643)) (node (node (lf 95117487743109) (lf 100067101294636) (lf 95117487743109) (lf 95117487743109)) (node (lf 65424633258023) (lf 118757188632596) (lf 65424633258023) (lf 65424633258023)) (lf 66526963769417) (lf 140754603131118)) (node (node (lf 10256777044239291965458) (lf 139652204838996) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8523341879) (lf 134154915053656) (lf 8523341879) (lf 8523341879)) (lf 1990851) (lf 3359035)) (node (node (lf 88859811084653856798556166) (lf 9371729710346070769708) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14564270279) (lf 62129722712141) (lf 3383707))) (node (node (node (lf 4764917767) (lf 139647641436176) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 1153011673687425032) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 102762974726248130400632852) (lf 2023543)) (node (node (lf 9961448981879698046982) (lf 117659421818926) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135801968418967) (lf 91270471270436) (lf 135801968418967) (lf 135801968418967)) (lf 614427) (lf 3350935)) (node (node (lf 253979) (lf 6420241643651337650206) (lf 253979) (lf 253979)) (node (lf 680003) (lf 9076770962947600744504) (lf 680003) (lf 680003)) (lf 16443547813) (lf 3293511)) (node (node (lf 8486322021408760414342) (lf 7822338317239982850094) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 7181279307) (lf 8855504637150434525356) (lf 11543273516))) (node (node (node (lf 40134926016521) (lf 954842293893496848) (lf 40134926016521) (lf 40134926016521)) (node (lf 16308936883) (lf 7969876220142187741192) (lf 16308936883) (lf 16308936883)) (lf 103367511432038939215151174) (lf 1144050111280234678)) (node (node (lf 149534722326536) (lf 112162400469046) (lf 149534722326536) (lf 149534722326536)) (node (lf 66524279119913) (lf 108862791794726) (lf 66524279119913) (lf 66524279119913)) (lf 15101321431) (lf 3293461)) (node (node (lf 1581201) (lf 918821193455861790) (lf 1581201) (lf 1581201)) (node (lf 125908377247941) (lf 9076897081329353392216) (lf 125908377247941) (lf 125908377247941)) (lf 16040911015) (lf 3375457)) (node (node (lf 128104447402149) (lf 7379562420672666271798) (lf 128104447402149) (lf 128104447402149)) (lf 112713566560397) (lf 140203907735727) (lf 15033172035))))))
set_option maxRecDepth 524288 in
private def p26253 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdca5fcc189038106fe0c48bf904b206fa637c6b90cf51ec607b808283c301c40c682e103c11dee07480268ee311fc27087710f621dea636c35506211b86370876c98d7091c19547978de21e5c2cb4c698f2e1bc23acc60f0d89126e3ac8084892b126c24a4423884613a2633c36300e612741d14aad89ea2ab2632c4b91279318e1f184e898c305c40ab4c5f8a162e7239fc7bf0e7e0c9a62ec6350cf5316e2a785b10c3e177a62cc03901212ef60c68bbc98af11a42664c558072023a1c3c361070d139627384e5093d314e01b8107011d314601b810701211c063db8700989f139c24f4c4586c2010c6224c4d854e11a432e4c4b85b20c3a624c63d0cf930d661a875e988f01540424c4588120e12621c0510109125624a84e89883114461fc50509d12fe62b4838e8f372fe43cd4c3d8c720caa3dcc2dd06551e363dc878d0a55077e0c681de96ff0624029856f16fd30ee1ac803106e52ff6114832a8eb32ff43ac4c39831215bc16181c0986f06242b881c0837f1d7c0df8c358efa1c7a5fac57b0d72301c246c53b0c21121e246848709d1129e25385988f2316641c784a78eba1e421c6c35b07190ef61b183bd17e9129625284e3094d30ce22484a2986313341ca84c8879f157423383ce97230d845c84c2f806202123d5c58100d20e8a080c03702021a0a37ac7ab0de930b6008800d02a91e7600681568e0b1e743824133834a04cc1594c2b82be1a7c27a83450d662e1c0b54c298a0a0e5424f4bbd80ea2ef2613c50b0bfa1af2612c3cb0aa616920aec037011e005c066415982ba00640ac4c1f85f6307a611c18b008206ba610c33709ee134a60fc8f7060223aa394c7a50e511cb63aa872c983b15840db4c1b8222055a60cc52d182f14bc30847978e8e1e5a60ac1110269304e09882ae9823026407946838132033233fc67f0a6e1a0a607c18d03c3160c0f04c0d8f921d1619387550e89302e3e1873b8f621cea604c6670cc6242a603c57b0d7219f237fc44b0c811a3637f868c980b063c111802696ff0ae40e04b638036150234ac571071f0d6c1c7468f8d2a1a443478b5e8d2b2d8c34a8b7e980709ec1954c01831a15fc2a047178e2e1bb25ffc06317dd1c4e041871317fb1ee43774bfb8e2e1e425fcc7b70dd92fde1108268879f0d841e78bf5807a0e1a3d7c5730b4d0d2e19a834a8dc31b843c085168dc71b8c3d74bf386b60e2a3aec7b70eb9066e0c3819a97e3019404846378c6e13a25f7c221013e03ca5f6c6590d512fae28786c289a7134c28b4be98a0e19dc3604b478caa193c2a04aff8a32134e1a783f98f0e1e243a843f587ea134c1fc4acf89d612e428946d989022eec38540978d521aac31a85570a81025604b800d01290e0e02383828daf1bbc1fec00b0db21b5a04ec09d07fa0332559c49909d12ab628c86b515432e143bf468d96722c743468b468dff1bfc58d868b16811bfe34a868916491b7623484c880f71b7437f4001959e014c02a800115fe000402a804f155a013407a817104c22a8403d8ab317bf0b6c1954261813e09840794ab3914e2f8c0b88261038a2f7a000c00100a6013c5594be785060caa1ddc27b05c901f60238134801304440ad40018b0a0d8c027804d082e0eec02784170b0a0d8c03d807d009a00245e082e1156a0f0400083a28013013c03e807b0b0a105c1b1804d17ce0e8c0008ab505c200225f3c07d00f62a841ca88fd038a22aa567c05100aa013c5674aab889213a21ddcaab07760f041d146fd8442092a209c7b90df90f06206841307812f962b0804907092f8e0b88155003e03ca5edc7b90e252ace20b8aa695430ad4004c05100a60154027804d159e029c0048aad02e22f6a004c417154e1614209840d06c600241d183c1892e13a21b8c459123d0026209840d072a056c08c84e8800f044c19540018012001c00083bf07822abc55885470ac60dc434480af0b321e4c36c87130eb2066c1b98aa508aa116422b8aa11566044438ac045055204d236fc6df0e292f2e0d080268e0f2f2c3834be18bc209b25efcbd306551bae38386eb17bb1dfc28c4acf959e105c5514bdb97a2058a1b8c6890ac60dc25ecc1e10afe160c3624bd78b06077a5eac18d03c12f4e08b815497a304440aa4bcf8c1e2f36078826c97971efc3bf4bc9825e04a40134bc78c1e03c45e2c22104d92f0e285860f0d852f060c6858503c12efe3dc8758977b16140ef476f8f7e1dba393c7bb0e4d1dce3c4877297771b8c3b84bb9913e2ede0bd891a86e30024000854706e216643ac87b90f252d162c88b44976b16440ca8aea97671e8c30c4bb1844209aa5d7c5750b4916b611085db034609322d5c5ab0a5a16b23dec57b0cf91e8e3de87bf0f3d1b9637287a2975b0bac19482709757063c0c8832a975308841274ba78bba1ab25d2c33317252e8e06786e50dee03ea37cc75101f61b9e37386f89743067c1254b9f8e961cd63dd8734973b0d941b384e8973712c4222845e973311142404b9784f62e56110832a972709d41634b918aba0e1a38bc7b70e2d1d4e1a983508dd31ba43a947318f4a1cc2397c7bf0e5d2e3e0888026971b057c19b834f02da2e2e3a48b898f7e1c1a5c3c7c70e1f1e243874b858f7e1ef25c1c34f06a71ef43df874886a30d4c18983508a3b057c27b833702d5146e28e84cf0a35) (q (ReplayFast.packedGroup 6 0x145a6b8c5370a5a1972565c33f159535be28d80fb0df71bec3c54d6d80fe03fa6b5c55d08460e1c6b4c0c702c51c1e0b682418e0e145a11dc241062e08ea6b3cb8517120d1469f816d0bc23596067842698f3141463c84269ac711242828395098630a42508c2b8cbe04dc6154d6187c6102a6afc48509d135761978d1e9ab7157c0db4d598a0a0e7c2134d578c1e09ba6aac1c505d1354e31b83669aa317fc3614d4f8f5609aa671c2fd19c535363318d189a9704f456a47258e4a1cbc12d4d498b06076a6a3c4510235351639787249a8701b40ec4d418bd634fe1a284fd0d6934f62c88b489a77141c3614d39963e1a945914d378662065417f82949a6b0fac0524d338ab606ca661c5571986177a698c1130269123629b848c981b1a7c3328275181a1aca697c1c703a20c325f0c0cf17c11cce399825e9a5b142c3614b4d95ea2d34695c55b03611cce38787329a530fdc26c851285230c941484d278bd61ac2692c4eb0976144a691c55f0ab61ab2565c4f51595348625d845e9a3f086411e4d1d838e009a68dc11d08b9346622284b1090108fe053826b04de085c080823f0326083a68bc6a504a534560e882e28b9317442e4854099df13e46774d1386721aca688c5130f671d8c3d94cf78a061b2435586c10d86173467b4d0b817e342a687c22101c6183c1364d0d8bd61ad2685c0b5004d34260cf820a9a0f0f742704d0584f60aba681c591163934062ac838699ff072c1714cfd83720b120b7c33d09f604f4333816f058e33ee39d870a99f315fc0ed4cf78af6025a67acb850d6933ce140844d023533c60f38b028f6b1ba43da4cef8cc61aca676c24b0ab606d2675c5910c3933a6352824c99cf067c1564ce588921282605cc0b0589338e324869899c306ec1624cdf85f22c7266ec06d004d336e2f58cd499b317543554cd78cca0b1a66acbb30d69334e25a851a99a30d143598b8702d9333e31b865c999b0ca41264b6f8d321b8c3e144af86d612bc5b74ccb8cd21aca664c33f1597199435947738ee61f1a0d7c045035d298e09b865f05cd29660e2826894ab03ec37b870c80a731f4138405180a2014c030805f14a9014e0288a6300ba2962028c05100a601545654cc78aaa00ec0d947b7878e1eda232c4650ed12e3e0358b8e998b300c32e4c9180da3242312c6250b51330e29d865c99831cfc65fc725047931a66348598995f01040d945618ac232ba65ec32b197718e41434cb9808a157c15481b4996f158402483888f2f15941d8802f0a921e5a65ac22d065532ce2db822c996314ec297865c8f6300ac02787b0995f01241c347978f2e020a244c40d0907122424184e88f77090c1954423808e1eea20fc41f084532b615181b4995715442d2438f87560e3a654c3e50b75329e1e985aa992f01c464b45858b0a0772652c3d502160252651c523099532860338c9f8216024264ec55f0369326e0858c58987f09ec173475b889230fa36fc75b0dbe061a5ecc57317b1326601d8090992f15e42aa81df03ba06d45cb81b2992b15840da4c938076023a648c267191f15fc5ea4c8d804e051c0794c8b848e31ce2da8c729913145c3a08780990f160c0ee4c8585061bfa641c2290a81320623583888f2315942a3879098ff16dc639c09b045931c64a784b51285187e2b9854f0c3e169a633c5510aea169a62ec065011d30de25a8856986b18d4637412b8256046a60fc50d02ed307601e85530709114e15b845297c709f408d4bd98c4616925d2c20300ce024a5c8c57518b91efe19482e28efb1df457147bb88d62e423dbc0690eed1e9628781768f330f9c052478f896a2482229c453186a2f923c4c54f0b491e1e2ac8384816702cc013477d95d607b456f47798b0a0e8a3bbc57707451da65ce8c72894f01c425345698af631c20dfc569037d1d9e0358be28eab06345ec419d868e307a0b3c15f02cd05b60af816c830f061c0ce437586b20dd20e1c2ef174905be0af816e82d7057c0b5416982be05a20c4c18903850e461ad8390837b06240de46b18d3e1ac235bc69f0d6d1ace34f86b28d5f1a7c357439386b60e4a35ac69f0d691cf63aa873c8df71d5437d47638f121e1a3a3c7890ed11bc63a386f087c31df41f046db8efa1b6a3afc77d0ebd1c8e3d287228def1e9437b47418f761d0236ac7bb0da91d0e3dd87668b5f1efc2d744e18f7e138239bc7bf0e6d002e3db800a8b5f1e642d7452b8f1e14aa270c77709c11d063bc84e087c31d8c1f043278e860c9a36ac741064d002e36a800a8db71b6c0054be580c230da34ac18b1839114e030869487070d841c1426180da0982116c18f045907760c681dc83b706340ed41b7831606da0dac18b036906c60c581b08367062c0d941d9831a07621c4c36107110e8e1b183a2850f0644143436786ce114a0d7c18b035d0e161b0838487030d841c042e180e20b823acc50b0eb116062c08c66978301d45e04bd786c22f923d5c32905c9129e0c681d902a203ca1c5c56506b6129c1c5448f8892127a0e0c56703122f5c0e043c5878a0d8c24787aa988b156462247218e8e1c8263ec2cf065531ee1aa818498df15ec6374bfb8af61ae46384bd797f61662170c18d05c22f5a63cc4e7095131de0c682d70b06076a63ac7810edb1eec3b64c738c6e13a408c845298e3123433d437386b2) (ReplayFast.packedGroup 6 0x17ac7108b87970e34fa764c1cd05c933fe0a68cfe9d8f16f430e4ec589f23182761ce5d164d3b0609b87a49d7f03d40c24ebd985a317275dc221179937162e88dc49d7303141254eb782a20b9a75ac32905553ace0318c1e9d3f141433b8e9e9d63188c5374eaf80e231e2756cd491782076403884a49d57297c0f48a8e9d5300e415542f5920a0bd44594ea780fe248a752c50f19213a8e19482b09d4319dc3624e9f8bfa1b1272ece5d12951ca6394870c8e6717ac3994e91865e3a4274ec2210baa383274dcde306552f363008bcc956f2a6407b8ab69a4f19946934e998baa36aa74bc5eb0c31095e12b86b09ccb399411b4e9597163882749c19f04a539e63058605057935766ae832f0e4e39e2748c2ab0656064c10b82369d1f1ab46bb8e8d845238ea2ddc3e90c0616ea745cdc91b2635720b3cb8901b2059c26d816c9d132e746bb4e87973a025a742c7591c62160c1354e83834a0aaa729cb1f0d5a35dc3058b211c1218542ba8b1c9923394c6488e089d031a941594d2d8bfa34b26e0c5d30d5525664cd80d912b104961b583f482470ca46e04003824a000c0914e7f9b3639f65c3816a94c7366c531816a8ac3158473dc4e7081539e63a5834e9cef064471c4e758bfe2faa5f0cd3f17c2365a739c2250655059e0af8b890e5e059c39f4e2189fa388215fc2bf04b9024e03180929caf395c4f34e5581da3952738c063041507ee03f859503f5095e1928257058939be1a0816c8ef703bc3bd4e6d84fa2e52721c0eb1c8539ae33b82e69cd304b46b44e679552350c57e4e6583260aaa6fcc0d9068237e26f1c2431bc5398e093812d004d39864a582f712092e2e5c5834e9cbf1d2c1a84e5d860222ca72dc5b104993966194829d0495395e06c898c9cab039c0134e5383c21d54728c06d0f493246648875500e205da727c1bb15f9393610b832a9c97142c3604e498652320a723c1c701120842722c3290559390e07280269b1b0d946c6464184fe1902720c2ad055e01140d94e3f8dca1d3a71ec13102c609241594e3b87d216ea71cc27d004d0af65ca8bab04fe15020b3c25b057a059a71bc0a702c538d66cc82b09c0319d47004e33838e03ac1374e3184d638a41364e2d84f638b2717c3e507ce08b2716c6750cde320e5d58c83065538ae1398329058a06e41384e25866a3892714c06d03bd389e0cf820e9c4b0ccc4ec4e2384fe0caa710c0d902d914c6298852d0d01387e1958bab044a150270ec0710ea9386e5ce8c049c33010c1c44e17803e056a31dc63b0a81385603187a49c27143c0c24e1180ce0762707c09f045938361268e0b852e0caa704c50f0d89381e09881629c0b032c0b182a304a5380e30585409c0319bc2a04dff9b5a06126fec5e10c3537ee05780fa9bf313ec0b64df78bc218626fac0cb049d37ce09e84fb02d537c606581629bdf069c10a4ded844e29626f5c5e104b937a60d385409bcf02bc11e4de580f203fa6f1c161055537862f985f90a8137360cf82149b8b06ac6b5c221049934861ca84a48beb17d42fd854099b70d0c66d446589ce1192556c69f155916a61eb85a886e30ed41b84c9789d634820ffc1ff192d1e461d487909a1b15746b54c61868634325ccc4f3173116662a28598871f01541c7479783ea1e5a3c7c06b18c11a8e25f878e8b5f1a8c2d743e186ba0f826cdc4fd1b99332e19f8cca998f15ec6cd41b18abe06c25aec06518351a3e34786850d161a245ae4c1d8a1a371218ec55b06391ede15087b6878f15741e34779840e331a1e8c3d1183901d603a87788d2b012434a4ddf8d5a175c2e584e9089e15026eec34517122e1427e8dcd02d6197c09b84a29bb7182c6ecc1c91761375e276851885230a4411b4dd597ae31141254dd38a4e11026e8cd990ab606d46e7c12f02c537361a286b29b9707141714ccb89f2332a6e4c32f069135ae6b583809b8f13f45c48b8502d60aec3594dc581e205da6e1c4f50a2d370613e8cdc9b7f07242fd8bb09b7b054460f46d98db205aa15fcb850d6a1ac426e82bf0e7d36ee17a83509b7313dc34f8519155a1dfc2f08b89178a033c0b64db78a2e36d655086b2973312b45cc4db38672336a6d8c50f0d8136be1fc85189b5b17f45f54dab8652067c1264cdd84d609b404c8cdc999b33341564da980da303a6d3c5dd0d553696288818499031bac0b6431d808209240db42cb8aae1c7a164c2cb063a0b223dbc11319750f1e0238c80877b1edc28283c70aa60ef460e844918c50dce01a854d06e52e961f1875a8b5315e41018ba5087e16a26d1c065001116662b186850b31070615b81c09b4301a404841bf80c206fa0cdc0350a9a066a5b1c01d16c5367e0e382689b3b09241054d9b8b621ae431086109b3301042ad824903651d5e02a87570eba0e3a389c54d006a1c4c0cd4d9789fa05b26cacb8b0699161603a85849b271ca43a744038ab200f41e6840299a313f46684d7d808a35f23cbc0550f2d1c7e2d88c008807100c1c243938e3e1d7c1c94d9189ee1c1a6c7c57903b936361b184269b170cdc1a641b1854a06c26c4c5590aae11b26c3c34d0e761d326c2c18f031a09a26c1c149029e009a6c0c4a5095211242664d7f8892130c2374d7d8552356a6bdc22704d9118e23184c89af3173c2e385409aef194432b85409aeb13d45658d739542))) (q (q (ReplayFast.packedGroup 6 0x2086287819f04fe09f414c854102c6394406280b7041e3854013421183b63afa0c8c2510d5a17342ea85d90d5209140cf81db01ea339c1598e45032209fc13d827d025a1b4c76a8e6106a21d3c37b818502c2143c7528b9d0a82394410880791c2a009c07e80cf1a690946122819f04a235ac3528d03048a067c1288d6b0d4a17742e685d5172e195c32881db192203d441188210a820724106859d0881094632b86510cb2076c07a825105da0a9c14d8163030a031405b8ed51bc6143c5d58e73173a15041a8874d0dc6252c70984ab127212f425889231282360c339839b0949384e2878b9d1756190c78486989bc7378c12881db0da6340a128c6570ca21964122819f03b603d4128827b05563b8c0938185100233fc6028cc499e3384c5ce425184a21a9476a8c919cc22c9a128ced51cc2378c12281db01ea1aac36983510e9e1d3437286e3030a09442878b9c84a31aac3698e610cae1944321819f01ea06142878c9117563b2419482511dae3854108858919e21a5c784c65f1bca3822678c589147a186c2f08cf09d93143c0cf82ab1dc60cac73981270a82301470a82111ca315cc7894de38cae19443218245033e076c07a85d51d261aac12680c5016e1b1c0c782251daa378c17683051c4a06141a887490e9a2e1437189051002252c4a685410cca33bc34c86b3128212ac2788d8313460e7422884a09bc709140cf85d5049a3a4c74c8de29acb1d0c37b83f701f60f746b24e3b84f6195c6bb8e011d91381633384450db313ec36c4de58c063c9a678ce090aea38ec6bb49bd8b120842122c24503b626f45cb830e937b03d40ed8185048a37942ec85d50b9a0c3c13d832b1756340c14b86a50da60ac4287812d024e2e7470d8e01180a3944175499b933626e474b89bc947f28fc5758cf114dd37960ed80f51daa061412286ad1c0a38c432186590cae0a9414d80c5061e093470d88b305da0d443a686e30e9e1bdc1c480a701ea252c78585890b2a37942c28c771e123c3c264850902ee3c5e06780fa9e1f0f6c4914de59bca28fe51f81ef03ea2b7a6f2c0a71bc93c2e34b869d0cbe12ac1758585094a24e425889409c3705cc0a681471c353c2662e8aa300ce0baa77dc39509413bde0b98eb09d8735dc01381d7029a3ac274dc06300ce09a2122c2451d361a947614e9b9c623a6c774c329053e0932718c2530552058a122c6ad048a0ca47188f17056538c614e8e30848b0cac12282ac9d873b0c76a4ee59b622fac287857b1d0d3b560ed89149cbb397448a4eb39df62382754c0f714cd38c6124816283b7076c1848357033e38c43528e451daa0aca718c1db0612067c6d5824d1bc6094a708c20d041616740484d278676349a0edc1db06aa076c681c6a90d560a9c14d8c6b02c5337e1538162968b3174759808e852f0a5c55a4a3f94b607a453041db83b62e5c51f88b2960b0b1c520c137183928fe0ed83570d9e1b2c51f8b9504fe0644736822114e229042bf81df003a2c1412685d90e3d2c1613f81ab053e1c7c3564a7183523ae251fc22104d203c451f4a4184422f1471885390ef528fe1108bb114e22c1466f8b871482340c51f4b058f5e187c0d5824c94e329c45c3898f05f225ca538ca4105f228320edc1db14a71b2c1ab41db83b622ca4accee91209076e0ed83570d9e256413d8e7311c229c45298aa7129625344a485eb16892a9e2bf861094e32564470827b01ea0b94758817102a23aa4553856914e22bf412c8b2094e315a4538894d129217ac582495991c224147728f0a83b703d41ab86cf03b609ec19588e11c223c241308a5312b1384607a827b06563ac47548edd1e1e2a9a0edcef31dd2238477b8afd1c22076a794c50b0d861b043018e009e4f18246bb4f259ce61842529c57914a53c8e27e834504f60b947588e7f8cbe04dc73f4f21816e029278fc5e11a7d3c763318cd09e37172471d85409cfb0d1427e8e7d1a7d337e4c68973131e164466f4f198c1e1d642c18e309e2f05841254b87868a2e1a782c42509493ac613d82e29c2b019470a4ab797de0caa55ac24506552ac655b8a74954700dc04749a39caa307a4accf0f1345076e0dc81db1a9207646a1857900e223844ac8f0f1d61294e78285a69347294c5588aa892b3268c4ac8aa31cce0aec55a4ea79d4e22ca78ac3e3084d3c260338f089d63294c7338ab183ee2ac25fdc06502a929c65388bfb03d607b47588a7183d6294c12c8a709e2715d43624aa7954e294c0f58aa89e232fbc608824e9e1f036444c4f0d8cca3342785c1bb1dd22bf2784cc5518a6023c0d482ab1e0f0ca41254eab9d562992782c1ab0aa20ab2781c58300da0772765cecb11313c06031808f1dff003c0794efd8b1e186a779cef313b13bee4a488991d96253277cc36709d13bde0dd8ef29deb13ec1a28ccb027a39f2779ca0912e62834778c3411d953bbe1a18cee9ddb1a1c2404eeb87ba0fda774c2f912953aa60328ea9011d3b9e5878a6503e22b82754c1a91d513b960ec8d4300e2307a771c1a9025a0aaa76bc0c51dad3b862bd848d0cf93b7e01b824a9dbb01ac5f74b87844209a45d880cf0bc22e1c6cb4edb8022056a76cc06703bd3b5e0b080b71c720aaa76ac16117413b4e54a8a6d01ee2aba768cb3d1672185459d4ecf842a0834766c067181d323e0338c8e9d97) (ReplayFast.packedGroup 6 0x3c5421485809d67089c05c87989d23029c74842f585ea245271dc0f11c753a4608e81629ce306e4735c5e1019e09ba71dc60104dd389629d85350d01384e26184491bb70ddc2374dc9804e089c1954d619ac211026c9cd1d025a049c7218d7b04de075401342638d72098a6a2c2271a6934760c7818d04d534560e88d1500d609ba66fc3e90eb525664ac88b2963f2c7c5718235152532ce70381311e692f6e3bd826e956707d45334aa3838e39c41374a4385563ccc0d947a79c4609ac0e485408df31dec1348d351a39187e0e4826e84c7098c17245ed8e5a1e9a2a5c6070c1a15020ffcb851e3e1a7c19e815f17122e146cb81ff019e1cfc10b826c8583208c13742a3829a051c0134299865203c460e80f900e209a20ffc33f09fa366c160816a830f00fc02082b281f309b4134857f03bd027e04f8cb2801307fc0c880f51486061407c850f001209ec182832b030e058c15382a30d5a16d41168017013e31543d28c4b05aa1b1430f8a3f1165061e07a8a43030a03e4004827b065607fc0c8850f05da029c63f86c505b21e94067891501471be41a8400981f203d4521818517562914363850f032207fc17681870a96058c15382990d5a0cac2de85b5045a005c04f80a30f4a13a400484990d8a17842dcc3510e9e1b9430c89488a9707fc1768191030e238419a80a70b72029c0ff82ed01ea290c0c280f90322061c1a8874f0dee143c2a58f170f4916e635685bd1d16232a2a5c65105360cac04d8c7f045a1b1429a85b915661a020c3ca43122903e6521819103fe061c13d832b0a961b4c15f81ff030e290c0c8827b01ea06141958217060a238417682a702c6029c48a83510e921d2c5c2872f0e4e232c197823701f2253419a8e130bda1a5a07cc3510e9e1bdc19a80f9019e36f44a683510e922e1434bc94b19de25022f6c0cf1b79152e35586a918e6337a0c3c8e1148607fc1768c911bb6061c3698aa2830f35140c382bf8c5a1ab20c3cddb11c232440ff82ed14860afc48a8dc90e9a1b8c3a587270e922e14197861304320c3c0f182890c8619641538163014e357411b854b005e061c5ed87931922252c482894d1272199434c86b10d2e12f42f685969a8b23846ed8c91148607fc1768aa38d561aa42de82a702c6029c7458914857f23846ed8c91148606440ff82ed122a25346e482bf0e9e1bdc79782a702c6029c07f4a458d563b942d88bea948707fc0c883550d561aa4153829b1e16058a392c17b122908ce70a809084573154551816283ff3cec0c88f271b263acc119827b0656085c46581ff122a0cbc1a8874b0e4e238419a8f3f0d5a16f478941ff84f6304c52184c90656085c5d5850f173a3974741822b0d5a0ab42de85b5034e380436282e705ca17840dc81ff0d1a28744f4832f066a09746a28f12845709ec72e8e8319fe304c521832b042e2eac2878b9d1c7616e41158769004e1e947588127019e06e40b180a7122a238474883350e49290e0a88e6a84673cec0c888cb04661ab42de8915065e389479c8e610e96290c52287271e2609cc36a821911c10a7e2ce820c8467064479388cb0c863bdc1978e251e7239843a58d391e7e085c119832b053e2b8a77bcf3b12293996224847308e2130c6224d939e7623846ed8f411cca1ab42de8915066a0cbc79c8d931e7939967598f41175609ec1958c1311c23c9c79d81911bb6086448a8335065e3ce43a587271cca058c09681271e7e194413d8e5d100233fc013809f0456028c6de8d7706ce073477b84e89e8b1dcc23f42118a1a2eac6de82111caa3d0e22884e89d0704b47414f4191c23c9c79d81910da6324448a8e611e823cbe35685d30b7a3cba7a0cf4112993cfe5228f3e9e833c9c79d819111c2376c10c8c91122a0cbc7308f390e961a7c79fc6430e4e290c69c86d504e639940b18a931afa08d457142bf8d3e086448a8949120a0cbc79c85eb057e1d2279ec27b1e253cee0bd8eb381ea3acc0c24f39865e0d3a759c8e11e4e1b3c3658eb29e6f141478a4c138cb2304a6f5c1b91bd53cd67998caf0555298e27e834517122e145314f338556157c1574f278d521944355855717da06441ab80f51e4e2c9c0c28e5d1002398413d8cff198a2eac63985b5045a35dc0b1800f039a35f47084f318cbe12a2797c8cb125e08641978dc9015e364c11e4f2d82e61da2795c43309993c9e1ab891480e701cc0ad4e65814e05847324f13855a0cac0c98217047137a60988c13056609fc6f4473381b21ccc7104eb3848a3aca193c70f064d3906156855b1c813c3e106821500ce2f52717ce2f06553c2e639832a9e131d1c1fb4ed5855a0cac0d385b50bbd174e2e986ac857f0d0c39782be82ab01ac0aa425786762e1439b82570e7d3b26031808e9d6f0f8c3b44e6784f63ada709c94d11660d0c0f3825a9bc7163c30e4ddb8322232a678c677187d324619d83431419059e5c481671c422832411c5830cf91b5e36b8084904306ec17c8e66857b07cc581425184f63ac478182e6848b0d041a18990842302841f48cb483b71b34696419181ea076c12282510d521ab42ec85d50b9a06443698ddb19e20af20c8c2510d5a17342ea85d90b7a1aa4122819f03b6064417683050da63b541a8874f0dca08442878ea5173a2eac41082b1065604b40938c051c2a083c2c4861d1291)) (q (ReplayFast.packedGroup 6 0x71452c826f04c70ca41314be1838a0c1c5f0870f0f8e366c69f865f0bc2353a5f0c307068a13f46cb816b019e04dc5edca590652372a5e7c2fd12950996226844b050d027e132809e807700ec6ad4aa38cbe33f250fc94b05e6241216dc2db04d12876140832a9433010450bc555036920fe5c48d9690732e245c28a63065216e240cc039168920462aa82528387361c0e1464d8af238a2325c333069916e61a28be08a53088429445b3867a37ca294cf190c1e2ec227dcd4919f21b12024c049192912be09e84fb058e33ec0b54299801223ca0c8c24f049a010464e403f808200fc15541738d8e39d20b7c64d0a52192a004c00901ea05bc0c28bab0532064413d830519fe372c1958e8302e6051c1138b9d004d0afe1978238832316cc35685bd02de0afc14c84af001203d40c28bab0322058c096812702ea1b4c2878b9d0b72372401383291a6916e67308e330bc216e448a42f595263aa455441918b6606440b782bf053212bc00480f5030a1b4c17a8329179d0bd607a8ee505e916ce15f85b28f4f181470146979e8e3b6c06645b381ea05bc0c284af0da6143c5ce86a50cae194414c800917563cf407a816f030a0a6441f8008857f0a64257800901ea05bc0c28bab03220afc2e986ad0b9e171c3108e330b660bd40b1812d024e372429f86f885eb058417a45b3865209f413687a7002a05d217ac32b0562089c0d280cc857f05bc004829901ea061432886570df10a66257800901ea05bc0c28bab057e0a6413d86d30a1e2e7417a86ad0b66058c096812702ea37240a687a485eb143c5ce827b17fa2eac32b8d771c5a182c704429981ea05bc0c882bf095e00240c28bab05ea0a640b1812d024e05d4369830f0f4a2a4c5548c5d1d510a6634b86ad01ea061414c85b28d2f0bd407a818517561a94369830f0a1e2e7434b816310720a844e78bfd1ca51a5e2878b9d175620422d9c1611c690afe25782bf01ea05bc0c2850d173a002430080f1095e3974363819117561a9474785b31b7a24541a88749170a253419c86968b6718041878bcd0652207c55144af832200240b780f5030a12bc40c8bab0d521aac5f686510cae03c460e850d173a152c7a085df0b661da4416c427072a110240cc6a90cae194435580f51b82285c0118015103220b406680af1531285e5d58d790bea07242cd8d9304de058c0808683034a083a37cc50d173a1be2257c6a90cae1aac00480f502de06145f6819117b609ec5fe84af141e177a50ac32f0479283e0788c1d0a1a36f475b44af895e1aac354865102de064432b8bed17b6331466a82a702c6029c10b8e5d0b7a232c197823d0e4e397a257c6a90ca2002407a816f030a2eac0c88dc10cae2fb45ed8cc5044e33541538163019a010c5228a1f142a287450b80f1183a36f42198c4b143213245078663095d335600486a90cae2fb407a816f030a19445ed8cc5044e09ec5fe81911756207c0b1812d024e20047614bdb82de39741878b269547364c0b148418b66109a408c81f10222c7c356481184fe0ca432b86d30a963a1237ccbcd1c760724724416f80123a9c0b783550d520a6c5fe86a9054e058c35586570322101c2ef416f80123cfc0048bab1d4e06440b7827b17fa0cac113817b0df2372c0e28e8306ae0b944088aa302c6049c4208027055a1ab468a8065034e3b54109842917b12a8e00481c5102209ec1728e8301ea0cac1138bfd175606440b080cd055e35dc42085750032084c2148090908309ec0138d770af6345237cc16f04f60644004832b044e2ff45d5881f0df120464088f2310811be60c8827b0df2280e72086ac8df3058c093812d04f6002440080271aee074468a857b05c905be551827d065205bc0048bab1002280c0b1812d0df1280e4008aa304fa09fc1948a0302de00245d58161030e337415981a70a952a8e50186ad0b7a05ec0b7800917563a9c19582af1d06089c09389491002009c0e38aa30bc22f6a551caa312e6283427e834519a92a8e44c894d067a13f466a4a0386ae05bc5d58aa3140531060e3808904152a8e19486a50012200479d4a0386ae05ec0b7800917562ff41958e83044e195c004819101ea20046bb81c91406058c6be8e11041a082c551808917b1280e0c880f5019a0f8c32b8651001220042a58009100235dc0e48d3904de033c72189731416283466886631882280a721c94b11323c344a64d399aee1dec30f49598072082a0bac175173a390a41fcbab01e214345ce8f2f190505be0048bab032225640bd88cb107e1ab47208273065209fc13e8b1f02c62a4c09680af125e175c0b74b1f82c23664159483f83220d5c4ac8ea702f6232c0048bab0c86194432b86a51a7220e440f8273065209f441f8e6902df05bc13680f9003a152a41fc9490b8a24ba41cc1631afa2c7a40fc1611e6905be067877b1022207c41f816f10713d1e00b800d01992d9633f8b649e83307428683e3084e13a424b87689e7f1b2c5e14f3d86523cee35686570ca2152c13581c91d1d0e1e1f18429070e102a797c54b0c3d3c9e27e834502d53c7e32c86ac9b8f0d146e34d97868a365a753c6cf06ae0c2407a81911b821aa4153816302ba29d42198ea69e17252c49c84bd1245398673089149def30b45f84839907214145ce4a6583da2992772c50f01e2307430787590b03) (ReplayFast.packedGroup 6 0x1c1a41ec5111d7d20de27384268d471a8c4a284b3124d20d63b1851a905b13cc23f40f7957229dc07b8a9a802f005c70b45b9970a2e2411085b8903314fc299865c8e3b137c0bb471b968e1aa2388c1d30c1a09ba382c7af0ae6305a31dc275131d00160028bab0a16086e36086c30c061824743401b8036086c2a0461780c63bfc048456b8ab606da26fc2110655055613b8154895f068475c42d99756291215ac2d90615084616f821080430ccc0104299993a06d42ad86a684ef007c00c80f284bf2e7431d84e884372d8c01180f28423045c0cdc63d050d04fe19e84ae800b253414c819b01ea061409f80090d521aac2ab85cd000a08841958bab0c72143460e80f1173a045c2a0854b1b0e0a1a002c6ab0b7a00140cd813f0d5203d42868b9d1292084453a891511c20ce4196834f0bd61d3c5a786e5091a0b2c4cd861703de2c2a108cb4510323a120e1c0c51b9d066e09f8005001205ec0cd822106560d5c18682cf170e22620dec07117a5066e0bd894911c20d0c605416782c632e41254147868638820a2c509186504fe14c8005001204fc35585bd169a0654465413f800a22ca056cc550072006409a4059881211d2002c94d03c6070c0028009068e2f3c479400582ce0d1c0048059000a02b406fc30b164d02b6110834701ea29640788184800b01646d386ab0d52059c1a38009164e0c2c00485bd06a21d3c37280ad0e922e1419c834701ea0ad40c2850d17562e744a480df19de04fc0a88dbd15ae00140b180c5048e287472a400581ea0d1c0c28165065a0d443a58735045e190c08e83c7052a2cbc0cd80050e2104fe74b89e2815b275474b89f881530cb4149405982ce0d1c07a818502ce0d1c59383390d5604fc1a8874b0e4e1d245c286a900120c2c05481c5015a27041978058815b059c1a38b2700120c2c35486ab027e02a40e2833906a21d2c3938749170a0cb402c40a9868e2c9c004830b056a29241a8874f0dca1d245c285bd0aae0ce441680df19de31cc46589f506a21d3c372874b0e4e1d24397832d01520ce434f89e3106a20dc2f5898f1d1602b412f40df9d2e27a202cc2b51756059412a85bd0aae3074078850d173a232c054805905a22ff42ef83e3141e18dc0a34059961e2aec2b581bd00b2037a054c21b015208f209fc167068e0d443a587350e922e1435586a90c860ce400480f513f228f41968cef146a04fc0c28255164e059418582b5038a05445858ad70ad606f402e871d0e0a051413b810d052504fe524833906a21d245c28a3d19de28d400489f9065a273c41e874b0b7a1a7c4f384df131e3a2c09f8273014e28241088163025e20b237ac0450495037e38d86f501bd1ac607a8347030915be0a88c1c8ad715ac2b786b092c30e7c03b44df867200244fc89e7131a0cb474a4245970a04fc26e8cc8847f11141b5845a82cf070c48a800911e6356c0bd8dc10d521aac2ab85bd0baa059c1ab82ed1756171c321889902be27c44828275129a20044a588cb0d3e199419882450e4e1cd436a8293042e047419581630c7215042fa859b039208fa122c4fd0f821c2439c86b71b2e39c41624167801223cc26f896102ce09d434f815f1922091447088cb131e1c220b3cc9113a227ac0b38a2e92c332444e289d91402059e10c8331015e059c65f44df992226444b5897312fa258434f8275015e0864198823d19821cac26f84d71e1127c619e83451419263e10c83310da91c96296855b1e1d09166488e2111c1070e3928ebf0d5616f43548643001209142e68d5b131e155c1108bab03860cac31c85410392152c5d8498f801227c44a68a1f1de609d4648894911c2263c06c87331c420c5c384870d0e6a1bdc1498e9101f5263e2f5898f1766349a122cd5b048a253400488f311322414465894b066233f2122cd5b048931ce3ad8ba507d2177a416c5570cba14ec1418c72864f14144164245929a091419388e098e731cc1954327864e2262639cc73045a058c007801f0269091600489f9141209d412243278e66086446542458d3e00244e789e71cae27e44c68331043209146cb815f064d3a160628162828f3074078854b029a051c138822704522f240138d690bbd37ce0678df29cff07141a284fd1b9639fc1724c0b929a3b2c47040c9834203220e1cc0b0655008617781c28037008400d80f28bd317a42c5861a9cc3199c25886989cbf17342ec8e009cbb142c2a08e010c121b12064c0c9049518fe31f8451050d394e177864a9c9b0a0c1724e43838a2e1a716c1c517610a16142832a981714fc012828693fb0bcc6058d9a8e032e245c285b884af17843574143865a38a209fc27504ad00163808143000a04fa4fdc41d183d27c64fd89fd13e219944ea89f90bd638b271dc35516412fe633882e687fb393439f425f864a09dc12f825d01ae0ff430d87190ace2fe212bc69f0cca095a716cb4f1dc22d5241fc83f0e9138a619c8e1185fa0d32701c749170a33ba67ec66519f926f603c8193137900ee106803b04252f3e5e789149be704dc32f85e1175933f619f82f304ea057c27e8d9b19a230343e180cf042e1cec67e82689b9317841354dad8c6a19f26c9c1d31759361e0e982709ab70c1c1ab473386821cca69cc44508b933ee3638dac99ab18d46b8867c992332444ec833f13d532560e28bac9897)))) (q (q (ReplayFast.packedGroup 6 0x32b25bfc1eb16fd370e3ae838e8c4b15cc3124dc18a46132261dc547076e30ea24dc49b187536e62bb8212985f0edc61742db86520b6a325c3f90c9536de25d84eb1b852a262f58aac95070cdc27b8afe87570eac5418a88993f019464f4a5f9dce07ac0f28a5e95072dac1da8b7687572a0c54683ab16e12a0e1d383af150526be27a89af1a2536d627b85191542366a6c6c4e708d9361e49d8949097224924d6c4f5135920fe41f8350824709fc2a581229b0b18646b3c6e50f09354e17e8cc89a8b1b3c6e04d27906a1d4267ac51b07f238a2670caa10a3532a62e58ca899bb0bdc664c18f19a533062eb86550d5932fe1a28cee99230cb47084c8d89e612d428b4c6580da363a04ecf030139313e1a18bb2981b1ba41a84bd781d235125e6c6071d192d9e1a28db8969b347466e429186620a4259ec4fd1acd2cce19f8c0c965b01ac6464aaf9cc639dc15849d7867e275a009c43b00251c4627a87110a2d276e19c83350666276a542c89d096a225a53fc4bf18c927ae55789eb160129ae5658970948b13d427b84f31315273e06c89ce943703647374a118a0a128241bc4e3106d27d64a984bf1251004e00985110d9e06124e8c409148921465eb885093630b8424f468b89da13ac4d840138c4e004a1c1c9f507060ec41db8b2887072cb41d58b3283172ce453681f71635046e2a082251e35004e00985110866046c5b684cc8237004c5b6817b0866046c21680130d8e062c1c1862f1b9a3aec345438189d622ba0c5c0130d8e1754219811b0a1a10b46c682ed14d6109c1f5862f0d5a062c32b82a50702093460f8b4d1b06386c351851b0f161ba44e849ff94fe2a1454549d18cfe27445a0835113fe286c5084a6b802610cc08d850d1b1a18bc2ea818b0d5a3a741528e31034a02dc062820f061e0a8c60f49f594de29a41d48a6a80272d9c00949f189ce11c2009c62d002526be4fa87c6935b36d428c471199ea1dfa37cc4f51a2502761708c1e80271c44009811b013906965e08dbd00e902763178215034a37bc313842d0a1a1ab432882a90df2058c4f88497013a36f459e471182f61c424d4cc4f084d1c463178627086610b40098511099a0e0c38849a789ea0ce41978afe8e231b1c286811b0d162f341378c1d1b0a0ca411380711922207c0b1468b8d1622ac5078a0d1b7a3ab2345cb39163629b459581f7076e269c4d489af135a0ce427584f50d1636da311c4f506722bfa2fcc4ed0be713ac49542a78a36063e1fc8350802714340bd86ad054a194432b8b9d0026188c2fc85f31d1230040c7820f031b300c18740138236143421682ed0a2205ec35686570ca20a9c15281631e8e18bc21984cd092e063421384e707d20fac04e80130e220c3c10786f9181e127c351851b0f161ba44e8835112191c46388822d18050636286840d09d22cf41ce818c892f007c00880cc831b0e8c24b8c1e8317062c0c64b7386722ab2229c06d08a52c7e32c8b1f1c0d26761a2899c825711340954a9b84fe2a6a2c3c3970b0d046e5b3811a96db175478f4b678c5a3c7a5a6c12d018a012a08dc6cf0235280627a85188f2f2d9c5b683ab16e5046e288811b030906360c7824c823703b4073850d0a2210cc266818d0baa033c309817117561ab45ce8b4d1cc63ba405380c514023954152811b08a21a8c31784170f2d32765b38a7f150b0ea45424b6787620edc5b34a1389da13ac50949df89da13ac4ef479795d229b46b78b390f2e2cc2639cb1b14da07c45744bd78972215243dce6302c521a61db88fc88a7350c6438c3e883713b4275887a831b21a4288842d083618bc229818d0426085403681a50d061b3c5a6c18501ce32440b144538822105c317862d083610b44348511086613343678185169a03c40768171094a321c639845287072f5c1c083830aba0aca648cb9d1cc5114e58d8ad1141a2c044e88453166131ce50688aa90d314444348433099a10b420d862d0c5e105c2088309060a06140b88b4d01e203b435684a5054a303c107486986aa144421984cd18e610b4316862f082e033c28886ad054e0a940b1818502e2029c7a380f1094a321c51f88ab13a221a2639c42d083618b42088b4d967a00440938b4c943719943348a1a986f24442568912904f13b42758826982f13b46ba4c0b8a1a0612009c013002a2f3e6bb86ac976713d46db4b6395d22c040f38a6c84fb09f413f8ef8969b1a0c0b14b459cee0abc156818b1cc52cf62748d530d592c2e1a2833d12152c0e09b8a2e831b062c0c64abb89ee1bac0b4412b84fa04aa120c4f7048205a255cc2e104dd2a6e32986fe94c3003c00680f2949330dc42e418d831a082a522c5591c3119be3378e4c945f13dc120816a941f283c25a84bb126d287e2798516838301740e048699ade21a2455c8ab097e22da507c945095a24f2506ca0d15fa2c0c0fb8a60941b283453781ed14cd28360f781eb16392826035806d1d61280605b8bab13f2090c76b49f9975638e419549f58ec614624f8c215042606945e08427013a058a4f5c259167927a644e84bb1129279e59d8a95046a2ba24ecc4bb115d275627b83371901274659c8a6d07622cc24e7c3411b2127160578d6e93830cec670499b818206124c8c511131b10ec0c2497d818a094a4b9c911097624624b5c8cf096a2322383c4f7066e) (q (ReplayFast.packedGroup 6 0x13162628d2095930cb456447b58b1e1ed271ccc0101b22952714cf051c1138860a881449af30c146bc4e1f8cbe30a26bbc13d1aed2b566cb8e6b1a7d2b3612c8aee95930d4c71447b5869a1ed434d42b795aa0adc5648acc856f0b0c15b8afc95ab2c9415b8ad49c0b13cc28c4e01878226a26fac6d30d5537a633b87589bcb171c35546bf901a1afa6f0c6730a05377e110826d06560a041418533016e03140134d958342082a6c1c5ff0d8935e60e283ba956709b438f826883e72acc0f983571af209247404d79972a3ba43564ab3972e2e541108ba1049606a45598b2d01d203e2559c22104962ea42ad8e231756152c5e2806d176107ce11081611cb20caa0f8c1f11af207cc5594d7994b607dc5714d1d84da34740ba4b93827a0bcc333833d172535de2588e049ad336540b54d0b8bba37d25c5c3371716286a654c229195133de32c8e3d1e3d33d6259851a990713b454140fd8df603f263ac57b0d81317e2798b8e88bf192422f4c4388a205242514c37803e00645a24c058ce619b40824c0189ee286a5e7c12f1ad12f2e1f185dd174e032c2148d0d08152f261ca8a108a2b12b4222851518ea117a299c2210a652c261108bc50a6709a45d4853304951af611080b701d234d2281c5070d79086e281821a857718243018104856f0aec15b8b0895932b5415c8ac88af715ec35585b1012d2e762d8857d02092e3e27585168abb078c0fa8d9915d1010e02189d1071215743564015802a2e3a091c01502452d1600a8b44955f00545574b4d802a387a08dc01502352d1e00a8bce965b005473b487b802a21ea4fcc01513f11c6e00a871a951300547314a87802a397a151c015054529be00a8e5c9377005479d454b802a152a3d3c0150f4d26e600a8de4934700546f4483b802a3782419c015134520a600a8f288ef700543bd4827802a395240cc0151cf1205e00a8c8290270054724480d802a3802404c01516991c7e00a871e8597005416545c9802a1722402c0151bbd17d600a85f4900300546c147fb802a35e23fac0151aed1fc600a8bc88fc7005468547d9802a33da3eac01516591f4e00a8c048af300546004541802a2d1a04bc015012d041600a8540804f00540134093820a024a017c02f1885080e2bc82031db11f4601c81628f9f263c3a547cd8c5e16aa3cec03d193d1df601c8bf087ff058c2378471008615741ff838481330054127824d01322f2a337c39d18f102f60ca823a8167005405e80b28a7f22a445b82fd114914e661b89148a6700542ad871e883300443ce4365802a19bc3d34363866e28ba1b0c32d19e900761808350802b00544dd8800802b2e742868511002a00740c240239a4e3ce200ec7f113762e742828435099500560bf817b003a00541b283610a7100764dd88010a661f4427687cd002a0074011836301e6317c5b387d486c726ec40085330fa213b454387d3002a10641b18365178a109c3e7850b06822a243ea453d8efe146a299c015137620041b283610a6613b43fa853981961774205453382f626ec400853318be204c29e877f171214e43ec453d937614644004539883200545e280cf1b2e2032299ca87083214f429c853306c60d9429f801b084e142c402880d0fb23bc43f1467b86060eea278c4f518c10eae1a18a8882af1b2c3614025860630fa00ac17f13762a1c29e85331052177c35683ab1032190c35586cb1002209c5ce84f1004a007400a8023019a05ec1aa81630a0a146408e82a10992055c3fd88170cf61dfc3c082e7170a1db44048b9b0ef920a65ce89bb075610a428284c713710eae1d58b9d1376200429e853306c6009400e801500462a1c2ef86ab0d5a05fc066817b02c614140ab84690ff619ec3cb88178a7a14cc2ef883b1052205c2e28b3a8d77198c6da43ab973a26ec214850509960eac35d481d9d56079c0fa8b148efb20cc565881c83e30d545758a6f03e22c7215ec355042907a63be81e903ca0af270ccacb15423492389c0550e2526ee29189ba83d32bf40f48b1c9c2f04d40b14e11867e2ab2701c3371e7137be19a834e9b0b361428d4dcf868a1c42409c4f509ee204a20cc41917391fc61d584350fe10fe61fc834c9a5b1b1c6964a878d9e0d5c36786a902fe2a1c0b185330a7e31341d584330fe133663248b9a993b17543534c478d9e33625bfc5d51ad52da63678bec8187030c0b14a7d867229f2543c015004635143678cd901992a06181835694fb0cb47018e2894d31b4c002413f84ea0bcc333813e947b09ec18182ae944709ec18182e282d3033c0b44a2186861c424ffc339176526ee21889b987561fc23cbc9b916610eae1d5810b002a0e9400e809107570d841b189bb0f2e0e9429c85330b4a0d841b189bb0f2e18bc1d547978f2e0ebc1dc83b516d126ee5108a230c5e26ec4ff4a2386c20d8c1d549bb86c60d844dd83a7075a2a024ffc36306c227fa510c5330a720e94510836106c632742d28a8a944314cc29c83a506c628841d383b30b4a2a1a510c36114d126ee53e83b3150d0aa615482528c97192c28d46bb88521fc233dc5390a7e1aec33d47fb901212d43fd49b9968211f456849ab8b6216d413645358a5a14d42ef4717805a07ac5bf8717188d164e4d589bb147a164c51149ab944226e42c789aa944316442ca8a20871f15941c74cad808a) (ReplayFast.packedGroup 6 0x20943b28ddf10151d963b287ec88e3112432c8131098611c23b2c825105a202c15382ed05ee0c043ed87e90cee203c6bc8c3f0fae1d94581482d854e20ae17e87e6904b0d343fc480f8cee399a3f0c1510fad1dd628087fe8ee30d7c1ae815f09ee322239ec4510292049c5f1457d8a0211fc41884ef105511fe27584ed10490d361a6880680470ce4011434d8a021ffc3b884eb0fee0d3423f87e70fc214043ff82fd054d11fe28087ff02f62d843f687e905ee0a9a1a6c57d0a021ffc3b884eb0fee13b43f9835b0fae11fc40586cb069a1f9c061c131018606121a6c5010ffe1dc42be835b08fe202c36587ed066e0bf4196834d1cae1d422bec5010ffe1dc427587f709da1fcc660835906b61aac3548bed0b96193c3f38105101e1f5c23f880b0e7a199c3f486bf0afa2ddc2338b6a8e7b14043ff835f06b620b43ba873d17261fa433a86bf0afa2de2407c47705b2202c74587e182f61fb23b8c5010ffe0d6c1af87710cbe1f823b8c5010ffe0d6c1af87710fc320b45dd8783143d1dc628087ff09e611dc3b8880b1c96201c33387e9100e1b2c3f685010ffe0fe43f082ed05fa1fdc3f3827b1825200e57f831919111dc63b8880687f30d7c1ae851707f21dfc18d831909c115662ac8c6287f30d7c1ae83f906420c8c6444559889a20121c4cf3910290b262858c748087010c0b18047078e0e242ac86ac837706ec16447e189d61154280835906be0d745c784c90efe1e043b6845d08b6047432181630d5a27445288a4f09c114060c185008ee31dc41908e888ee31a7c1af835b06ba13e433187708fbf314462c81628f970e7c04845018a021fb227fc4ff1cf111ee23d8d9a8ee716f46fb45018ee6140421b88028ecb0cd419b880e8a033a5c3b284ef1d3a1d9427787f71d2e1f8419b83470f963a1c4038ef10a0211246ee87491e721f7a74ec4ab0fee1304745ce8b100d1d961ac8e970d3e0d741af87e109fa057c270876507e617146e187c11a821d243ef88069d2f086c4054e958b7a3a3e32186ac9d1b0dec6bf4e8b86721fe4744c35f06b613e43318f4519dd1f860be87d68fbf0d4418082f70fbe1f843ed8e430fd11f2e0c087ca9d0f057c34f84fd1d0e1f043e48dc30dd213bc40387f90fda1fdc53e8e0306a21f9c3ef82ed19ed3a1e1a2880719de1fe2742c44f057532fe1f48c048db3199c19e813d0db11dce21587f288ff11fc3b98cbe9c6b142467246f582c21bd409a459f8346167c10a4d058486382a659ce07026232cc12182aa96c32d84703827b026232ba5b0ce0704f60c147418c0301362d84151812a995f3c7c32c8e3496c309ec1828e8319fe009a58ac27b1a0a0ac41828cae951f2d8454781eb162906760ce853e9cc70f8c6608bcf09d239bc2a58ca9089a04143bd8eb31e2a0e840134b09974a0f8c28680f1183a13a47378eb3089a152c58480731e29397e2ea86c70d55370e1ae835f0e8111fe26884cf0cc611fa3d1c64f0faa152c348461b8c361e8c69f4b1385ee0bcc475499791ee0bbc48c406f80de1dda4c1c571005e370c3764373806a0dca12bcdcb1aaa0714194865f04ae09aa31bc51b0a3213d427b89970976260a232c3e30a1a13a4772842d01e2307436986ab0d52175c2e586370a96041478a839d080e11940b14a0189da280252ec5d500261aaa0f3cb1305862b6a0f2c1e514ee079c57b41e583ca07ac52e4bab9d8e1ab2420c5b110811f8e5d587e298eb2eac63a4ddf9756397a61ccbab1cc52c265d58b088d7f2eac35f4b9d97562e7215dcbab057530165d58c048af72eac2bd421b9756086a5a3cbab1bbd02665d5809881672eac059436597560d9200acbab0029048e5d58122955f2eac557411b9756046a544cbab168d21ee5d5887a84bf2eac12f471b97561c6a543cbab151129be5d58e8693772eac54342a397560a8a4dccbab14dd268e5d589ba8a972eac2a547a797561e9a419cbab137120a65d589a2904f2eac419480d975620a23bdcbab0ef520165d5882682eb2eac0ba4801975620322e4cbab0b911fee5d588048beb2eac2fa47f5975620023f8cbab0ff51f665d587f48fab2eac3f846df97561f622a6cbab0fa915065d58540812f2eac04b410597560412013cbab004d0dce1b9854d0dbd017602e8c38987b30f43544afb865a188a570c4e308e5297e52f8b0f15f2079c53d481d903a3aac57081ef15f5302e2808c0a9d0304dc7984e798892130425149b1834635aa348c1c701de09ba2a2cbbd136107062a28691038139de152831c9ce30a046a34e6f8896318a24dc03109350046008800d02b52a2e2ca807f097a2a2a584c2a318391f8e110826903a22c2450e87e2961308845f38b089cd70bf41fc4de586520a0c5594d77867a35da232c4e308c935763638de4988714246214c37802230da410c1e310411a5e00b869690770cd46ae411b9076046a010c32d00411c962a787249adb02bc6b64e638a0e30143604e5f8a0e31d272cc44909862f221c0c4ed115a39641c088b098eb1b2c63a815687032e941c04e5989da22b427588af175622dc6608e5d1172334c3bf8b89180216cc4518e59114d397665f8e570f8d39663ac860f1952203272bc76319a51b2609b8c7887f30fe428b421b8d92086a054c2ef04ea02a272ac4f519b539262768e3d865a2bfa690c4491df5))) (q (q (ReplayFast.packedGroup 6 0x1f844a2879b086224823cdc21b128e25c43cd8bed126d1f8649684310436251c4a287e112421e6e10d817d0fd2163c4b88937112e23c427e861b065a0bf40a185e1171a35a43a4874f019e04dc5c286e51b36378c32f86650b7a240c3568bcd0f3525c622a836b097a010c4b847e18fc224840218937097a0dac4b847e19e3e196470381310a4a1f824f0c94310ae056c4f0815b0436251a4f0c9e11de2237a4f0c17d112d045e08b826882b7056c4a047298e52051a3cdcd930a81056e0ad842d0f3520ae19784d28f3720ac489879b13a60ce43c586e91e722322415c15b0f36244c42b882b13a72804496482b8baa1e143c586f70dd220ac0538945028623c407f807914b920ae4a2814306a223c41808e9311611e6e0ad879b128d1f9e11081908f3733ec0c245ef818a009a2c5c58b0bde1e6c61741998b86066411d4197832e066436d472d8fce262a000c0010045156609b802082b7056c4a044018a1e2f3c6608e6f0ab20aec20087a488cb085c06785e11055056e0c2891302b6274c4a1885711921364232892c8afb11342be44d9865e13b405785c513ca375c26c83f70ed61ba439689e093cb0cbc3c0878b0e4e1ba44f0c5c1063e3ce24e9c91310ae056c4a188df11920cd410c832f1e721d2c3a887270ec6170428d87f31259188e1138a868b8302bc2e2823c84e308841958a711b5639b471185d90f4e34720adc9410b821acc4e9818512260884496894709da188c5b9832d0bc203c460e88f104e201c40ad49d3830a2f1c2e0481b8bb2173408245c18b822502403c2d9030917062e0891312861b4c4018bed1035200e50784c9168517064898857030a250c46f83350b82201c4788945065a0bf4401834e900f2d8413d8c030d12283c15382ed1dc6386c12887a48b830cd475289d311e20cb41a7874f0ea21bdc37287630a36283c4a285c1120600844038ec093a70a244f782ed061e0d44153874f141e1bdc3728f1f1c0e16f4053861d01fe162403c8e269037177440d89f313ca27844e984f51c9127ce4f9832d128e13d43b849f393ee27cc526c4ed075527be4f7890290070a9c3a78a0f0dee070c40388030f4928ee4fd8e088d130c140cf827b18063ad467f8ee30446049c01345c18cbe1a246fe8e088b1b16342e0861c940f17942df861893df251417b88f119ee283c153496f92de27bc6e389f6939b163c30d49cb98022e243bf89c789ee375a4e1c5eb0c350dfe1bf847490370ce440d46cd9396271c4e689c309ea3862295c6cd1aa10f861f0852a8db71b6c29549f19476281c17989f693a3164417f869c83ef07dc53246eb89ee1bac60049c18b8a20ea3f4c339066e262a36bc3370fd1008e01186d68017008c005452b804614aa3c6c0230f191b6e01186da8d37163c34d497792d226244c3898b12ee17ac77e49b594aa365a4d0c6431a6d25c6293852316e120be4018c1e90571c74704481b866a279240ac2211b8a388c53885f51cda3472405cdcd1c4e0c147524807819e03b407380fb0faa38da401c2a31c361ffe1f58f208ff302bc41d415b9cda2e5c0ad47f784ea27023f9c4290d451fbe1bb84cb13e11fb64da8d7513411fa619989708c0318045d847e792d20eac4c341b186aa2d4c0d88af48fc3311423a47d78852132a3b8c3391706318208bc1170ee11dd619a8afe8ee301c40ad42ad85ee0d420d5c1ab055917762ee8ba707c62f2c0658df108d6102a3b2c7d31a691ae613d83051cfd1ace1108d0a8b0306540fc86851a6e3a44148457d8252376a280c603187111fe2278640884b0fa427444239c12112428784250f4910062c08e0887f303040b143f38a121fd40bb40238a02008c3ff40a9973e02a21adce290f4905162ba835f0b4d008e011814506b50d761ae8d0d13a2058a1c4c0b9018e009a1b0c6b90af50d7e2a8854f0d590d361cf8a10828b201c011836114a20d7c25587e7069a1f5c0bd87ed06722b243eb84f50d662b2c32f87e90fc205121a6c023097e1fbc22484f50d3e12ac0af8345174a1fcc2768dc30f820d321b0c807096a1fe21afc4ab1016201c25f84b50fde1fe42838ddf14a21fb43f3882b065a0d7c3eb84f7066e35a409b8d2086bf202c283844909d212ac1f5835f072a38d21afc14f0fea1f54746435b8fee12ec403434d9c3e1aca011c34d00461fe21accd450309008e3b28775004605ec3eb869f06b22e943b884eb0fed0d663f9869f09da1dc2011c7650eea008c3f6835b174a146c19c811d0f021e2c3b686e906b22f2c1c4435986b20d7c275845c86bb011c2118d010d590d6e27a869f0a020d641af835b06ba1fcc27685130efe1e04270874307e616f435683c7149e29342348c3080471fb43ba876506c22e946f8833902c613d434f835906be0d74011851719121e043c5876d0dd20fe4356864308b60e221fcc35906b610242008a4f090629321b0c76506721dd427a869f06be0d741b0847f10050d863b2877514a20fe4276882f06c2206a1fcc7650eea13d41fc882b100d008e275857d1be2008c40a4a51889211c432c8f1f0262381c6228472943f19e42a049d193a21ab2418c41f09511d9628087650ffd20b62618c28901f058c73286ac8ecb201c3b284eb0fee1d94276880f0fe520962fb8de0901f2e9441247db8a0e11243fa8e0902ee109621284a88ecb) (ReplayFast.packedGroup 6 0x1b74623894102b61b3c6a2885715322d0c4b580af125902b600c800d026901660ad80590d561aa42ab88570306001409980ad02c6029c3f0811306ae06bc5228803080e2fb44b8830d0f0a099437b85df01f6033c4d541af82b63cfc089405982b6060c4a087e102b61b2c5228355015a058c42b81af112e016437f851b07ca25c202cc8570fc2056c099835500b21ab405681630d9606bc0ef828f053e0ddc28d83e58956283c3518ddb09c6398a1bbc77f170a25144a3831d9596240a14fca4512e2125c3bf8cbb053d0a3e0b181af1e6a195c19489e1018e048a0efc1f30fcd06be053812f825e225a02cc857015a058c0ad86cb0fc22914352805906aa16f405381af112e1bfc0ef40598a3601645074265814e032c2ec824712e20cac3c28ba31bc9077e3f080ad02b60d54352813302c63664159889710ae029c36585bd035e29140c1828f0d0e01643bf878517122e1437b80fb019e26ac0ef840915c2398a0efcd991e8e14d42ef81df06be262a099c15b02661aac6ad86a910ae060c05681630fc225dc132428f8196091c4f04265800a155c13288030c9e101c4f18813048e14d2099c7e102b6215c056828f03061b2c4a081330d5a29140b180a7063a01042af81b70196090c4b8877f0f0a2e1437b80fb019e0ddc71c88df14b2278a1bbc72d14b21bd218ec1830d96250409986ad148a0d540b180a7112e38e418e88df06ee146c4b884ab0d4602e4063857d1882009a1bbc7850dee03fc03c820b03922f342a0431d912e13243cd8b1b157e2ba428d828b11be1dfc4b78be113ed0a3e42b815b0fc202b40c186cb128204cc1aa8f1f0f36146c3bf8b89170a0a3c194829f970a225c4a289471596298c481428f98061bd44d187e882671a942de83550d96058c0538183148a0a7c1478133063a01643c286e50dee03fc03c82bd0b1218744a140598a3625c425580588267060c0b186cb06aa1a9414f828f18260acc099855b02460992147c5bd014e13243cd851b0f021c9c1bb831d051d0dde1598a3d032608ec366429f8d961a941aa81630306032c123892106561e3c14089e2851f0acc55f8ae9167e0a3c4784265880e24820d7c969025f38e446f40ad82b6060c42b8161022602b400286ab0d52155c36e812f12f62d0c54c8c710d4625ac05784290a6a26cc51485a71a7904be0ad8113015a060c35486ab0aae215c0028d5b0f6e0cac11387a3100502b64bb815b022605840c187e110ae0d54132812f0d4a25ec36e8cb9035e02b432a864f053e250423586551972291444b86ff12e21464205838107ce0f943ea854103aa07a43d78b911a9d0a7e0ac87b70cfe0cac40b82270faa075415b8902815b1e6c0568b3b152a2ba46398235133106be0048e07112e1e6c3f6829e825f09940ad835512ee044c0c187e110ae1ab414e8985035e261c0978941148a225c3f684ab0d461bfc4b885190bae172c1bb838108da112c08281d303d21ebc2ba8d4e8fdb146c37fc77f1072251a097c183128204bc09483550d5a0a740d781610fda12ac63886a308522504522867f025e04a42de853512e2278c3c28329044e1b9437f88170faa18646c483990ef626262f088368fdb060c4a088970d5a0d5428d877f17122e144c484cb0ef610a44d585350bbe0d7c4c58ed905ea07c44f883810fd9262e0f48ad5136d261e264879b015a2c6c59f8ae918e60a344cf498582b6044c1aa82650d5a0a740b081831c0e049c09684c90f3634cc4c2429d82c208840f9824b1ba21a3a132c15b06aa25dc08981610fc209943528ba91afa0a740e2820b041a2d745c88d54853b09943f0815b03060584089897706aa1a9436e8ba91afa0a744c3846b0c9e19543db832b102e089c0e487d5041602246b049878f36262c14f8940853b0a841958bfd044e0a7214fc9e70d990a765448a870392082c10680630ae609ba132c15b06aa25dc089816103061f84356829d1c0e04a4097878f0ad609940e2820b16ba0b8c6aa8329050631bc135426592821ab4703812f0ad616f44c384ab0d461ab44f285d706ee11b4132844b102e072414f49e593c6089c2da87d50bbe0d7c72349878a361dfc5eb87d5038e1a444c385e11b091e3e5d3822113c638b452c8be70f1e31bc6aa49e39282278652289710efe2e1437a8701128d0a760ad835512ee044c0c187e1053a1a3c343898b838a262c109820b06be01140db498b96ba00e469882e28d0f1e6c26489410cfe146c3bf8b850dea2c6c59f8b4113e2371c3438a0493132c6c5748b3f051a25ba37ac98b14d62622347c221000e1bd214ec15b03061e6c26486ad0b7a0d544bb811302c21f8442b8009024e04b44c2829d0656089c5a281c713c2146c3bf8785130e1b9434749e19b9628240328ed28d1f056433f861d056e1a3c5024987970a2e244c38ad51471261642b8e4517ae1dec5a28e9b1da525ee110816692ef0b240ad411382b6060c3f08857059225ec4c284290d46146c3bf878517121b943f48976803f007c0898cb492f7215c0ad87e103060b244c289218e5a291449089708e5b25ec276872c93a704a43b287d4930b28dc51a89e31de226124b8c9d30a3213b45154969948a261c4b48cdb131524863bf8b890fd3300446f47e182f6056a3cdca0f1281056e3cd843702b51e6e0ad842b1286056c48989e1125a)) (q (ReplayFast.packedGroup 6 0x25f6127855b049525ee52f8a1914191ede28287b7065518fe31f832a8f972f243e58a1092f3113c31f8b4c92b3052c3e98bde8fb7054c0a585ee8f6f18fc24f84a3073e2f4a3cdc17b008d1c4e78b8dbc815b02b45e8462b92de1aa43558de10b9a1f622becbeb1b6219b415d45618a0e354229fcf430ef5109627a8daf02850d6e33b835a845f158412941e5889e18aa0efc5550b4906c62828ea10c0618242a086ad190a206a0d6c4490a0a03de3368673103610942a086ac817714fc05d802680fb0cb43ba404b844a093a023c511035a011c0c2850701ed011e2888185035a011c51d86730cda1e940768507009605842f78d471e860ca41f48c0510361ab42af824c809706b40238a3b0ce619b43d280e701da21ec4bb881b180a1ab42af8252808b093c12980450fa5011e2888185035a121c0d88395074a15f4088804b07ce06b4288807d0cee06141178bc703be3a940968039008a011c18587ff161a2bdc5ab8b5b14ee0794389407d836215f408881ad0a220614614844f072a077c704812d05760d7c03e41b18afa06b428887b70fb619b433985c9030a04440d8879b03bd1f6e3638c268f6f14443c7c5dd088115f6288895902c50bd627b8c80809714440c281ad0a0e012c07bc44909d2070c0ef83e907d604a43ed880f0caa3012025c511030a012c0d680f709561edc3d28dbd036215f43ff830b0f1e0bd23f6ce8509d11ede0b887e9018a058c0228e290cda19cc4bd40f7809606b43db87a51b7a06c42be87ff06161e3c07b8487890e124c2078e088f6f06b428380ed0fda1edc2f747ed8a361e2c37481ad00961fb43ff835112f11fb60b181710a0e3a8433b87ed0c1220c40ef844f008a25ee40d825292f306b40b8851b0f061ffc51d86e30cbe19b4339881b0d5a190c34c891892ef173465886ac92e301b4396404b8a22012c0c2496f90661824356881b06c211fa4b5c50718f2109c336867307d2206c544404b8e7a177402181df018a06a4096878f0095077e0ef88268fff25ac3ff890905fa23a24b5c7ff11f525a6022816292b306c40c243e787ce21523ffcb13132d14fe29f802689070f8c24143e789762172024ca1700920f6a0fbc1f7151d06b62888185035a1cf41f387ff018a209a490c4cd1b0212843de88368fff1ffc0b140fd81fa146a3ffc511030a06b439e812d100a14440c2850907ce05da3f0ce0b04951e66316824e87cf06b428881850e7a06c40a783e6892f0d0c4eb40a5829e1fd43e980a487cf058c09683e50fa60a8419541b1816e1f820d6c4970a2206140d883e7035a30c40c2850907ca1e6427484a919aa10446de479987ca35c4266844f10361aac37fc4330da506b624b8511030a0f9c0d88c1d07ca35c40d68dbd01da1fa437f80c5062207740b182e3008a3c1a0d6c51107ca35c42848cd51886128c252844f073e197440d872d035a25f21f3c1b1183a14240b283e70956130c28d878b0dd21d6c1f4851107ca15041ce8d810cf21e645dc43e7889238d45e4839f0eb60fac3ea83fe836305440b881b1038605941f38bb88363053c0a481b08fdb114441847e9900a114420f8a108fcf114470b407d80fa00e41ed479993b6254c64888f88df7146c37d80fe892f177424b453f8fa61e6224bc53f09da125c0e184490a22061428484e907d60fa43fa83e50a820e7471a84a90956197c4878ce10df114fe24b81c30a22061429f814903bd14fe28881850a1205dc24b84490a2206142848c1d0a7e20c420f865f1c6a12ac62788d68fc303143fa457d82921fd409a857c895f0884257478f818a1f42396c135004e15f605b81628a7f107c3c744978a22061428483e50afa1cb43f38dbd19aa14fc24b87e08a7f003429f47e786220f946b881850afa14240b880ed03ba14fc4028451083e12a466a828105c514fe1f28d7103ba0c44062816318aa011468b8a5f0a7e2c9a396c51107ca142437f8dbd19aa1cb424bc4510292125c621472d8a220f9437f8dbd061635c42be872d0fc304d40b180b707e51bfe28486ff0f6f114420884e88f370114129478f942212a4255865f13fd1bfe1f28cb11ae2201437f86f50da6025a396c00d018a06845ea895902c51bfe1f2850902e2201437a86d30d56176432e844f10611bd62ea86dd818a0684129457d84420f942be832b1976052460e46cd906e2842351c51108811a1e2278c288c970cb472945ef816e17ba2bec22117ce15f4369862b8d521aac2ec865c8afb17545bf86ad0abe19722aec5d51751138e4a984bb127d0a7e275829e892f30c4254446b8a0a2844615849e8897197c2f08c7887cf24fc48588f912a612ec177832d0c950f9635486ad0baa1b4a1bbc4eb09da25e214fc4ed144d0a3e3248acb0cca0bcc5b742658fa60caa0efc805029e06c63fa87d30ffd0576288880282673ad467482b2825f067c5d082530d4a3912089cc7d17ce17d4135405982b6016436786a9188e35140c18113025e057436786ab06ae190c6238133150223c445888c9035f06540d84133861a2da4264879b14da22c42ae862b167104be0ad80590d9e1aa43558113025e0d5c73b8d45188e125c0c18d5b0266026c066803712821b3c2e3862b041e072438d8802825f1f840ad8113014e060c097885682670c2465e412f825e2502089c16302b6016436786a90306) (ReplayFast.packedGroup 6 0x298413b84e90fa617e4410804907aa0f4c2428a0d187e25c2024c433072a0d5425287af028a018c02447d392c2255a3d7c433072a2844252844f1e0619e43e9881b141a319c356444b8ba210cc4908429072a1e64023835500361e6c3d7881109560f541e98a0d03e2262c2fc851b0efe2e141a3899712b6366c2258d3e9023006c2e8804706aa1e6421989210f361ebc1ca881114221294366844f0cf2331c60c86ad0eaa3312408c1370fb6054c4c4881093171f6c0a9896912b1258627684eb144920461158ed28f5f10cc28281d910223af450683d3028a0d7c3d78e0092af254c47283ab129d248636580469043208444488d5067a0bd2410c6eb10422232408c43303b227fc1ea83d314191f4e1eb8c9303d1093e40d824e8f331744214801b0f361e3e38e898a8f13276445b472d906e30a2052cc1f02920fcc1f580a48e4b169c2a7c54f10210e6e1cd857509491c76276838112ad18a62838ea0894705c425145d1808e1444367878e894729843b38edd00d6300c7888c1119d9114645a88a309e222e21a6cc0f17aa0b9e2bf8c78834301a428287cb0b3e113c490413383423b7a08dc63f0699006e099801b00c6046c530827705072ffc60880f3174202843ad872c82371444099801b136614240b8828305ce10cc0318091034200dc12985d102350b9e141813302e21424288801b00c626cc2198091034200dc1298629136e3b3c1734283826605c400d806313660a0c25184510121168e33c82e888a31144251c1a1006e092c129832905c607342ec87548507006c28889b3026614240b88283011a1146413845107aa1f2a141c0630122068401b82530e4a0a0c76682e797823602141c789136e0e745d78d80803704cc00d8511008e1b3c251411b850619c433c811a85073604173839d0505128e5d2844902f6141422084c313c20e5424f8bc905be3b74195414b93ce052c6c0401b8bba1f4c09980471366128c0bd8a6104ee168c38e87990b3a1d545f38c0312ee006a3ccc9d71b9a1cb238ec35f13ed168e13b8a6100d63b746088ba10e59128e3e98133008e26cc3b384a30486067c105806d144d090e1ca850504ee26140b18c1100da275c105859d0b42090c4bc832b033612a2251c04713661f4c09987670a120f0c1ca882708a228442548da907a6084a1a6c50509460d340cd8ab683bf141475086771e09052e6d482130aea077a099c14b174a04ca01cc4490072167c048414b808e1b3c0224039807a00e42374045808a04cc288814a8b3f01940348ce48297052c2618440829711240a580370f96019404883cd02c235fa0a5cdd3011202344e98162808b04cc5d28133008e26cc28885a3008a167c0a587990c5a18bc1948253042606840e681cb023625645fc414b8fb627c40e58960808b112422084c30e3a2f24614859d0796054c0a587db0ce2206c0228d7e8b4704cc02389b30a221f4c26189990b461c724ccc4c308921c74614859d07962fd419383e90a8236323e9c0470d9e1a8a36ec8891b36239a343c00f13e630b2099cbcb02650f0e00681a1144d04ce02389b30a2204cc1e1868707aa022404689f102c604bc60a87e70f951a1e2668dd30c5a189c36e8091193e01a441b87ca87870f0c343862d0c5e167c36e8213039a072c4ac89f10f321d56194822505ce19c408246878a0a0e5434383d3057a084c6e681a1034607340e5895913e21f9c254867112ee0412343c3950e3a16742d086870eaa089460189768eab184408283270ce21392343c5051d4219dc34382ba8e3b267415e43c38d9e374a099c5110e3a04cc1ea84cc826726cc099862f0e3a189c21983c30a0a20dc4cc84a1185a327a1e1c3c300d22f044cf471d8266189c31789b30a22084c5e08f2b0a0a109c41b84e503c21282099c511008e26cc220839502660f541e982bd042637340d081a30e3a09944bb8aa718f2208c66a863d0ea909960388bd50a6e35c41328bd30eab2ad4356471d88820e54282875500e2073c4bc84a917ea30141f483268267144422083950a0a011c4d989ff14320f5c044808d140a0584099871d17f62f4c228832b093e090c767471d82921f4c38e4a198a2211044ff83950a0a26cc50c816100860f6c2ce85a1026625dc4bc8105093e18d40f08d9d0d592626271898913d1289e15e820b0b3a2f524c4c46b131239f250cc511088227fc02389b3140b04bc056c17b015a058a4ffc395094a2f245fa883693e727cc1f949f783460af2099c19f0265279e5e089e693e73a946ca42838506046a38ec71d0c7e127a4f8c5ef02c227be0a58e708f1306844db878904a5279e6dc81df8426077c10549e58426082c2aa8bd881331f4c04c49e388a21f4c31f49e182aa2f220f5ca6d163607ac58041f796362ce40f68b0083df2a3c0fb8a7b03de2c3a4ebc06d00c6084a4dbc1a10419012650681f10b0a114c024499d933a084a132cc1f02920a1c132499d8a0a0e5421483db196e112467281e1185125564aa86eb133a0bd24d9c355008d268e0cd87ba933314240bb814f1332084c4cfc20d034202424ccc50903c2069424f4997913e1bac47341d99782350c67c81d91a923aba1b8ca75165e0dc4562495d91ba12e446c495b977222241d5889a92ab25744aa83ab12b5262e45186eb1109261e125897d1959261613b8a610269))))) (q (q (q (ReplayFast.packedGroup 6 0x12e022804700320c1c3cd80a100c62ffc0658c1112fa19e402540a18f36011453080cf008e006418380070416084c0d18baf05d204dc2a680a10eb6106c55d884281971eac174813317e101ae3388e4c809701ac33881051036012a035ce4d0f56093a00cc79b003209dc035806d04c23c4460887b717aa2e8429b8287156901ae3cd801904ee01ac0318bff18222e84351815507aa046a035c9b30416067c351879b003226cc0aa8e590485006600c806b1782323c76680cb026b141463c83d51c01032e03387de819300dc3e8406b80321a8c4d9879b011202341ea83d7041a067c4f18c291792044403540bb86be169200cc6a3072a14144d980470a220f0c05d8999019227fc1a683d30032073c15e871f026a068c4bc84a91346058a064c3c300e2289c0cf82648177011c4d986a30786144410582130346067c2ce899912f20f4c4ff8c29182a01ae10887bb02c5006e5398b35160e2c8c560871716a1001e023806b00360d5c05d800704420324065830d18fa01ac300800681970d5c1108dc50f5e0a5c53885f50dfa39b440440c997ce388c18640bb808e006c0358357000e18046df822103fa071c37e8d6b0bde0a142e44007808e006c0358357044208bc0038df10196261a003c22f008e006c03583570442032405d8df1000e1dea05dc309044203242d68bc517ee02ec2bf81fd050a1744082422f871608bc023806b0036088419580ef01d20d5c1e683cb0fc20c321e6c357044231f420e8bb0879703142f789f905020c320dec2210c7e03c40de832a8717011c0358221045e03c400d84af0ef60a146ad8357061218fc0778bc30a0a1a8c1ca841d17621c9419542d78d0a0e2a0dec41f037908be0358bf700362f142bf81ef8442052e3e986aa80d701ac214814b012a01ac216806b085201ac0f783e30a0a006c2888aab01961334274841d168608bc69d895d1b0e16f472a84e283df006c03580cb1561052e035842900d610b40f7806b07c61414023801b1ab614443b38aab0f36185c0a58df1061226120f7c06b07c607bc6ac806b0852006c6f880cb19362ac20f7c06b085a1e6c03584290a22011c00d81ef07c614146ad848d0f7a2aac06584cd1562105477b84a483df141436185010bb6068c0658252822302241ea8bd10f9501ae023801b00d62a04088879b091e07bc04a8ebd072a3c0465286cc83df011c6238047003601ac54085050f36123c69d834703de05543518e59072a17e431b84110efe265c59e895a83df14443cd80470036123c69d806b150204440ec8ab1064e11040b084e7081a0b5c0f7878e85af0f4c1e586cd168611bc09b898883df07bc682881c85a30e5428283d3028a26a2035c68f02221e6c1688a611d9210cc00d848f008e34ec067871d14c20b5c1ab806b1cb226142fc86370f0a1bdc71b80fa85af350c18687e685a31a3c1ca8111091e0b44652822b00ca1b32168c68f091e0e54088879b008e006c55882d113e21f6c1ab8c7905ae01da168cab1079a1e3a035c06b05a21edc55a8f108fcf297c50b8a0c879b0c340ec897a8223006c023811104930c241ab41118d1e10cc08840ad8d56176435483951ab634ec12484c30cba335431c8c7918d602b2124c6ab072a1b3461481e104222ad2088c68f008e006c6ad879b022205542828e590822079427441118a22011c00d848f1a76356c3478327072a139c1f583e90d520924044808d079a0f5401386cd185204446bf8cd484931aac2ec86a91562091c12481e1098630f432e41e1872a14143668c2903c229bc2ce820e8d1f011c62386a286e30dc45a142d38ce219e4169409d872a0274347471d8e3a25523e9cc3d1035123e20e848e8f6f2fbc608824a8f5f38341ab471f861237322e8c2251cb5123e24785b1988e011a247c01b0f5e123c2b986110b621aaa247c7af091a3064023801b0a0a174424786a90d562e74123857b0e3e331422487db09511c7e1ab8d0306191a3e1ea84a4891f1ebc2468c190a0a006c02386a90d56058c5ce857b06ae340c626848f0cb917463d7848d1832011c00d85110ba2141435582490e3e1a3a2e8c505156212346ad87bd183205ec64786a90d56058c5ce87b7033e197423485d08f6f058c354820d1a0631342e847af8036141436086090f33180c537468f841e110420780891e8617ba33ec1d917d22a9a2e8c4a5093e30b422487e68a672f145fb853303a227c22d1cbf703a22d1a242c1d30b4510862768b6681772fdc69780ba85bf36f40a8826705d1006e49080470036144414ec79b06aa07cc110829d072a0cac21084490986396461482df09091086110832b0d1e058c06285d1037b1414110863f09d206f407784210ef619f45d841bd8a0a2f145fb860d037a3124254429d86aa0a7233ec2850e490a76110832b0d7a07cc282867d08921d6c0e183e9053a03bc20f877b08421f541428bb10e4a2564738472597a6208c254429d8d7a2f145fb860d0a821ab4407829d038e1f5233ec22106561a3c2668163018a12142e8c2810ef617bc0e88bf6890b14143db863f0c7a084433e839d09410b4e1698b4c8897129436682dd0b063c92024ce510e49006e2e884330f32011c1aa801b009211242618e59185207840e1814518ba2832024c5d10866248421485050f32011c1aa801b0896033c20884a30f36) (q (ReplayFast.packedGroup 6 0x142402380b501c21e946de80a51c3a23ec09987ff0616022c72788a88117022c3434133816a038405281a90496094c11285d90afa30143528e0908fe0aea08dc9a7117502fe19a8f38816b02fc05a810307e504460d382b08197171430c40bb865e0d2a014c0290176032c24b84ed01e726b406fc8fb0cca2462065c01b00521444403891a817700a448740858f0235943c240298036001c01489db010a3ce43a887630a36025c5f684e3134e28042f940978ffe037a042c8d1118a017e500877f170a016e4678acb117d00a6014801b0a2237fa014c007003614440148511100d00a62828477030a110435586a9074a0e5429a8dad0aae2cdc5aa85df0ada0fa44208cdf0b6a32c45f98f4301ce03b43b3880506561d8443d8bd515ae007c014804105361bc402f8a7514be021201dc32f108d00de0648da0803714440c2801b000e00ec07380ed006e004c080887a806f00ec00d80370a221b4c75280ed01ce033c1ca83a50a0a001c23881710e7a007c0218a87100a016c0b18e5106be029c02085a70416078c17683d3012e0f9c5808b3116562b44574898314d9025e05189731add00ee01b8433003600dc1ca85110a0a001c3698ea50f4a11c4021814f012e00ec24383db0456032410687f5034e0fac3f68326812f1414728835f012e0c9c65f8e08812f180c62d8a888077144436987a50a0a00dc1ca801b061e121c0f182ed08e2010c14483a508ee0f6c04682050fea0fac19384e90bc22fd430186091066113c54481050b7a150c01d8097167e2ce416b8b40812f25cc1a8874f0dca18644a784bb127500ee5988b2915ce2cd422b8372803714440c280370866006a00fc5050192040440281631e860fa400f401b80360c2c01b8511000e1b4c752850502e23964021803b1ca20d7c2d3804b04160f6406487e8807703b401d805b872a14141ed841d0822357c704401b806e144400d87a50dfd006e01b8511000e10cc0a7814906160e541d2850508ee1b4c752801b1ca20d7c2d3804b07ae082a025c097036d006e185801b007708ac064803b041a15ac356401b86161ffc5068aa9163a2c645338afd00b60e340df87610ebe2c84378879517ea1ec45928a930b32058463f8cbd003500de28881850d46144401b804b0d8e004c05d80ed0fbd02ee52884cd0192068404840518a0a1d6c667404b8d4618bc02880370d461444282804b082e18b42088d810eb63354356404b81da0c2c3ff85111d4a012c20880950eb6283426688ab16350146351862f0a2200dc3d2850506161ffc35180070c4e18b4356864301763604366865f1b5a3354255846908ce160c28d81630f063d1c62886e300a2283458e8b19162e1a643c840bb97820e7c1ce8489009636b404a82b70d1a28344d240378ece053c35180bb002602443be803702c502ee0a486a30a0a001c313862d0782109c1f583e9045a32f4356409d9ca202ea025c20d1932084a003c047000e012c04e822117ce0f34299409d808e012c1ab809d1a06011c003804b17860d5c18684af03790276025800704422f14306814a80db054433b84228097011c003851112420a72003c5b1000d01262668b42803301140258345068221ca003c04700920d5c0238019000e07642828585009231dc16a82cf095239cc0bd867d18fa098441b40078092006428281111b4e001c2248bed0d561aa466f8541073a01b46e881e90d460514416406d8d5617643548bed08920c34169849f095211a43ed8162800f012402383570032012400383e702222d0c65280190092001c1f38da70d462d0c1e9881d00da0a6404bc04112d101b614b82a50d4d012600c851100da01242248ba50882396426182e118510126036804706aa0064003850500922e9404b809d141a07a404a80cb192502762d587051cb2128c168409790da219c4358a4d10dd0126282804706aa025c04e8a0d012a0124065c4c30b3d027628285ab1ca2169c261854f06f215440b08474812f001c42240499926314c02481e880db032c00c8395023601b40338c8703ba023c2bf800f026a129c04e80f280db046c49080cb072a044400383e7008e0d5400c8133012e128c0368c6508a607740f8852d036a05ec530409783b20e541aa83d303e2025c0aa800d03ae068c16e87b9156a1d542af86ac834731e40128c190369055664382e703b904ce0ec818b18ca363c038844a8237248408880cb000e0f9c02383550032046c652804700320d5400383e701960444490811b07ae07da08dca0d0e0a0f4c506839518e615542d3839b0aea128c3964111800e006442240cb800e0f9c288804706aa00642d58095099a062c42240ad8bd6288204bc98b03b1012e17a80448033012c02380191ab605ec0aa80971cb21444050cba50881025e02580470032356c0bd8155049214140f289770d5220c46b880968097006402580a1008e05ec12483950a0a356c0568449098639640e1849f19be0844355857b06562ad40f082470222058a056c0470032092402583951ab607944bb86a91ae236b430881350159028628286c10d8619cc3cc404b8032369c351404590c621841d5886480331774023879b00320c1c022804b014209dc53080cb00c60a0a065c06b0416084c0d1819f0b3a04141f4875b12ed012e3cd80450032012c050c1cd00da09847888be71035) (ReplayFast.packedGroup 6 0x315c71b40498a220122065c51b0f021d0c3bf801303b21b3c00c81c109da14440bd8c470d5616f40bf80cb03da21cc4df875b015e3baa0f6c01303b21b3c35585bd188e05ec276875b028a0f740cd83f710c202bc4af40cb8d5613340218b710196239c0f2c505033637741ce844f0fe1078649484b9127d076600c80850d4505163ad83eb19be0e741cf85410289032e4b2836b12cd02160bf8012808b24a41b5893e803310cc1ca80cb09da13d428c877f033610d400381d9003212ac4f484491cb229443ad8cdf18520fac11684de803313b41ca80cb09ea14643bf819b038210d40228007003202144b6419b970a2e242828b3d1e4e066c6cd408589da13d428c850503c202144af41e189ea14643bf8b890a0a2cf46da8f270337139c740401989da032c21a839503820d0c1d58c4f155a197c2f080190dd6226a00cc4f50a321dfc5c48019008a033c3648f26819710d400381c109da032c255885f09c6265c2248c291cb205240a8875b19be0fac11687f506560dec746819b054211b2065c435000e0e5428281c109da146c065887313da26fc042c5c5015e02146c240cb838210d40ec851b000e0e5428284ed0196273c42f40cb8f0a1b94432899512c6032c2e280af010b178404241d982f6004a0ebc4cd1686073e53f89270976247a0e0cddf002506fe46e84bb11c906f658988fa829713cc0a541b789ce0ffa0dac15106b506c62568c5e833b0d1c0ce41ad865232ca0d4c1ed0381068e00380588343088452c41558a0a38020a5c4eb0a2904ce19b8d688237175435640b58eb60fac28281511b7a03b405a406d89d620aa023c6c71aba00a63ec86a8802705540a58013066e13dc03680290a22236c47284ed084a14644ea8b73135e234c3bf878b019e178432f8b890dd205ac09b81330236144402380c107ca175471841338da63ce435486ab11761944099415580da00a4473401380da004c444414b80da235a0a2c7d5101d04ce337881a825f0dbc1b686da824f1c6c2a086210d5903864f780b280db038419a80290026049c03684ed09d624cc4958a5111da0294648406d80520384009812700da00a40978935075624c2036c4f70a321e2c37480bf0dd601b421d8846825f00a40708013024e1bac27b85190efe2e143c586e9025e0cd428886d312ae324400e84510266051447c83ab11e9051627b85190f161ba405f814b17da05120a5c8cd075623420a2c27b060a13dc28c877f008e067c67382ab078e05145318950828b0eac5978135927e10d41b589288267242c1d58906825f02fc325812f026a2b2c09988f8826b01b44674133817e2b2c00e885f11a222e42ea80c11d2504be1568956824f224c44f84ed09ea0eac28c889b0f161ba405f806d110d03860148013121e246c44784ed07561bac48b843b109d01b621d8046805301b446d806d01c200a419b8933014a324400e835111da22b41768127017e2312093c047018204bc31540a589ee1d243a88b890ec605ac28d8d25026e12fc4958e59123901b6036802901c20cdc27b84ed0a321dfc5c4816b0f161ba44ea8e031176011c09b84ed0a321e2c37480cf11ca324446980c1014901b601480e109ee13b428c878b0dd202fc19b877f171205ac09b806d119e32441a888bd05da0bdc67888be80db13b44ea833709ee14643bf8b8902d604dc06785070a22011c0938ea10cee01b2093c0470a321e2c37480c1014a1ffc1a840a592de0292070c0131126004c070888881ef1e2c37480be81c300a400980e101ee17f46ae86c70a0e049c28140f78a0e03dc75085e1110e226c05f8e3f019503de19a84ed111a221c1978219017e1dd43a5875109b613743b186d50a3609d44458a5113d1038601485070026397c0708ea10cee06c44f4851b0f0a1e2c37286e90bc20cd444d889d003a324430c8351110a222c2de82ed033e20cc66640e18a0e227407087510ec6146c25584bf13d2224422480f71851038644682ad113902c637980b08053004c288818511ae00a474f89170266004c070888e8267004c014888f0682141c75086770a2206c45098973145e04dc03640298a0e00a42fe86c71aba309c093cde114dd00a60098029111e245c070c4f7121e23046eb85c50f0a1b9430e8435121a163c48c4029802600a4276890e8053223c1a084f70a321dfc5c4816b0a2200a409b850706c201b2014c88f068213dc28c877f171205ac3c186e305ea033c09b85071232030405287ff0d8a00a40d68972814b058c4b5812d024e0e7c3b2887a80db10d420a8d808053197c339866d0d32206c747401b886a2492009c013003601b42848179000e239c01481511b7a039c07680b513be046a00fc6651359004e0bc8007003601b42848511014a00a40a88dbd01ce03b400f808b016a004c2fc84f50a321e2c37480bf119e109445e40a582f2001c00d806d11a202fc49a874f0dee029442f401b82f2142400d406d80da235a05ac4490faa337c4188a1f101d004e601887b0026322c355408b8da61aac35485570bbe14ec2da8cdf198901b6045806d121e246c46084ed09ea14643c286f702f2213c052c029015e1c4a045c06d008e243c48d84ed075610ec48b406d80da235a00dc2d9003605444fd8ea080db33ec284890f122e022c46085c502f20b6400d8ea100da17844b98d848117))) (q (q (ReplayFast.packedGroup 6 0x9e33381ba803f0fbc644401380b6004c288801f01c2093c013805b00be243c2888013003e0524275892b049e24c44998a5111da0bf41a8874f0dca02c447f8333014902c612786290ee602c20a4c05b00be243c0708007118a0cbc00f80130a22052454180268293055c00f40e18026007c283805b00be243c07084cf09aa135c275892b02f22944449893311da0cdc19682fd192204cc3a48751026e2e2439b876302da146c06784ab1866197c33b836111fe09d471583fc81c3007c02d805f121e004c0bc889309ee0cdc4ea8519019e1e2c3748f39118a0a6c3f18bc511fe206432588ec803f016c02f890f126a13d419c801f000e2314197834f0e921d445c287630df2197c57f851b09d612ac282892b0892051424f401f80b624d402d801f09d624ac52888ed002605e4449805f121e24cc0a18749170a038456588fe803f016c02f890f067224cc0a4801f11fd052602d89330026017c48780e3067215bc3f18893118a029470141118e923ce2079c339066e2602046c0a710f5017e02d805f1bbe24d2013c0271125017e02d893300be14440bf817b112607043bf808d03e2146a046c4f500b6358c692892a80bf05ec0bf80070d9e004c108805b06ae224c49a8933068a1aa435586430b8e173c04688ff00be199449584eb135902364628a811ab623b40d788ac80bf2944186804b00c5016e046805b0026144402f8cfb004d017e009805b0ade02340b280f300be04440a4895109b22ee20a4c05b002605ec02f808d0ade03cc08880af01e213b428889a71402245c47d87810e8617140f68e10822313b442f84f50a321e2c374817b0222213a02fc05b002615bc046805e81e7004c02d856f011a13b4219814902f603cc4d3890b06663ce44fa8d2681e713b448d88fb067e03ca0a4c56f00bf001c02f88d082230994426408d82f2016a013c509183a37a43ac860f01e20c9c0a4814f093a124c24c844107d20fac0138c05011a15146ab408d86fa02342d083da81971884544408b860e095a02dc05b0116223c27680130196001c4218887134e136444f824f1135032e08881e500b6226c045888f002622746878887065e032c6f48759086a223432f889106660bdc3da41e58222055e12780128223016c009808b111e227c19c84f509da14643bf878b170a1ba40718f39110e1f8c4468acb1139022e009808b0a0e183c0ab408b80b6227c27a817f000e210c443808b00b6001c443889b0b8a210c05784f509da144428c87810f0a1d0c37b86e5056d022e05784ed0d9e1aac28c85bd0f021d0c1fb83f507ba1d6c44a836b0866224202dc08b0a22016c0c240df9232380c467405b9bbe016a045c05b01be05fc009851103ca0a1c04584ed059e2754067860f0a0e1b1413681110ce60ca4114830f0fb2280a167c4ed09ee14643c286e51232245c47d88c1067a171467582f51152033c30781118a0e04443624287802605fc27684f70a321e2c374877f0e6e141c167891911d60a1c47d8275037a0cf417a80cf0c1e1b14551826e850f05fc1438012859f0cdc70182a5919e324445e41e580b6343c00940df8026093c02dc51103ca06140f284f709da004c02d891b1bae27543c580cf0dd2380c46887e30442242c32588f901822e846dd88b880b70a944e3877f170a366c3c586e903ca004c070805b1c06037a152c9c70efe16e400941e583ca13dc276851102fe001c28c82a50f021e144a8885f11a21d0c37b86e5059d0a960f2817f09ee13b4288851903821dfa135c32f190507964c8843b000e13dc27686cf0d5616f40f2885f11a202bc28c87810e860fdc1fa83dd0eb610cc02241e58026144436786ab068a171c1ab84f709da146455682f50efe178406781e504dd04062fd861e80c7150415285fb0b36083c137826b00c6040411387d502c50b4619c8f38859f02bc2e282b787ee03ec30c83dd019e178419341c1838211020b4c1c51aaa0b9409b816905b5079615281e5055b30c40cd42a58d9e2da438d82a183a6072418640cb886a032a14ec1d504dd0a6e11080c112f90a6668d816281631aac35686d30c9e19543d386288017002c058411184da35ec33686730d220ca41148813150e1f6408842878a22022e0718de90fc6022a142c6ab0a6a00a2141c27b0656089c5fe81d303a22a243ec887b150e173c58a427781821572070cb851a7e17845c48d97019e2b5441c81d1038a35ec1888a8701c2058a132c3331e71093e363856084931b9467542478b8a33aa121c0e30fc508be3678a808423141c2954205860607ca0fbc1f70e56347a0fbc4ed0ec61d1c694408589ea35cc357401986861a7c31d40138032236c0428019002607dc27588531256377c0bd8449126a224c0a28205095611aa102c14703fb2e2429e41f78032021442980130dd605ec44941f1897e24720f6c5e107ee0f7419341d9919e12ec46341c1872a066a065c89d097e2242024c15113de209a00cc0190092032c0e089f5068613d400981cf03b21b3c35586a90b7a13b42888519135a1e0432f874303d9032e46c84bf11c9012600981d90d9e00640e084ed0a361e043a180cb02f6311c35585bd02fe01240f8875b07ba0fdc42f86eb015e258a0f8c1d900261b3c35584ed0032032c28886a9009216f428d87810e86313c32f81ed8eb605141ee84e507ee) (ReplayFast.packedGroup 6 0x58c05380c5016e03ec06787a507e604dc4a08667004101fe00488f304ea0bf41a8874f0dca16343a58735065a1ff408e82930c86192432386ad12721e342de81c302521e4c30e8ceb1bc6209c2cc855880af2f1c470800911e6038449c84ef00ae04740b180a7018a03ec067882e80af19242878cd905262504192827302a219dc15b403986a21d3c372874b0e4e143c2e280af0b82186423280a2806b05e401c802f01820fe448a8899066e00d42de86ad05521ab432183f9023a03044a5891511e60cb417e834f0e961cd414a819304a500d6017803907f2252c01a88f30262010c21a8939125e248c2668f0b06d62caa01ac02f122a226419b8949065a00d41a74039805e252c4a4892f1196171448a8179007101162588d388073226470180358e9e1b9416c402f830600e410d802f122e2544466803511c602fc3a48b89008900d60178917129e0ce4466832f126205f444d803517122e147938d971a7e366c09b80cf0bc2197c3328907192a22d4180834903021d3c42d86f71ada10c4492403586720444466402f805e00d4460821b11ae086448d817d111e1ccc0c0884e806b00bc01a88db118a02fc3a48057043624d202bcb851a820b4a01ac02f006a086c45d88d10302211c77882d6806b00bc10d85c5030200d447387f910bd00d61978339069e1d245c28035015e21246a082ce806b0cbc19c834f0e9e1b942e2883b11ca378c21888d8805f00bc4608439121e05f410d888f109e02bc48d89b501aa03441a285c50fd6246402b805919de1f043e287c70e4e1d0c37b86e50e1e08ec1fa80ff19d6378c79380350272008a02bc2d51bc61e7c3d0819b0e86051416e83f4805f086c0be802f118a24cc49a889301e6380c3a4874b0e9e1d345c48b850e4e1cd439186e31e4e365c6778d3f1b3604dc067892d0bc2197c33284c5033613fc47f891d073e24ac5d68c950b1e12f40dc88ad060216040fc869d11da064c3218c0304f6188c158402f830205f412a802f11a2254c44f885f0b8a0cbc70180af0e961d3c39387430dee1b942e083f501f603fc30e8ceb0c32087406a858a805f05f419c802f113a221c2e28f390e9e1b946f18431112100be19c802f01b201fc3ee87490e961d3c5c48b850eda1b947938d9719de34fc6cd858d026e015c0ad85e30bce197c33086650f1a13fc2628703118e230c0a084ef097a0dac087810d08b9036601783390b8a3ce43a4874b0e9e2e245c287270dca3c9c6cb8cef1a7e366c6f18137019e056c2f0865f0cca03645d68c9503a21c0441c8d7b042e0c440468a1481b3131447e402f81be233c42e87490e961d3c2e280af17122e1439387430dee1b9430e823b07ea03fc7938d9b0ac615241db81f518d200ba03fc14306a2007445e82f711421ae445f40458302216c0a3829a8073011401c88e3122e253c0c0885b0dbe254414d8335028e13f406c870d1716334441f8731062e0cb432f866505da096c47a890703720eea01cc0450072236c0c088530dbe24d477882d2808b092c03f88b5122e086c4a88339126208844a7801d06021d240228b89170a05f4677889b12863c9c6cd81370cbe13fc262893b008616ac492836b0b2a2d6203fc24b0872088410d8039121e24d4456885312660ce400e83010b221d245c2873719de24b4160889303360e5401b85ab123a011403f42c1844215bc60e832b11fe04dc1398cd680ff01fc53c424b8496245c4a7821b12a20884160817d1136390c48386650ea6366a160c2fd05ee23d46018906849705f410d8039121e24d444989331c86092c47f87c905ee3032125ce431b36199447f418d894212942278c07058100e62938038812f17644d84045831a0c4201cc21b0862025c0be86ab0b7a092c0c0817d0a46147c5a1803900862cbc022836b076623744e1889480731aac2e6871b038600e43c38b2e8497243446c8929112213f46d94097886208843558dd505ca148c0c082210d520b9c0b0816704962e8438a82e9012d0b9e5978b43158a0dc422c8037123e0e9c59b42e58d5608846ea85cd0d52155c38d864f0a960b9c29182e485d3088450e42e78d7a08840b087a302cd0b960e1816308de11342f7877b074220da16ec36b12210b6e4a98301117100e65a183b5074e0ecc53a8b37169200e41d0877685b3378c21a892285af05f444342d588622432169c17d11250b3e0be8842853705f444d41ed9b6207b434041c193f20704116409b81360332140cb9505020682014c6c71aba00a4296829a856f1b146f582ea8547193c32a89b8853717dc35f429985b226320f6cbeb0be239d46d886350c7a3274195822d1c1e07b2143c17f00b1099654a8c8b1675095e1978a8284470c1475842119336381a0f8c1170f4906ee13d8e73037507b600b87a483cb003c00680c510f507360098058839709ec0988e0718260c1465741c1813e0702071c0e3038a355a0e0ce251c1106ee13d830519ce1f6433a81cd077506be2ec86a50b9a26ec64289b8824f071452c826f020208a409341a1895e05d40d0408781820c140cf8ba11d6a088c5438087039634220abc0a707de0a620a7c0af0b8a187411d89bd01fd052613d83051d060a8c6e540e1838620bc0b880ed01ce20143ea8cf281630c7c2e040a5920e13c4438405f804a19ec20c80711836290a02dc1d31761)) (q (ReplayFast.packedGroup 6 0x3dc669412999de13d425a8d72807705e401d812911a5050e32c8bed0ba61b4a094c03b109200ec0a181a311ca12d4153830105ee04a20a1c347028e33ec28688e50a2222ec47184d911b605140a184c9141e10a404e816711b1051e45d88e5068e239c19c8f390e921d445c2876319de36dc0ad8a5111b904a6451868911a900ee094803b109504a601d88f7066a0d1c288850d0252001c0d185dd09e612d447684ed191a134c664877f0f021e1418d83190ffe1dbc3b686f701c21324477844509c20f740ab80fb019e20bc0bb80c5026e1da47768a9e825300ec19a83470252056c2798147117a06044764147807623dc1a3812902b612d4279850d066a14441f1842d09d2051c3698401099205f427588ee828f1aa42318b42825314440098429085a2e940e784cd16861b4c0da87ff01370c2c58d403f885a004a01dc50d007e0cd41a385110076001c05b85dd02b6292420d84f310ba2154692877f0f161ba42698cc9003a0c6c18c82ed108a0bdc344811480770d1c19a809b0222056c2798a490252214c276803a82530d1c19a809b0222056c2798a49028a00ec2758854807700ec26941118a1a1444528873d002610a41f38e6907c6133440281291b7a1b4c75289eb106618243fd409b868e011c216801302b6292442e885f10a6198c2768bb2807f00fc0d18007066a0d1c288850d0bba079404d80b7141e04440a3851b19921dfc3c582ed06020bdc3748def06360c640c984ed022a06ec601882f1c36094208ac4f3114e240408a84451a0e09f20c9c8ff037622b20a3c0070a220d1c28680b7141e13242ee81e5034613cc499893d12c211140d884d3054e1dfc3c0878506360c6417684e10eda1bdc1ee815701f609f437d80cf022a01e441788b709f607aa088c0070a22143405b86d3100502de0f286591e3e33dc0988b611c0e0f9414b82b1061e02dc557827f1c2a044204dc5dd066a011c5b68a5d141e01e404d8cd316da0cd43bf878b170a1ba4677801d06a224fc45c82ed1d32045204dc4f312a624cc49e89610d3e280422284d30f021bec18c876d02ae322201fc335068e051c009815b09e6064c0cd85f900261444264834702b612d42798c8d09a61e043c5831b06320cbc3b686e9118a231c1a8844505da0bdc6448157117e09ec6018a95007e026a0cdcf1f16c2381c2de80a71076337445f4193919e24cc0c0c32f09da2bfa0a3c50d066a0d1c288842d0286056c2798145141e132440186d3028e05f42758d27017e231a0bec4d3065e2334214809d1186059e2c78b38828f0cd40a384eb1392349c05f414789a60cbc46741459e3e101c7034143885a39a42888a510e7a10a40948805039e133436983f3046602e476941418ec63232094c0130a220f8c214875b03ad04963a887630852078428d4115833e0aac673811d0c86052a086cc23021904464058e511035030606086a91742059a023c6c700522fac02385f703d9043e71d8b4e821b1a54695840a81e712dc34d40df8b7a0afa06cc2ed1e2502ee35486ab0aae203205ac42f0031012e691804a81470ca413f8ab2808f1b1c412804681331a9472040578da6015a03fc32914c5018e13d867510021f640d5405b8d5a0a8c11285ba80af1aac66186a8807308843f18103175225f45f3881b0f4e016a01ac3df0bca16fc10f85ae805f19a44844021919e198c4644019803210dc0104019806a00846238021007200d40bd889902be006401a80210d9e0d5c4658331051224bc4a5817f10b202bc35586a90b7a173c2e3804b00fe2414186833d005e09d4031894d1272197434f8c3d042e1d143b5812500ad01fe465892f10b202bc01a801900421b3c1ab83311ab6044c4598217047a1cac3738d6d00af10cc4914019803222640bd80348033232c4a58035004200e4470834102be015c48282f304ea076c4a6866509fa00643e087090e721adc6cb82590589015e19886cf043234b46ad894d11660654355817f0b7a21643948238807323cc004803880930cd417782750f9e02ea01cc43b10b100d601a89151296008421d8859001223cc17e803902e6253419c8a7d028625043a487370ade241413a8665160900e64c68020806b008421d8859001223cc48a832d11c20cd44a582fd06921d245c48035113233ec4a68039048a241201cc915129624bc010843b10b20024479832d11c20cd417e83490e922e2401a889919f625345c28eef12821d343718dbd016a054406780ed127200e446585d5023635c40248311032207743df40498baa36f407681510a1a1bd404c80490fd2045425588310cbe338a01cc32d066a0d243a786f71bf500d60108147129a1b1c14c402f849e1b1c01c8940804300bc010894b006a216400286cb129a015c03f88e1014608841958273001223cc1a28b8703720354482866513f9035611082e917ce074c0e885ef10362ea203fc021005e00d442c80050d9625344a48ef10145015e010802f1292252c01a8859125e0024479800511961714057805711661b2c4a6833100fe028e0bd889880ff00244798ef111c22f8467e890480af33ac2f680bc807304fc6bb88f317da24e201ac17f004300bc48a803510b22524497818514d2252c00488f3065a0bf401c88cb06a21d3c37286f70e961db439a87490e5e2f1c4708335140e17a402b890500fe) (ReplayFast.packedGroup 6 0x2dc288806308ee0a24001817b0da603c40bc82710f4a04245fe832b01da089c35681490bbe1a5c1af81a702c621ec6d18071041d041e144800301e2041a088c7690d59041e1448003020e1e943ac82e11aad0426194827b03e1041e288817b0da503b632b86510fb21e9c30f40e790f62cb440f40b78512000c288817b1dca1b4a056c1c90b3a084a052c329022d018e0bd8062810f388c2bc408187c60f0479b84e90c1a181c227807f9512175c082407b851203c4001406d9c8a09a2031c1790512000c0ad80130e7a39a40ba8eb307e500de23b8a0f09a213b44b086d911fd0096256892a8007000c0128073007600dc036822f060605fc13d807b00c61dfc0d881cb12762154778893e80c72e245318df910bd010e6468dd7126500de001817f007601cc012800300da00dc0314027804e225201bc4770cfe11dc0ac85111a8a2da436780430992283c35486ab15b62e045b8865108fa1fc45bb83970aee00dc5e08b7d151a079c434406382fe13cc03d806317121dfc0d880271bae0514016407b9136227444f84b519c23b12036c2c90005018e2d98c01109901362858c62800700ec4c880028037144448c801b1222039c0a1891b121e00a62768128803713ac6bb812911f600a448d400380060094039803b0035007644785b311f5006e2888211009a007449d84eb036212b422289cf0f02216c3b685dd07f224c408e845d06d6006a00ec5110422013403685dd003a37d42de8063127e2934495406382be13cc27581b1095a111461089cf015a1e0418d885f126a1d0c3b68c8902ae04d41fa401d8682057c2798477141e018c49e892b003e13b4375877f0f1628bc610885519921ba409e831b0602007404388ae80c711dc507834102be13ac0d88a2f18421dfc3c58137027a0c6c374835105da007413d8e7300c500761a882ed08ee242400e850b022901b623b85110a72244427581b1088a273c3c085dd109e1db448783f9023a10d422e836b121901362888211111e226c44a84eb036212b43c580ad0dd2227c1a8889d06020bdc44281bb111900b647f8ef51269009e4808ef5127d007e6eb892a801713cc28b8a2f0f1604f437488fb1c0622fa001c03b004a11dc6d2807300da144400181cb141e13242178043165617e452380f50682057c6c88a2f01b6037409c800b02122a52005c4f30a2e1e2c3748033003e3ce43ee800a803f13cc488890f088a007a001c03b004a11dc6d280f500e6056403f85b3027a1c2c5c4873b0efe06c405286591c0e04c40958ad3020e2af40598a5700060134016841300f61bbc3d4808102de0be401340a58a22283c2648ad080ff23ec45f80f7121101b60368f1f1c0e16f4053888f1076221a036c47709e6283c4478887112a0cd4036402580fe0a1c01280b700fe01cc01f8a510026377c07680a509d610a4088887d110221fc43c85eb1399044627b81fd143503b652880130852073a052c0131bbe001c1a084f7139e28bc6c88517026e1dfc0888b8510be350462780a50cca220a012c07f00e600ec01f80b714a222542758a5113d2004c28880ed068602b45d987111326197c33285e112ea10a460180250cf61334130815481db377c44f407f81da01fc21d815a81db004c216807e81870da4205407f807601cc076807f09ee030c05b842f125a244c4a28dd70f161ba41a8801d05ee22c40438902818701fc05b89130a22250c0b880c31c0e24b405389c1119105c6507834109ee24dc0b3c4eb09a60cbc464407f816e225a031c063187d01ce469803b00e605fc03f81cd1112239472e82c911cd01fe4728145111213dc0df88dd171e1dfc5c282c90dba239c33288d5060601fc6014111819e09ec6018025144638bc33884951e6e30642db857880e700ec076842f0026235c46f888911ca236c27980731bae13b43c583630dd204f4088801d11aa021c45141119c0622ea076c03b1b4901ce23b816711c900ee0bd80730076235a039c073007605ec47540e78d8e2fb2039c17900e502de2178012813b139c04e407382f601ca046c429011902763f78472811b14440eb4073833600ec039800702b613cc2878511109e2464669877f0f0a1dbc37b80b703ca2444046813702e23464417866711f502363d280cf01ce03b404680fa80e733ec288811102b606dc039809d109e230448b890f16c2300c05785c50992099204ec1b7109e230448b8919121e23ec0578cd30b8a0cec3338d6f0efe07dc6c280cf0e6e0c5412c87a5026e0b32039c11100e62d84734815b036e33ec2878193019e039c076887b014e35bc2148417080a08cc04e838310e9064e28884c90a1e0f8c274815b036e1e940c9814d02321da41c486ad02c616f40d58d8510ed06ae76984290ef901ce28783e309d239a403980e701da0702039c50f0f4a005c08c80731e2a180c1168e23057633041b3411199f6143c28880130e7a10a45d281ab1cd2209c2668233100a1fd405c8ed30221070e06783f2836f12d448c41ab802612ac4b981311c2606dc555419b82f200ec0bd819a834b13ac6ba419b8a22246c48c819b085a245c6fa85bd1ca9066e27a8013121e056c27684b51ae63bba0c9c5e1032610a426389ea8327143478a84290349060666588fa82fb10a44924177895a24fa042c4b50cc602120b3c4b511bd051e1fd8aaa81ef)))) (q (q (ReplayFast.packedGroup 6 0xa2400185110cfe056454d812b1c0e2da478f81850fe202cc081809c8023002c696802700260034522800b0bf20a240018a0f0022006c28b877f0f162e243748043113e251c46883370e0e28bc2d9832f019e04dc4858d8b020e0b6a021c00b004e0a24001800d0026283c008801b148a17e419c8043008e0a0c3888bb31b2237cc51740478026005c276851717661dfc0078b85063a2512021c013113a225c1bb81288023009c00586cf045e05fc00881cc806f225c2598890805b05dc4a34027885a002a00dc00d111e244c00d83451235007e2888358802f004c016892c802b13cc021400b801a005c00a800b0a22072c0138289000609ec5fe82850da6061401b804705da0c14279801f11823324467401f8026283c0318351065e1d44610876309d6007a031c90f1152245c48c8dd70b8a017e1248784808f300c113827b04c6345443d81031896207a01bc00d002e005400581cb004e13cc144800304f62ff414280130a2213245078893111e226c44e88871bae171419787811676332439386a501b1009e0098a0f112e244c49b84f7066e059a005c00d002e004c0ac80150512000c2888185004e004c507800a804f3c7c70381310cb204ac08180b31356177c2ad82b31d46367c187400b804e011c01b800a808f223c4468cdd1139002e0058337067a23ea013c013112e244c49b84f70dae059a00ac17f00be0c0c13d80170026003414480030a2207340e58c03141e1324113851b0efe1dbc0138dcb1af23a0c09b865f019a2e640b1885516ba0054769402795020c0c13d8027103e280c43d86570ca230d4504804680bf017c00b817f17da0a2400181cd1786004202fc6cb06aa05fc00b80130cfe00340ac81cd001e017c25a889d1a96242202fc017039a003c144800300c6017c78f8c131c0e196429a8187024614bc414405f839a003c02f4063802e017c58f8f1e80bf004c33f851109922d02013c27b00bd005e217802717da005a013c0170a2200341448003030a0d5470380b91cd204c478f86591982294460985cb08120acc23a8b4504fe028c0d984cb010e275a00bc2890006005c5e18017001a14440c2835514a5005e0068511030a005c540851100c6005c181827b001a283c2648289000639a46018227004e07146bc8223026e01940678a09013e2d143528b911da2226c35c806d048101961448003038a088c6bc85111806089c0068303141e13241378c35168a28f403281611da6210c35c885e804f39a404c8a03103e195c1c3401780c6005c0088058802f003473483550512000c03f807b001a144403184c9141e056433f805900fe39a41aa82890006005c07480ef00e22a1c5a28b2d0452027c15587d9004e02443bc8586804f14442648a0f02b219fc056821300de1e5a00bce69001a0a240018eb304de09a4306860706522a243ec85d7168a0abc2a5811d0c82110c03b8069002e146c3c0876d004e003c275814b08ba2d7c5bd8b1115b22dd41d481a880ef01dc1cc89e480ff144403180590cfe00340ac8a0f09920a2400183551cd2020403f8bbd0f2d020607480ef01cd01fe13782690c1a181c19480ec80f7071c0e4807b1d6601c45a282290fb1018e144800300c639a4033407b84c2099c0e48e23195201fa036c4eb1465019e28283e30a7d018e04682890006018c03381070a0a0202033c2890006144400680631d6639a41848067168a30dc0e3826f00da2fec0348089099a14140c6406d88522792033c2890006195c328806704da09bc0e4881280cf195c14480030ca2152a031c2890006018c35685d701460d5472040638512000c32b865100c609ec1818eb3103e205c43d81530909018e1aa86510cae0a24001808f0a96011e136826f03aa204a020c26f04d215cc409402f8302246a00bc203040e01b2008c4770cfe003c00b400d802210ec00640178a2213245078b80801f30240178952801b0034031800f08ee14445b08802801f004403d800d0512000c40a806308ee02dc0078e06801b00340088289000603c413d8bfd102a0a0c13785fb0195003603d801100c611dc1448003001a20547038179001f1a5c60e400d802201ec0318289000600340bc80f108ee30740808815014a005c34b8bfd10f62a243108e32801b05ec0318477141e1444264801100f60a24001881502f2003407280eb008e0c3c007887b04561a0c020818b0c9a2d8a006c0110512000c006850f0bfe360c55c87a4801b05e4008828900062054187851100c611dc50784c9001a019c00740ed81322a2204ec5fb0539023e07c8329044e207c43d400f8d16229c45c8d75116d0036007800d025a03e443d83291e69019e3178627031609bc033808e80f710b400840719cd227e2008c289000603c4144800300e201ec03184770a2205e408a80ed1c0e04c4008850f17d636c43d28109172a181430585310d2e1a0412f8653013900461448003183a03b403184770512000c03d81150cfe2a6c0988e0702f20294008869704422f140cf8269049a0b2c15840118512000c031847700f6045400880ed0262045c584865b06fd045e03184770a221f5a08acded0291041e1828bda810f16742d0810480f701ec1448003183a018c23b8289000605ec076813116c20c3c05281ad1e662ff4134808704d903b60388063016f11dc0ae4071820e) (q (ReplayFast.packedGroup 6 0x605d8015000205cc01d4015800600e401180150002016c772888a802b000447a804f0002005402fc8bd10961364476401580460b24009815b009e000447688f709da332400a82ed012e1ffa02dc1650199013e164800111d5008e01c8022809b0224669897e809313b44764023800200ec06640018072008c0668001059233ec48c832d080221741648919129e004c499815b09da13642798aff002a233c06f833305022422011c0cd00020a24164851119f6246449e832d09d6008c02688cf009e056c02d84db09ba3b9421488e5099a01240da890880b70b2448c8aff0a321dd4199878b11ca242437486770c520d4417682de809f13ac19684f3095a06c42228aff054e1e0418f832106460294393876d00fe1d0415f823708b60f7402f404d9232068c35984f300fa2392011c93d09d6253c164891910ba004c499815b141e13642798015054e233c06f82810ffd000601c80bb00460b2400082fd0802004c664815a800302ec67d802308aa0b244278917000223042008047816e243c25a804e800302ec0118401059202ec0118289000203840de400181760b24487884f19f6245c0d1802309da334c3c286f70efe1cdc25a82c90fd6016c5e388fb11ae09d43338047067601bc163813702761e940678000804700e4011400181f603f40558000804702ec14482c90a22008c02682fd1992056c21481cf099a06d404d404d804602ec1648973122213ac28d87810f0a1c9c3b686f70099018e05380c70172070c07d404d9222213c2878ee50bba0f8c02688d71182110c198845f023a058c05380c7017203ec68f80cf0b7a1e941f9811080470b24009815b1aa602ec67d82c90026056c0158e050f061b8c3c286e50dee1e043b68727141e0a24427890f1222245c32480a3011e0484031809d13a2047447d88a902c6029c0118281038a23040a78759056a3072011c7eb109e235c07d80230df502ee01c80cc812f025c05d40d38c862742066c2c91b4902ee71681c506c9021e5d288ee800f001c425404785e21fda022c42d001900e6217800c806b0334460400d82fe0032013c4ed11ce1aec472401d82ca0564585800f0cfe2b7409e890b02522422006c027001a243c06b84f70876245c0b280b71bae1dfc5c4801d006a235c01c88c109da24640db804701c622a201ac00d01ae059405b890f09ee10ec48b8dd70efe2e2400e87850dca1e04393800311d613b43f5802702be0d0401a82f502d6036c06e8139123201144608331043217142f48239032e1a8413c898e808b06dc48c800311d6016c48880a3023a0fe2006c00d01ae0cdc00184f70026011447688f109da375c12b82f50efe22f40678b890fc616cc4744045802601144968d531265011627680d7004e000c006832d066e13dc17a8519019e1dfc3c58b890dd214746c5813705da0bec3ff803917b6380c450400d8006035c27b8013001a237c47880bb0165003600180d7001a0114476826b1179011602288db118a03dc499404589ee0cb419b8086801b035c19b8003004e13dc069800d00e623b43f288f509da375c17a877f0f021e1406d80dd171200d43b686e511ee14742d985e907f204e4474811d00b623bc5cd80450c8a04ba006c0d7066e009c27b832d001a039447f834f00b61d44499802b0281039619680d7066e13dc043c4ed010e037e276877511c9034e72f802781ae000c01389351236034c47c402781ae0d14013890f016e01ee27681291231009e06b83450006004c01388ed125a0cb41a787490ea201dc41a402781ae01ec00184f7002613b406f88f11dea375c474877f048601dc01388bc81bf035c069c32d190501ee06b800309ee01ec49a88e7123623e405dc4ed00f901ee06b807b000613dc21d80d30176236c476893101b30cb43b840bb8006035c27680d9149a02ec47a40d989da035c27b8e3d00e5035e0bf8003002605e444b888f1116354c44e4015800600540ce818e81a7243c46b8a4d122d033646488d114fa233a065c8df11ae239c53e88e481871b4c18587ff001e2d9205dc32d1505016e05d81af00b502060ca80808183004c44b40b78026244a059c013125902b627c8d4c8153073c785407b866e01ea015c5f900310006015800080df12fc2798d1100dd0296146828b0295028e27584f30dc2336204fc19515d1013e28d87850dca1e043a18727015e171412383f51ade1bec0cc8de3009e126a011c0d301ae008a04ec649088e047c64b409985fe0654148408f8c9208fa046c0a91ca5021e2798086811313cc6eb4087896a39aa040c2ff03f501461f1805080ff190c14680df0d5901ee1a2834113b901c63e087090f0201c428b407797122e14038c47b1e4d0036177800c80df0bcc33380f280c71924031406d99960d4c32540658aae0142031c2f31cc1017e2de80a70185010e0218d24808f171402f85128087359c30e4011896a0042013c32f1841004619e813d0db21344517400d827a04ca005c6cf06ad000e00582890006001c13b800b0512000c003800d1a1e002c1448003000e088428886d3018100360bf80078512000c005800d0a22001c1028184800f0034288818500160a2400181f3061214a40058289000607cc0d180070cfe003c1aa8b548017002c69680108037004c54240118036072c008401b804e004c00680110016) (ReplayFast.packedGroup 6 0x397448440299126227400f8c171119009600380f500260164012802902f6001c00980030002144448c803500ae11540234029801a0ba40d0817b123200a43d98cd28053000428888a9123206dc06983e4804b001c07a801300b200440128029009a224c44e88870f0213b409483310e4e02c2014c00d068a39740388933119e2f8427685c5015e22dc014872701790096006800701ea004c02c801104420094449889d01aa13b46e48084804b003472e84211265004601c842d0002003400380f500721acc4688025068e000c47c83310022227c288803700b200ec485864b0e9e1bdc0318163023a023432186d30d5100ee00380f5006e0164000800d002215bc44f4037800200dc01240398002004444f8039176d00de001803711f100e6000800701ea004c00188f900b200de6a98952804b00045dc801182ca001c07a8511030a003400380f5004a1acc00088d1006e242c00880590076000400188f9121609d4585833109ee057c28885190efe2e941f1850508520784274863f042e1cfc2668a46802300040088952806f001c00080f5004a00e402c8037007713ac5d2893e806f001c000800d004a1acc468800311f20cc402584f70a3200dc3bf8781063e2e2439387350076351418381c5041608340b4835f07ae2eba01cc001001a00943598d4512a2000c02588f908ee254c25a8cd30f0a1e0c01c86e50dc622e46758e9513a100ee45c8195046e08e405385bd02c61ab408e89a112a500e63c286e50efe2e2400684f700020c1c0e2820d02d216245c88baa806f000427b85190f0a1c8c3bf8b89000623e4006816d02d6033c09b802d117210a4494808112a500b61838bda804b000400380f50026016449a84ed09ee14643bf8b890b66242c3c586e90f0a1b9437b87810e6a1c9c00188f9001a0094468804b1c0602bc48d802d12a21b3c3548d5b0c86254c04c88b8805b000400188f9066202bc00685c50b8203ec07f861d017a186410b80cf00f2162445c85e100a60852012c22117ce0ba406a85a31762152c3bd80c512f900565508a00800f00e400a80068047244453e893c802b00e4011807300b2000400a817b1086217c72e885c802b008c039801500b1008e0128045004a0004011801502f63514421885f068a00da011c03f10ad005600a80228057175408d82211c5a0642012c0390512008c012817b0056215c42a83e71086004c2758dcf068a364451785e11766033c09b865f00c900ae42a885d108613ac35d402580460a2400085110da61aa43558557002a068c42b805100ad0056016884e801b009400a817b001a00540bc803b11ae0ce41968afb069e13b4275875111b623743b183e300de10a467a88d8804b013c006c01502f6016c00a802b01ea003427a803b004a01645d2807d065a1dc46f787510ec610a4216893b159e249203ec911085a13ac1d58916804b016c00a800d09ea00ec012832d0ee237bc3a8876319ea10b40be4025885a245c21484f1121a00943e3405b802a00ec006802b01ea004c0ad834309ea01c453e805b00f713b4499407180f6243a02dc07d123100b653e885c805700540bd801502f200b4015803f00b100b60068343007200ac21680368057003427a80150076213c06c885a801b00540168001001a05e401d83e300b601bc1968429005637ba006c001002a00ec006801300b213cc49a84ed00fa2eda016c02d002a00ec000805b065a04946f7402d80020034009805909e60a7c00a803b00b60cb419a8001005a134a02dc16500022ee200ac039002900ae3a88929004b1d8c67a4015804a0054444401f896a227200ac015004a00ac00f83430182224c2768129113900ae0128088805313dc0384025804a005402d802b00520164039cba5002500a61a280731a8a239401488da80e711dc03980010195016e00a851100b6272c03f8359016501fe00a805b0056300438787c713963bbc6d28d451265016e1a080150a2200ac02d885706b2004a02dc51106b200de42e802910a500ae00a851106b200da012c025003e0052012c01300b200ac01b83450252016c472802b139600944e7405b805600dc1a2801300b204a442e4037800224d447389cb10bd005600a889b006e023c03f805a806f016c00a8097111211dc27887c70ec6146c2148036812f0054044408f802a022444483ab09d62252044c001113d016e0008015113e22245268892804f0cb46f740158006009c047807f0029009e00a808f00b6009c044834509ee14644d682f5155a1dfc32f85e117123c9c09b80cf00b201961f18505085219bc6ac84e91e860d743fd838900ca39ea047c05b1cba009c472408989d6237202dc04f004f00540138c0100b63bc4044808f17121dfc28d8ba518e1023e275893a81131bac013406f8eb6016202dc02718022e243bf80150dd601bc02d807f974a016202dc4eb00b501be0008cd312a5016e000893e804f21244258023002a009c42d885709ee31843e38763174a10a4428851a804f008c00a885b1dea11dc34f834109ee057c0008c610bd61f043e287c91cfa1cc43748137109a17744238219131e02fc12e8273109e06e417582e30ad20bb408740238002217a00ac0150046236c00980590002009a027c00111cd008e4e580231de224c2011c9cb000224d200ac8490002217c42d8a4d10a5))) (q (q (ReplayFast.packedGroup 6 0x14c02b801100ba18b438c8aed177e0fc41ba40218042008c31483f115da18b401783070da501fe03c84cc80fb148c176807b15d6001c03f8ae500be2b9c03e848300e901fe29182ed00f600f4650807d83d20834005407b87a6001c29184cd174a132a03cc52515e901260248c6d15c501de3178af480e70e940414071874a165a037c3a5072100361da800c80db0ecc006406b896e0032033c3b1001901961d7800c80c70eb4006405f8752003202dc3a7001901661dc800c80af165400640538b1e003201dc3d7007501460028008809f01841c9403b84121f32013c01b000e009c01286b30052010c00c804f00260ce41688749006a14340788c1d07c600ec5c2805909d213e403681190d6a00541b385e1029a14dc78a84290745013e00380271dca0092013c0390036010c00c80270e922e140278013001e1d343718007006a0f8c2008059003e132432484b119c62cfc32f8f2d1475013e0088ec5006a0162006c041001901361aa8b1c8093006400582ff001d00e62168006806b001c5d2842902f6011401a830b007213340548b1a806b05ec0238dbd02a22e9426681df085a00d2023c00100110116000804380060022020c42b000d00fe6a280068073000400d800f00120bf401bc0030031000600080b4806b0004534402f8002164a002c001000900ae000889880530004465402580022382011c001145900860008a0a803f000449c401d800228c200dc0011229006600088f2802f00044a0401580022412009c001129900460008948801f00044a5400d8002248a005c001116500260008858800f000400c400380120006009842d0036002c00884f500060ce4006800701ea004c35980170e922e146898015068e000428886d3001e00e435580590a12051a00dc01109ea002c19c8003001a004c35980170ea21d8c28c80030016004419c800d000e03d400986b3002e1d2400a869f09ae13ac4778901065a01b413a80590e7e0f8c28282170c7e13a200bcf3905490056005800d000e03d400986b3068e00440018015117a269c2758c0b1cc623ba00ac00b000e03d40088339065a0d3c3a88763002a13d43a48b851a26197c1a380390a3612ac00b8e2100b1005e005801300220ce4196834f0ea21d8c28d84770fe50056288801300a6146a009c00b0022000c00380f50026016400b801511ee01b448440158022002c00380f50026016400b80150672000c006893309da269c55688cf0bc200aa00bc339000629f40248128802b001c07a801300b2002c0088003001a00d400b8015003629f403d8afa8037017c47a4015868e038400a401780160d1c01c40158002144436986a900ae35c40f7400b803e10b400f8011000e03d40098059002a1b3c35486ab02f616f42e785c70d9e004c000800b0052005c276801c8017003400586cf188e004c0018113042e0574327871b0bea0a8413780cf00363344010866311ed006e449801b138a221a010cd9719a21c2433180210e4e24cc1988de6802b001c008890f14021e04393877f0ede13b407a801300b2005400188eb003e003448c8071010a1aec18f83130bc2223c01588c1015e0094011802f1152065411b402f801a03c40934025948202b200fc025003e245c01b894f000e03d40088e5d00b22e9400380f50022397402c83450006010449d401f805e007c00680250d660044001817b009613d4000851111d623ec46089190da61ffc18583310d56292c57c8b33080e08c454e402f803e00940038011000603d401788e9111623dc3328ef51b6a01642758086805f00340038039000603d4359804b002200bc02c8ba5002200fc44e888d112a27a4147403f80220034359803f066213d4021893d121213ac0ff8bdc808700441a2800d000633f4480804189d612ec023403f919e22fc0ec81a5118d00be0008477008a003c33f8af316aa0d54592828d05162d4456186a502c22d2c11a8a96803f0094001801f11d600bc0bd888a805f000c00686b3117a0fb40088be1114a0f8c47b8003000e00441a2815f0fca13d434f80f51cba164402c806f0c36141447785e70bc613a427584bb0086110c17a8db50b863224068866107c1007e012802f02f6001c07a801f00b200fc003800d0d6601045d28003001a1acc025804d113a22144f4804e809b000c00686b300960044288804d00a2014e21480a880a3144428d809f055a1dfa026c00700220d1400183810f12011e17a8db5155a28bc067865f0bc204dc032404181ea144446788a1174a231c21488c3099a02542d58a8a807f003400186b300960c1c0e2820b041a01ac064835f00ce010200fc003001a1acc0258011008a00fc023804d113a007c027cbb5194e027a026ce5d009a1dfc2148cf5124d00fe008800d17c222746698aa1007d013623b851100ee1f5c04f403f88ee13d401f800c808f22dc72e8884808b221c72e88ce807f022c18381c50416106464f83d7041900ee2868e62805f001c00680f5004a000428886d30d520614017856f00b100be288800701ea0614006847707c6302c60e8e630ed100960088003000e03d40098059004a23ac0bd888b1cba23da00ac001005e00544874039907a001a012c00701ea004c02c8011006a00944a789171cba00de0bd889a806b001c07a801300b2004400180010a22030c0bd80291dea) (ReplayFast.packedGroup 5 0xd1c07a80270d61000e07a80510da6060c07a8003007e0142001c6d10d9e05ec005800300221b2c0158ef10025002e36880450d4a000400c800f000e2e94214801f099a02a43248b3e80130d7c5d74003804a002402280190d56003401486cb008a012c015800300462f84005400d8d561b2c0228019005200ac1988023001e33f400a4009804a1aac3568bcd044201145ca800d0c7226c42a58dd90209000600085dd000d0006003842f0072010400b800102f600240158043003200bc007800707c604fc00a82c900263c7477880cf004a00b400e4001808204dc0178007002e0f8c00082c90012004c27c800f0cc600c40128ef11d8a00ac3e1850d177613a42218021090100c600382c9002601141f1817b0bba05640158be1003900be02080108047001c2158012803b002c00c800700520434001c1950005003635281908007000c574801d14b6008c02c8065001a2bac5738ae50aee01dc61240238852001a00ec0070852000c574801d15ce018c575805b15ca0f44216800315d20074573806315d62bd4011803b15c5008e0018ae9003a2b9c0318aeb00b62b942a98baf15e60f4401e85a915be15c403082b900462f940c481e3012618945668aa48047000c574801d15ce018c575805b15ca154c5d78af308f20f4401e85a915be15c4027401d808201a40018ae900460e8c0178aeb077a2b94018842d174a2bd4655803b15e22b8c22b8693003900c6085802f15d601dc220402f80d21054577800315d201b4572803d08062bb430a801108760242011c41515de01a40018ae90a5a15dc575806d15ca00f4201838515da1854008843f01210086214806a800700841ea8a5b077e2b9c1e48ae500f62bac017803100f200841ea8a5b00f62bac1e48ae5077e2b9c011800301ea151c2b28c3b08aa00cc3af879500e2184c2648005009200d415e8184806700841e48ae507aa296c03d8aeb077e0e3c573403180f62bac01083d514b60f2457283bf15ce015401180310aca01cc37786ed177e1d7461d806f08aa11dc6e0402f8aca1d5a011caf5004201ec575852100461644008843d000d008e290800e8043008403d8023041e28fc291800a804701ec575802114b6019c573848900e9008603e8ae300422b7c1008ca4804301ec5758ca300422b1c2488ae700be1e74572402180fe008457283cf15e2100c651847700fa2b8c03d84c108c2008c579848b09d2042c050840f006a31ec318402380f62bac2b382c30d0a18cc33587ad0e4232940f1805c8043328c03d8aeb00fa2b8c02f8ae7078a01a420a8af318a20b0c548807f08aa130457a8023174a0082011c0330a8e)) (q (ReplayFast.packedGroup 1 0x11c01c80110016000401a802b000a000c77886cb0045000e0088007001600040078037000a00940018de90eb20054214800905e6014c026400b8036) (ReplayFast.packedGroup 0 0x82))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26253 : (runProg 6 (evenMask 217) (s26253,get4 s26253 0) p26253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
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
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h78 h80 h88 h94 h95 h103 h104 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s26253 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4104 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1023,Z5675,Z1023,Z1023⟩,Z1960,(R u103 Z2823 103)⟩,⟨⟨(R Z162 u12 12),Z4888,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1292 93),Z6842,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2212,(R Z3049 u124 124)⟩,⟨⟨Z380,(R (R Z4995 u12 12) u76 76),Z380,Z380⟩,⟨Z1431,(R (R Z7571 u24 24) u88 88),Z1431,Z1431⟩,(R u109 (R u103 Z2410 103) 109),Z3422⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z5284,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1759,(R Z7832 u64 64),Z1759,Z1759⟩,(R u113 Z2615 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4534,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),Z5779,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u103 Z2019 103),Z2868⟩,⟨⟨(R u65 Z233 65),(R (R Z4937 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,(R (R Z7041 u24 24) u88 88),Z1343,Z1343⟩,Z2237,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z479,(R (R Z5015 u12 12) u76 76),Z479,Z479⟩,⟨(R u29 Z1475 29),(R (R Z7639 u24 24) u88 88),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u104 Z2478 104),Z3506⟩,⟨⟨Z921,Z5357,Z921,Z921⟩,(R u103 Z1810 103),Z2670,Z3827⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4708,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1121 u24 24),(R Z5867 u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u104 Z2082 104),(R Z2942 u125 125)⟩,⟨⟨(R u78 Z287 78),(R (R Z4955 u12 12) u76 76),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1376,(R (R Z7235 u24 24) u88 88),Z1376,Z1376⟩,Z2269,(R (R Z3260 u95 95) u125 125)⟩,⟨⟨(R Z536 u12 12),(R (R Z5042 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1567 29),(R (R Z7671 u24 24) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2521 113),Z3591⟩,⟨⟨Z960,Z5438,Z960,Z960⟩,(R u104 Z1850 104),Z2746,Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4770,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,(R (R Z6806 u24 24) u88 88),Z1186,Z1186⟩,Z2164,Z3000⟩,⟨⟨(R u103 Z335 103),(R (R Z4974 u12 12) u76 76),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1406,(R Z7500 u64 64),Z1406,Z1406⟩,(R u45 Z2312 45),Z3331⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z5217,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7722 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2558 113),Z3651⟩,⟨⟨Z988,Z5553,Z988,Z988⟩,(R Z1894 u39 39),Z2787,(R (R Z4067 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4112 u12 12) u76 76) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1035,Z5698,Z1035,Z1035⟩,Z1969,(R u103 Z2830 103)⟩,⟨⟨Z177,(R (R Z4923 u12 12) u76 76),Z177,Z177⟩,⟨Z1307,(R Z6855 u64 64),Z1307,Z1307⟩,Z2220,Z3060⟩,⟨⟨(R u104 (R u80 Z394 80) 104),(R (R (R Z4999 u12 12) u76 76) u124 124),(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨Z1450,(R (R Z7576 u24 24) u88 88),Z1450,Z1450⟩,(R u109 Z2421 109),Z3462⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5300 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1763,Z2628,Z3763⟩⟩,⟨⟨⟨Z35,Z4600,Z35,Z35⟩,⟨(R u93 Z1083 93),(R Z5804 u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u104 (R u103 Z2057 103) 104),Z2877⟩,⟨⟨Z250,(R (R Z4941 u12 12) u76 76),Z250,Z250⟩,⟨Z1353,(R (R Z7107 u24 24) u88 88),Z1353,Z1353⟩,Z2241,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u78 Z492 78),(R (R Z5020 u12 12) u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 Z1493 93),(R (R Z7643 u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2492 49),Z3531⟩,⟨⟨Z926,Z5375,Z926,Z926⟩,Z1821,Z2677,Z3848⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4737 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1140,(R (R (R Z6489 u24 24) u64 64) u88 88),Z1140,Z1140⟩,(R u109 Z2110 109),Z2962⟩,⟨⟨Z292,(R (R Z4960 u12 12) u76 76),Z292,Z292⟩,⟨Z1384,(R (R Z7320 u24 24) u88 88),Z1384,Z1384⟩,(R (R Z2291 u76 76) u124 124),(R u126 Z3293 126)⟩,⟨⟨Z551,(R (R Z5047 u12 12) u76 76),Z551,Z551⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z7677 u24 24) u64 64) u88 88),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2526 49),Z3614⟩,⟨⟨Z969,(R Z5491 u124 124),Z969,Z969⟩,(R u104 Z1855 104),Z2764,Z3886⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4789,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1195 u88 88) u95 95),(R (R Z6819 u24 24) u88 88),(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,Z2178,Z3018⟩,⟨⟨(R u103 Z342 103),(R (R Z4979 u12 12) u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1411 u95 95),(R (R Z7505 u24 24) u88 88),(R Z1411 u95 95),(R Z1411 u95 95)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3339⟩,⟨⟨(R Z746 u16 16),Z5229,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1712,Z7735,Z1712,Z1712⟩,(R u49 Z2587 49),Z3677⟩,⟨⟨Z993,(R Z5578 u124 124),Z993,Z993⟩,(R u109 (R u103 Z1911 103) 109),Z2794,(R (R Z4075 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4236,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1039,Z5716,Z1039,Z1039⟩,(R u104 (R u103 Z2007 103) 104),Z2835⟩,⟨⟨(R Z189 u76 76),(R (R Z4927 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1329,(R (R Z6947 u24 24) u88 88),Z1329,Z1329⟩,Z2224,Z3067⟩,⟨⟨(R u65 Z434 65),(R (R Z5005 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1465 u76 76) u124 124),Z7616,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,Z2435,Z3488⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5306,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1789,Z2646,Z3793⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4655,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1101,(R Z5844 u124 124),Z1101,Z1101⟩,(R u104 (R u103 Z2061 103) 104),(R Z2888 u88 88)⟩,⟨⟨(R Z268 u14 14),(R (R Z4946 u12 12) u76 76),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1358 u94 94),(R (R Z7112 u24 24) u88 88),(R Z1358 u94 94),(R Z1358 u94 94)⟩,Z2245,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z504 78),(R (R Z5025 u12 12) u76 76),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u29 Z1505 29),(R (R Z7653 u24 24) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2508 113),Z3540⟩,⟨⟨Z931,Z5383,Z931,Z931⟩,Z1828,(R u113 Z2708 113),Z3861⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4741 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1146 u94 94),Z6543,(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u109 Z2122 109),(R u126 Z2979 126)⟩,⟨⟨Z302,(R (R Z4965 u12 12) u76 76),Z302,Z302⟩,⟨Z1389,(R (R Z7336 u24 24) u88 88),Z1389,Z1389⟩,(R u45 Z2298 45),(R u126 Z3306 126)⟩,⟨⟨Z557,(R (R Z5053 u12 12) u76 76),Z557,Z557⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7685 u24 24) u88 88),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2550 113),Z3618⟩,⟨⟨Z979,Z5502,Z979,Z979⟩,Z1860,Z2773,Z4016⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4814,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1200 u95 95),(R (R Z6825 u24 24) u88 88),(R Z1200 u95 95),(R Z1200 u95 95)⟩,(R Z2185 u110 110),Z3041⟩,⟨⟨(R u103 Z346 103),(R (R Z4985 u12 12) u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1415,(R (R Z7509 u24 24) u88 88),Z1415,Z1415⟩,Z2382,Z3359⟩,⟨⟨(R u80 Z755 80),Z5252,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1735,(R Z7753 u64 64),Z1735,Z1735⟩,(R u49 Z2591 49),Z3719⟩,⟨⟨Z1003,Z5593,Z1003,Z1003⟩,Z1943,Z2815,(R (R Z4084 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4352,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z5738,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u104 (R u103 Z2011 103) 104),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨(R u65 Z221 65),(R (R Z4932 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1336,(R (R (R Z6981 u24 24) u64 64) u88 88),Z1336,Z1336⟩,Z2231,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5009 u12 12) u76 76) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1471 29),(R (R Z7634 u24 24) u88 88),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3500⟩,⟨⟨Z901,Z5321,Z901,Z901⟩,(R u103 Z1798 103),Z2652,Z3801⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4676,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1117 u24 24),Z5859,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u104 (R u103 Z2065 103) 104),(R u113 Z2928 113)⟩,⟨⟨(R u78 Z282 78),(R (R Z4951 u12 12) u76 76),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1369,Z7121,Z1369,Z1369⟩,Z2253,Z3242⟩,⟨⟨Z525,(R (R Z5037 u12 12) u76 76),Z525,Z525⟩,⟨(R u29 Z1557 29),(R (R Z7667 u24 24) u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2513 113),Z3574⟩,⟨⟨Z936,Z5408,Z936,Z936⟩,Z1838,(R u113 Z2726 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4746 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,Z6770,Z1167,Z1167⟩,Z2151,(R u126 Z2991 126)⟩,⟨⟨Z308,(R (R Z4969 u12 12) u76 76),Z308,Z308⟩,⟨Z1396,Z7381,Z1396,Z1396⟩,(R u45 Z2303 45),Z3320⟩,⟨⟨(R Z561 u76 76),Z5203,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7691,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2554 113),Z3633⟩,⟨⟨Z983,Z5527,Z983,Z983⟩,Z1864,(R u126 Z2778 126),(R (R Z4056 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4861,Z141,Z141⟩,⟨(R u29 Z1261 29),Z6833,(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2197,Z3045⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4990 u12 12) u76 76),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1422,(R Z7521 u64 64),Z1422,Z1422⟩,(R u45 Z2394 45),Z3397⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z5278,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1752,(R Z7796 u64 64),Z1752,Z1752⟩,(R u113 Z2605 113),Z3735⟩,⟨⟨(R Z1011 u24 24),Z5643,(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R Z1950 u40 40),(R u103 Z2819 103),(R (R Z4099 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4107 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1025,Z5693,Z1025,Z1025⟩,(R u104 Z1962 104),(R u103 Z2827 103)⟩,⟨⟨Z164,(R Z4898 u124 124),Z164,Z164⟩,⟨(R u93 Z1293 93),(R Z6847 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2217,(R Z3050 u124 124)⟩,⟨⟨(R u80 Z381 80),(R (R Z4996 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1440,(R (R Z7572 u24 24) u88 88),Z1440,Z1440⟩,(R u109 Z2411 109),Z3424⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5297,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,Z1760,(R u113 Z2616 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4536,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),(R Z5780 u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u103 Z2021 103),Z2871⟩,⟨⟨(R u65 Z239 65),(R (R Z4938 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1347,(R (R Z7056 u24 24) u88 88),Z1347,Z1347⟩,Z2238,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z5016 u12 12) u76 76),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u29 Z1476 29),(R (R Z7640 u24 24) u88 88),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u104 (R u80 Z2479 80) 104),Z3512⟩,⟨⟨Z922,Z5358,Z922,Z922⟩,Z1815,Z2673,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4734 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,(R (R Z6449 u24 24) u88 88),Z1127,Z1127⟩,Z2083,Z2946⟩,⟨⟨(R u78 Z288 78),(R (R Z4956 u12 12) u76 76),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1380,(R (R Z7236 u24 24) u88 88),Z1380,Z1380⟩,Z2270,(R (R Z3261 u95 95) u125 125)⟩,⟨⟨(R Z537 u12 12),(R (R Z5043 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1568 29),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2522,Z3595⟩,⟨⟨Z962,Z5448,Z962,Z962⟩,(R u104 Z1851 104),Z2747,Z3883⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4780,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1187,Z6809,Z1187,Z1187⟩,Z2165,Z3005⟩,⟨⟨(R u103 Z336 103),(R (R Z4975 u12 12) u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1407 u95 95),(R (R Z7501 u24 24) u88 88),(R Z1407 u95 95),(R Z1407 u95 95)⟩,(R u109 Z2318 109),Z3333⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z5221,(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7730,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2577 49),Z3668⟩,⟨⟨Z989,Z5572,Z989,Z989⟩,(R u109 (R u103 Z1899 103) 109),Z2789,(R (R Z4068 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4119 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1036 u88 88),(R Z5699 u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R Z1975 u110 110),Z2831⟩,⟨⟨Z179,(R (R Z4924 u12 12) u76 76),Z179,Z179⟩,⟨Z1321,Z6863,Z1321,Z1321⟩,Z2221,Z3061⟩,⟨⟨(R u104 (R u80 Z397 80) 104),(R (R Z5001 u12 12) u76 76),(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R (R Z7577 u24 24) u64 64) u88 88),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u109 (R u103 Z2422 103) 109),Z3463⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5302,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1786 u39 39),Z2633,Z3764⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4603,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1088 93),Z5806,(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u104 (R u103 Z2058 103) 104),(R u104 Z2878 104)⟩,⟨⟨Z251,(R (R Z4942 u12 12) u76 76),Z251,Z251⟩,⟨(R Z1354 u94 94),(R (R Z7108 u24 24) u88 88),(R Z1354 u94 94),(R Z1354 u94 94)⟩,Z2242,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z495,(R (R Z5022 u12 12) u76 76),Z495,Z495⟩,⟨(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125),(R (R Z7645 u24 24) u88 88),(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125),(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125)⟩,(R u49 Z2505 49),Z3533⟩,⟨⟨Z927,Z5377,Z927,Z927⟩,Z1822,(R Z2679 u124 124),Z3854⟩⟩,⟨⟨⟨Z87,(R (R Z4738 u12 12) u76 76),Z87,Z87⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z6529 u64 64),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,(R u109 Z2115 109),(R Z2969 u62 62)⟩,⟨⟨(R u78 Z293 78),(R (R Z4961 u12 12) u76 76),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1385,Z7323,Z1385,Z1385⟩,(R (R Z2293 u76 76) u124 124),(R u126 Z3294 126)⟩,⟨⟨Z554,(R (R (R Z5048 u12 12) u76 76) u124 124),Z554,Z554⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7680 u24 24) u88 88),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2529 49),Z3615⟩,⟨⟨Z970,(R Z5496 u124 124),Z970,Z970⟩,(R u104 Z1856 104),(R u126 Z2768 126),(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4790,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1196 u88 88) u95 95),(R (R Z6820 u24 24) u88 88),(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,Z2182,Z3023⟩,⟨⟨Z343,(R (R Z4980 u12 12) u76 76),Z343,Z343⟩,⟨(R Z1412 u95 95),(R (R Z7506 u24 24) u88 88),(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R u45 Z2330 45),Z3341⟩,⟨⟨(R Z747 u16 16),Z5230,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1723,(R Z7740 u64 64),Z1723,Z1723⟩,(R u49 Z2588 49),Z3679⟩,⟨⟨Z997,Z5580,Z997,Z997⟩,(R u109 (R u103 Z1912 103) 109),Z2796,(R (R Z4077 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4252,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1040 u88 88),Z5718,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u104 (R u103 Z2008 103) 104),Z2840⟩,⟨⟨Z190,(R (R Z4928 u12 12) u76 76),Z190,Z190⟩,⟨Z1330,(R (R Z6971 u24 24) u88 88),Z1330,Z1330⟩,Z2225,Z3068⟩,⟨⟨(R u65 Z440 65),(R (R Z5006 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1468 29),(R Z7617 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R Z2456 u40 40) u64 64),Z3489⟩,⟨⟨Z883,(R Z5307 u124 124),Z883,Z883⟩,(R Z1791 u39 39),Z2647,Z3794⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4672,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1102,Z5849,Z1102,Z1102⟩,(R u104 (R u103 Z2062 103) 104),(R u49 Z2895 49)⟩,⟨⟨(R u78 Z275 78),(R (R Z4947 u12 12) u76 76),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R Z1359 u94 94),(R (R Z7115 u24 24) u88 88),(R Z1359 u94 94),(R Z1359 u94 94)⟩,Z2247,(R Z3234 u64 64)⟩,⟨⟨Z505,(R (R (R Z5026 u12 12) u76 76) u124 124),Z505,Z505⟩,⟨(R u29 Z1554 29),(R (R Z7654 u24 24) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2509 113),Z3542⟩,⟨⟨Z932,Z5384,Z932,Z932⟩,Z1832,(R u113 Z2713 113),Z3863⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4742 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z6736 u24 24) u88 88),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,Z2133,Z2982⟩,⟨⟨Z303,(R (R Z4966 u12 12) u76 76),Z303,Z303⟩,⟨Z1390,(R (R Z7340 u24 24) u88 88),Z1390,Z1390⟩,(R u45 Z2299 45),(R Z3315 u124 124)⟩,⟨⟨Z558,(R (R (R Z5055 u12 12) u76 76) u124 124),Z558,Z558⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z7686 u24 24) u64 64) u88 88),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2551 113),Z3619⟩,⟨⟨Z980,Z5515,Z980,Z980⟩,(R u104 Z1861 104),(R u126 Z2774 126),Z4036⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4825,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1254,(R (R Z6826 u24 24) u88 88),Z1254,Z1254⟩,(R Z2187 u110 110),Z3042⟩,⟨⟨Z347,(R (R Z4986 u12 12) u76 76),Z347,Z347⟩,⟨Z1417,(R (R Z7510 u24 24) u88 88),Z1417,Z1417⟩,(R u45 Z2383 45),Z3372⟩,⟨⟨(R u80 Z757 80),Z5253,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1736,Z7776,Z1736,Z1736⟩,(R u113 Z2602 113),Z3722⟩,⟨⟨Z1004,Z5619,Z1004,Z1004⟩,(R Z1945 u40 40),(R u103 Z2816 103),(R (R Z4087 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4435,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1050 29),(R Z5740 u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u104 (R u103 Z2012 103) 104),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨(R u65 Z226 65),(R (R Z4933 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1337,Z6985,Z1337,Z1337⟩,Z2232,(R Z3077 u64 64)⟩,⟨⟨(R Z455 u77 77),(R (R Z5011 u12 12) u76 76),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1472 29),(R (R Z7636 u24 24) u88 88),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3501⟩,⟨⟨Z906,Z5335,Z906,Z906⟩,Z1799,Z2661,Z3818⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4680,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1118 u24 24),(R Z5861 u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u104 (R u103 Z2066 103) 104),(R u113 Z2933 113)⟩,⟨⟨Z283,(R (R Z4952 u12 12) u76 76),Z283,Z283⟩,⟨Z1370,(R Z7127 u64 64),Z1370,Z1370⟩,Z2254,Z3243⟩,⟨⟨Z528,(R (R Z5038 u12 12) u76 76),Z528,Z528⟩,⟨(R u29 Z1564 29),(R (R Z7668 u24 24) u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2515 113),Z3575⟩,⟨⟨Z941,(R Z5409 u124 124),Z941,Z941⟩,(R u104 Z1845 104),(R Z2731 u125 125),Z3875⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4747 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1169 u24 24),(R (R Z6794 u24 24) u88 88),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2157,Z2992⟩,⟨⟨Z314,(R (R Z4970 u12 12) u76 76),Z314,Z314⟩,⟨Z1400,(R Z7382 u64 64),Z1400,Z1400⟩,(R u45 Z2304 45),Z3325⟩,⟨⟨(R Z562 u76 76),Z5204,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7698,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2555 113),Z3641⟩,⟨⟨Z984,Z5531,Z984,Z984⟩,Z1868,Z2779,(R (R Z4059 u12 12) u76 76)⟩⟩,⟨⟨⟨Z147,Z4869,Z147,Z147⟩,⟨(R u93 Z1281 93),(R Z6838 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2199,(R Z3046 u124 124)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z4991 u12 12) u76 76),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1424,(R Z7556 u64 64),Z1424,Z1424⟩,(R u45 Z2395 45),Z3399⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z5279,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1753,Z7821,Z1753,Z1753⟩,(R u113 Z2612 113),Z3737⟩,⟨⟨(R Z1015 u24 24),(R Z5644 u124 124),(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R u104 Z1953 104),Z2820,(R (R Z4100 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4108 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1029,(R Z5695 u124 124),Z1029,Z1029⟩,(R u104 Z1963 104),Z2828⟩,⟨⟨(R Z165 u12 12),(R (R Z4921 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1299 93),Z6849,(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2218,Z3054⟩,⟨⟨(R u104 Z386 104),(R (R Z4997 u12 12) u76 76),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1441,(R (R Z7574 u24 24) u88 88),Z1441,Z1441⟩,(R u109 (R u103 Z2419 103) 109),Z3427⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z5298,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,Z1761,(R u113 Z2617 113),Z3761⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4595,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),(R Z5799 u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u103 Z2022 103),(R u104 Z2872 104)⟩,⟨⟨(R Z244 u77 77),(R (R Z4939 u12 12) u76 76),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1348,(R (R Z7083 u24 24) u88 88),Z1348,Z1348⟩,Z2239,(R u126 Z3195 126)⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z5017 u12 12) u76 76),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u29 Z1477 29),(R (R Z7641 u24 24) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u80 Z2480 80),Z3527⟩,⟨⟨Z923,(R Z5360 u124 124),Z923,Z923⟩,Z1818,(R Z2675 u124 124),Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4735 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,(R (R Z6451 u24 24) u88 88),Z1128,Z1128⟩,(R u45 Z2084 45),Z2949⟩,⟨⟨(R u78 Z290 78),(R (R Z4957 u12 12) u76 76),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1382,(R (R (R Z7237 u24 24) u64 64) u88 88),Z1382,Z1382⟩,Z2273,(R (R Z3263 u95 95) u125 125)⟩,⟨⟨Z538,(R (R (R Z5044 u12 12) u76 76) u124 124),Z538,Z538⟩,⟨(R u29 Z1569 29),(R (R Z7674 u24 24) u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2524 49),Z3596⟩,⟨⟨Z967,Z5449,Z967,Z967⟩,Z1853,Z2750,Z3884⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4783,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1190,(R Z6817 u64 64),Z1190,Z1190⟩,Z2172,Z3006⟩,⟨⟨Z340,(R (R (R Z4976 u12 12) u76 76) u124 124),Z340,Z340⟩,⟨(R Z1408 u95 95),(R (R Z7502 u24 24) u88 88),(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R u109 Z2319 109),Z3335⟩,⟨⟨Z724,Z5225,Z724,Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7732 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2578 49),Z3671⟩,⟨⟨Z991,Z5576,Z991,Z991⟩,(R u109 Z1905 109),Z2791,(R (R Z4069 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4120 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1037 u88 88),Z5701,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u104 (R u103 Z2004 103) 104),(R u103 Z2832 103)⟩,⟨⟨Z183,(R (R Z4925 u12 12) u76 76),Z183,Z183⟩,⟨Z1322,(R Z6868 u64 64),Z1322,Z1322⟩,Z2222,Z3062⟩,⟨⟨(R u1 Z408 1),(R (R Z5002 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1463 u76 76) u124 124),Z7581,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,(R u109 (R u103 Z2423 103) 109),Z3464⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5303,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1787 u39 39),Z2639,Z3767⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4604,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1091,(R Z5808 u124 124),Z1091,Z1091⟩,(R u104 (R u103 Z2059 103) 104),(R u104 Z2880 104)⟩,⟨⟨Z259,(R (R Z4943 u12 12) u76 76),Z259,Z259⟩,⟨(R Z1355 u94 94),(R (R Z7109 u24 24) u88 88),(R Z1355 u94 94),(R Z1355 u94 94)⟩,Z2243,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u78 Z502 78),(R (R Z5023 u12 12) u76 76),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1501 29),(R (R Z7646 u24 24) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2506 113),Z3534⟩,⟨⟨Z928,(R Z5379 u124 124),Z928,Z928⟩,Z1826,(R Z2680 u124 124),Z3857⟩⟩,⟨⟨⟨Z88,(R (R Z4739 u12 12) u76 76),Z88,Z88⟩,⟨(R (R Z1143 u88 88) u94 94),Z6533,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,(R u109 Z2116 109),(R Z2972 u62 62)⟩,⟨⟨Z296,(R (R Z4962 u12 12) u76 76),Z296,Z296⟩,⟨Z1386,(R (R Z7332 u24 24) u88 88),Z1386,Z1386⟩,(R (R Z2294 u76 76) u124 124),Z3299⟩,⟨⟨Z555,(R (R Z5050 u12 12) u76 76),Z555,Z555⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z7681 u24 24) u64 64) u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2532 49),Z3616⟩,⟨⟨Z971,Z5498,Z971,Z971⟩,(R u104 Z1857 104),(R u126 Z2769 126),Z3984⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4795,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1198 u88 88) u95 95),(R (R Z6822 u24 24) u88 88),(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,(R Z2183 u110 110),Z3037⟩,⟨⟨(R u103 Z344 103),(R (R Z4982 u12 12) u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1413,(R (R Z7507 u24 24) u88 88),Z1413,Z1413⟩,(R u45 Z2331 45),Z3351⟩,⟨⟨(R Z748 u16 16),Z5231,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1729,Z7748,Z1729,Z1729⟩,(R u49 Z2589 49),Z3708⟩,⟨⟨Z998,Z5583,Z998,Z998⟩,Z1924,Z2805,(R (R Z4079 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4343,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1041 u88 88),Z5720,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u104 (R u103 Z2009 103) 104),Z2841⟩,⟨⟨(R Z192 u76 76),(R (R Z4930 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1333,(R (R Z6975 u24 24) u88 88),Z1333,Z1333⟩,Z2229,Z3072⟩,⟨⟨(R u65 Z441 65),(R (R Z5007 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1469 29),(R Z7622 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R Z2457 u16 16) u40 40),Z3496⟩,⟨⟨Z894,Z5309,Z894,Z894⟩,(R u103 Z1796 103),Z2648,Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4673,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,Z5853,Z1114,Z1114⟩,(R u104 (R u103 Z2063 103) 104),(R u113 Z2921 113)⟩,⟨⟨Z276,(R (R Z4948 u12 12) u76 76),Z276,Z276⟩,⟨Z1360,(R (R Z7116 u24 24) u88 88),Z1360,Z1360⟩,Z2248,(R Z3235 u64 64)⟩,⟨⟨(R Z509 u76 76),(R (R Z5028 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1555 29),(R (R Z7657 u24 24) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2511 113),Z3564⟩,⟨⟨Z933,(R Z5405 u124 124),Z933,Z933⟩,Z1833,(R u113 Z2714 113),Z3864⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4744 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z6766,Z1148,Z1148⟩,Z2136,(R u126 Z2989 126)⟩,⟨⟨Z305,(R (R Z4967 u12 12) u76 76),Z305,Z305⟩,⟨Z1394,(R (R Z7341 u24 24) u88 88),Z1394,Z1394⟩,(R u45 Z2300 45),Z3317⟩,⟨⟨(R Z559 u76 76),Z5194,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u80 Z1651 80),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u113 Z2552 113),Z3620⟩,⟨⟨Z981,Z5516,Z981,Z981⟩,(R u104 Z1862 104),(R u126 Z2775 126),Z4048⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4849,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2188 u110 110),Z3043⟩,⟨⟨Z353,(R (R Z4987 u12 12) u76 76),Z353,Z353⟩,⟨Z1418,(R (R (R Z7511 u24 24) u64 64) u88 88),Z1418,Z1418⟩,(R u45 Z2385 45),Z3385⟩,⟨⟨(R u80 Z759 80),Z5254,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1737,Z7780,Z1737,Z1737⟩,(R u113 Z2603 113),Z3724⟩,⟨⟨Z1005,Z5638,Z1005,Z1005⟩,(R Z1947 u40 40),Z2817,(R (R Z4088 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4488,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1051 29),(R Z5744 u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R u104 (R u103 Z2013 103) 104),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4934 u12 12) u76 76) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,(R Z6991 u64 64),Z1341,Z1341⟩,Z2235,(R Z3078 u64 64)⟩,⟨⟨Z459,(R (R Z5012 u12 12) u76 76),Z459,Z459⟩,⟨(R u29 Z1473 29),(R (R Z7637 u24 24) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3503⟩,⟨⟨Z907,Z5339,Z907,Z907⟩,(R u103 Z1808 103),Z2664,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4696,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1119 u24 24),(R Z5863 u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u104 Z2068 104),(R u113 Z2934 113)⟩,⟨⟨(R u78 Z284 78),(R (R Z4953 u12 12) u76 76),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1374,(R (R Z7176 u24 24) u88 88),Z1374,Z1374⟩,Z2256,(R Z3258 u125 125)⟩,⟨⟨Z531,(R (R (R Z5039 u12 12) u76 76) u124 124),Z531,Z531⟩,⟨(R u29 Z1565 29),(R (R Z7669 u24 24) u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2516 113),Z3579⟩,⟨⟨Z958,Z5411,Z958,Z958⟩,Z1848,Z2734,Z3880⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4748 u12 12) u76 76) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1170 u24 24),Z6799,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2158,(R Z2996 u124 124)⟩,⟨⟨Z317,(R (R Z4972 u12 12) u76 76),Z317,Z317⟩,⟨Z1401,(R Z7397 u64 64),Z1401,Z1401⟩,(R u45 Z2305 45),Z3326⟩,⟨⟨(R Z563 u76 76),Z5207,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7715,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2556 113),Z3642⟩,⟨⟨Z985,Z5541,Z985,Z985⟩,Z1871,(R u126 Z2780 126),(R (R Z4061 u12 12) u76 76)⟩⟩,⟨⟨⟨Z148,Z4885,Z148,Z148⟩,⟨(R u93 Z1286 93),Z6839,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2209,(R Z3047 u124 124)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z4992 u12 12) u76 76),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1426,(R (R Z7567 u24 24) u88 88),Z1426,Z1426⟩,(R u45 Z2398 45),Z3413⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z5280,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1754,(R Z7822 u64 64),Z1754,Z1754⟩,(R u113 Z2613 113),Z3756⟩,⟨⟨Z1017,Z5646,Z1017,Z1017⟩,(R u104 Z1954 104),(R u103 Z2821 103),(R (R Z4101 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4111 u12 12) u76 76) u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1031,Z5697,Z1031,Z1031⟩,(R u104 Z1966 104),(R u103 Z2829 103)⟩,⟨⟨Z173,(R (R Z4922 u12 12) u76 76),Z173,Z173⟩,⟨Z1304,Z6850,Z1304,Z1304⟩,Z2219,Z3056⟩,⟨⟨(R u80 Z390 80),(R (R Z4998 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1444,(R (R Z7575 u24 24) u88 88),Z1444,Z1444⟩,(R u109 Z2420 109),Z3460⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5299,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1762,Z2626,Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4596,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),Z5801,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u103 Z2029 103),(R u104 Z2874 104)⟩,⟨⟨Z247,(R (R Z4940 u12 12) u76 76),Z247,Z247⟩,⟨Z1349,(R (R Z7095 u24 24) u88 88),Z1349,Z1349⟩,Z2240,(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨⟨(R u78 Z491 78),(R (R (R Z5018 u12 12) u76 76) u124 124),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1483 29),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u104 (R u80 Z2481 80) 104),Z3528⟩,⟨⟨Z924,Z5363,Z924,Z924⟩,Z1820,(R Z2676 u124 124),Z3832⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4736 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1131,(R (R Z6467 u24 24) u88 88),Z1131,Z1131⟩,(R u45 Z2090 45),Z2950⟩,⟨⟨(R u78 Z291 78),(R (R Z4959 u12 12) u76 76),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1383,(R (R Z7308 u24 24) u88 88),Z1383,Z1383⟩,(R Z2290 u76 76),(R u126 Z3292 126)⟩,⟨⟨Z550,(R (R Z5046 u12 12) u76 76),Z550,Z550⟩,⟨Z1606,(R (R Z7676 u24 24) u88 88),Z1606,Z1606⟩,(R u49 Z2525 49),Z3613⟩,⟨⟨Z968,Z5488,Z968,Z968⟩,Z1854,(R u126 Z2762 126),Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4785,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,(R (R Z6818 u24 24) u88 88),Z1193,Z1193⟩,Z2176,Z3009⟩,⟨⟨(R u103 Z341 103),(R (R Z4978 u12 12) u76 76),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1409 u95 95),(R (R Z7503 u24 24) u88 88),(R Z1409 u95 95),(R Z1409 u95 95)⟩,(R u109 Z2322 109),Z3337⟩,⟨⟨(R Z745 u16 16),Z5228,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7734,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2579 49),Z3672⟩,⟨⟨Z992,Z5577,Z992,Z992⟩,(R u109 Z1906 109),Z2792,(R (R Z4071 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4199,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1038 u88 88),Z5712,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u104 (R u103 Z2006 103) 104),(R u103 Z2833 103)⟩,⟨⟨(R Z188 u76 76),(R (R Z4926 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1327,(R Z6873 u64 64),Z1327,Z1327⟩,Z2223,Z3066⟩,⟨⟨(R u1 Z421 1),(R (R Z5003 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z7587 u64 64),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,(R u109 Z2424 109),Z3465⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5304 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z1788 u39 39),Z2645,Z3773⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4611 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,Z5810,Z1095,Z1095⟩,(R u104 (R u103 Z2060 103) 104),(R u104 Z2883 104)⟩,⟨⟨Z263,(R (R Z4945 u12 12) u76 76),Z263,Z263⟩,⟨(R Z1356 u94 94),(R (R Z7111 u24 24) u88 88),(R Z1356 u94 94),(R Z1356 u94 94)⟩,Z2244,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z503 78),(R (R Z5024 u12 12) u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1502 29),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2507 113),Z3536⟩,⟨⟨Z930,Z5381,Z930,Z930⟩,Z1827,Z2705,Z3860⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4740 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1145 u88 88) u94 94),Z6541,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,(R u109 Z2121 109),(R u126 Z2978 126)⟩,⟨⟨Z300,(R (R (R Z4963 u12 12) u76 76) u124 124),Z300,Z300⟩,⟨Z1388,(R (R Z7334 u24 24) u88 88),Z1388,Z1388⟩,(R u45 Z2297 45),(R u126 Z3305 126)⟩,⟨⟨Z556,(R (R (R Z5051 u12 12) u76 76) u124 124),Z556,Z556⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z7684 u24 24) u64 64) u88 88),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2549 113),Z3617⟩,⟨⟨Z972,Z5499,Z972,Z972⟩,Z1859,(R u126 Z2771 126),Z3996⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4798,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1199 u88 88) u95 95),(R (R Z6823 u24 24) u88 88),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,(R Z2184 u110 110),Z3038⟩,⟨⟨(R u103 Z345 103),(R (R Z4984 u12 12) u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1414,(R (R Z7508 u24 24) u88 88),Z1414,Z1414⟩,(R u45 Z2334 45),Z3352⟩,⟨⟨Z750,Z5241,Z750,Z750⟩,⟨Z1730,Z7752,Z1730,Z1730⟩,(R u49 Z2590 49),Z3716⟩,⟨⟨Z999,Z5592,Z999,Z999⟩,Z1931,(R Z2813 u39 39),(R (R Z4083 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4348,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,Z5733,Z1042,Z1042⟩,(R u104 (R u103 Z2010 103) 104),(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R Z193 u76 76),(R (R Z4931 u12 12) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1335,(R (R Z6980 u24 24) u88 88),Z1335,Z1335⟩,Z2230,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z5008 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1470 29),(R (R Z7633 u24 24) u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R Z2458 u16 16) u64 64),Z3498⟩,⟨⟨Z900,(R Z5311 u124 124),Z900,Z900⟩,(R u103 Z1797 103),Z2651,Z3800⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4675,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1116 u24 24),Z5856,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u104 (R u103 Z2064 103) 104),(R u113 Z2927 113)⟩,⟨⟨(R u78 Z281 78),(R (R (R Z4949 u12 12) u76 76) u124 124),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1368,(R (R (R Z7117 u24 24) u64 64) u88 88),Z1368,Z1368⟩,Z2250,Z3237⟩,⟨⟨Z512,(R (R Z5036 u12 12) u76 76),Z512,Z512⟩,⟨(R u29 Z1556 29),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2512 113),Z3572⟩,⟨⟨Z934,Z5407,Z934,Z934⟩,Z1834,(R u113 Z2720 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4745 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1161,(R (R Z6767 u24 24) u88 88),Z1161,Z1161⟩,Z2150,(R u126 Z2990 126)⟩,⟨⟨Z306,(R (R Z4968 u12 12) u76 76),Z306,Z306⟩,⟨Z1395,(R (R (R Z7342 u24 24) u64 64) u88 88),Z1395,Z1395⟩,(R u45 Z2301 45),Z3319⟩,⟨⟨(R Z560 u76 76),Z5199,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u95 95),Z7690,(R (R (R Z1654 u88 88) u94 94) u95 95),(R (R (R Z1654 u88 88) u94 94) u95 95)⟩,(R u113 Z2553 113),Z3632⟩,⟨⟨Z982,Z5521,Z982,Z982⟩,(R u104 Z1863 104),(R u126 Z2777 126),(R (R Z4055 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,Z4855,Z139,Z139⟩,⟨(R u29 Z1260 29),Z6832,(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2189,Z3044⟩,⟨⟨Z354,(R (R (R Z4988 u12 12) u76 76) u124 124),Z354,Z354⟩,⟨Z1420,Z7515,Z1420,Z1420⟩,(R u45 Z2386 45),Z3395⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z5271,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨Z1749,(R Z7781 u64 64),Z1749,Z1749⟩,(R u113 Z2604 113),Z3733⟩,⟨⟨Z1009,Z5642,Z1009,Z1009⟩,(R Z1948 u40 40),Z2818,(R (R Z4095 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1057 29),Z5746,(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u103 Z2016 103),Z2867⟩,⟨⟨(R u65 Z232 65),(R (R Z4936 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1342,Z7019,Z1342,Z1342⟩,Z2236,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z469,(R (R Z5014 u12 12) u76 76),Z469,Z469⟩,⟨(R u29 Z1474 29),(R (R Z7638 u24 24) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u104 (R u80 Z2470 80) 104),Z3505⟩,⟨⟨Z920,Z5346,Z920,Z920⟩,(R u103 Z1809 103),Z2667,Z3826⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4700 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1120,Z5865,Z1120,Z1120⟩,(R u104 Z2072 104),(R u113 Z2939 113)⟩,⟨⟨Z285,(R (R Z4954 u12 12) u76 76),Z285,Z285⟩,⟨Z1375,(R (R Z7231 u24 24) u88 88),Z1375,Z1375⟩,Z2259,(R (R Z3259 u95 95) u125 125)⟩,⟨⟨(R Z535 u12 12),(R (R Z5041 u12 12) u76 76),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1566 29),(R (R Z7670 u24 24) u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2518 113),Z3589⟩,⟨⟨Z959,Z5430,Z959,Z959⟩,(R u104 Z1849 104),Z2737,Z3881⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4750 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1172 u24 24),(R Z6805 u64 64),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2159,Z2999⟩,⟨⟨(R Z326 u39 39),(R (R Z4973 u12 12) u76 76),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1402,(R (R Z7489 u24 24) u88 88),Z1402,Z1402⟩,(R u45 Z2310 45),Z3328⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5208,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7716,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2557 113),Z3649⟩,⟨⟨Z986,Z5552,Z986,Z986⟩,(R u45 Z1879 45),Z2783,(R (R Z4063 u12 12) u76 76)⟩⟩,⟨⟨⟨Z160,(R Z4886 u124 124),Z160,Z160⟩,⟨(R u93 Z1287 93),Z6841,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2210,(R Z3048 u124 124)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z4993 u12 12) u76 76),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1428,(R (R Z7569 u24 24) u88 88),Z1428,Z1428⟩,(R u109 Z2409 109),Z3418⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z5282 u124 124),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1755,Z7830,Z1755,Z1755⟩,(R u113 Z2614 113),Z3758⟩,⟨⟨Z1019,Z5653,Z1019,Z1019⟩,Z1957,Z2822,(R (R Z4103 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26253 ok26253)
