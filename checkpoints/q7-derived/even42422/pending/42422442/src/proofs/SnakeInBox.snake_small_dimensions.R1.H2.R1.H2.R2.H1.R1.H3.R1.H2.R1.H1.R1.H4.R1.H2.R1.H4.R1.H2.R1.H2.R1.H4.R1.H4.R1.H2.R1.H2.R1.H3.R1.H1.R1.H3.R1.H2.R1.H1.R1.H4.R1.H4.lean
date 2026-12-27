import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s34441 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 57349) (lf 57349)) (node (lf 1062952877763674276) (lf 139646433083459) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306960662733) (lf 1135006070466002996) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150666052578913616040) (lf 1130531062973005892) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 110512261111941) (lf 3506539) (lf 110512261111941) (lf 110512261111941)) (node (lf 134702591025317) (lf 92364211748904) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308436063285182484) (lf 117653516173376) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 1080995317913796782) (lf 1044936277747367944) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12282159251) (lf 94568939257900) (lf 12282159251) (lf 12282159251)) (node (lf 8389107765) (lf 9297978762848117375020) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608356753915930) (lf 1144046255204073550) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69827109511283) (lf 1044936279626416164) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 88859811120685952352403462) (lf 1144014369366499382) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 1080959575597252654) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693605) (lf 138001058480142) (lf 7315693605) (lf 7315693605)) (lf 2072827))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 139646433230915) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465414) (lf 900819985864589366) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792429645) (lf 972891874627551259) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3020005381) (lf 3424633) (lf 3020005381) (lf 3020005381)) (node (lf 11437512784544503578646) (lf 9150503887250951602216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441748119) (lf 1135039055815114816) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192107241) (lf 7969732107153134878732) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 221203) (lf 1144008874291871788) (lf 221203) (lf 221203)) (node (lf 12819292335) (lf 9150503889449974857772) (lf 12819292335) (lf 12819292335)) (node (lf 761933) (lf 1144050653250650208) (lf 761933) (lf 761933)) (node (lf 136905775538359) (lf 13154844740) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1384489) (lf 10939531328) (lf 1384489) (lf 1384489)) (node (lf 119310502125765) (lf 9371864819434403758126) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449944167) (lf 1130517865612050452) (lf 7449944167) (lf 7449944167)) (lf 14093884496544902529118))) (node (node (node (lf 11074117765) (lf 3359055) (lf 11074117765) (lf 11074117765)) (node (lf 7583834157) (lf 7527046293573482151976) (lf 7583834157) (lf 7583834157)) (node (lf 62128917192781) (lf 8855355989767643299894) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091565) (lf 16846094424) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95667109314694) (lf 3441023) (lf 95667109314694) (lf 95667109314694)) (node (lf 136901614297257) (lf 9372026945722454507560) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510288983) (lf 1117002666804510792) (lf 6510288983) (lf 6510288983)) (node (lf 9224480056519836713138) (lf 7674593210272011567118) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1351843) (lf 1080959575597105187) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 1135001672419639340) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 1130511267736879112) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957968232630) (lf 8560262135479863541828) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 101716168319113) (lf 139648916504640) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 9298239972726016966702) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 1130533258909286422) (lf 16040911015) (lf 16040911015)) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (node (lf 8929043885775664726162) (lf 810740296198815784) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 9298276005921082507318) (lf 16309215443) (lf 16309215443)) (node (lf 69826438324303) (lf 828739306377019400) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161436819) (lf 918841537642201128) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558540946620442) (lf 7527082324569524437036) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8120967257) (lf 9371909871923351961676) (lf 8120967257) (lf 8120967257)) (node (lf 7852564533) (lf 107762072190996) (lf 7852564533) (lf 7852564533))) (node (node (lf 125906229469349) (lf 107214464090164) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023060679) (lf 9297969756748374245422) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 1130494775330652172) (lf 1892547) (lf 1892547)) (node (lf 136905775456441) (lf 134154378182736) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15772016811) (lf 1080976068271767619) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 963869282075672628) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 1130538757541249062) (lf 136904835915977) (lf 136904835915977)) (lf 3424537)))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 1138821) (lf 1138821)) (node (lf 1062952877763625100) (lf 1080981571400237142) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132676) (lf 9298122882434240004148) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 1130538759554515012) (lf 15906726091) (lf 15906726091))) (node (node (lf 900812293645844612) (lf 3162479) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702322458773) (lf 1116985074618204200) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 138546787237952) (lf 48934106488855) (lf 48934106488855)) (node (lf 1974385) (lf 108860778528776) (lf 1974385) (lf 1974385))) (node (node (lf 14429642887) (lf 107213927071788) (lf 14429642887) (lf 14429642887)) (node (lf 1548469) (lf 94563235004460) (lf 1548469) (lf 1548469)) (node (lf 2056413) (lf 1080981565830070358) (lf 2056413) (lf 2056413)) (node (lf 69827109511255) (lf 8560262117887677497380) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 100616656707719) (lf 109964249595968) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874309) (lf 7527172397661583638574) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 1130522263255973902) (lf 15906709733) (lf 15906709733)) (lf 2072701))) (node (node (node (lf 4630585349) (lf 3178821) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260750) (lf 1135039060579942512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100949364644900102929432590) (lf 100062001102902) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824881924623630630988) (lf 1130534362313244752) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11610988677) (lf 3187075) (lf 11610988677) (lf 11610988677)) (node (lf 135802102669479) (lf 1080956277062484008) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 1144052852273938496) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919587536) (lf 12349177868) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1810581) (lf 878300895061114926) (lf 1810581) (lf 1810581)) (node (lf 17114325167) (lf 94564443078700) (lf 17114325167) (lf 17114325167)) (node (lf 1810637) (lf 9372081028500401651824) (lf 1810637) (lf 1810637)) (node (lf 136905775440087) (lf 13960151120) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 2751782921) (lf 131952334995520) (lf 2751782921) (lf 2751782921)) (node (lf 114912455614601) (lf 1116988373153202222) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986864231) (lf 1130533258775068692) (lf 7986864231) (lf 7986864231)) (lf 115457101795695841518534718))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 925737) (lf 9150359772062875484200) (lf 925737) (lf 925737)) (node (lf 7584096337) (lf 100062001217590) (lf 7584096337) (lf 7584096337)) (node (lf 130307497500845) (lf 1130538761970434152) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 663567) (lf 13086752803) (lf 663567) (lf 663567)) (node (lf 1116994424628740264) (lf 6715398563727063498796) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 66526963769431) (lf 9372026963314640552008) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306159669) (lf 12349194254) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1351717) (lf 1135002771930857507) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 9372026947921477763116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 1130531058946473992) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2039929) (lf 127556503011396) (lf 2039929) (lf 2039929))) (node (node (lf 828755251310133384) (lf 109957605818435) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8560226109437932765320) (lf 9372080992216517935150) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 16845553686) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 11363716799950764785700) (lf 8855247895680004816936) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 7852417093) (lf 963880277192015936) (lf 7852417093) (lf 7852417093)) (node (lf 61029808201775) (lf 7674485120582419595272) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 172051) (lf 1080956277062172707) (lf 172051) (lf 172051)) (node (lf 2056381) (lf 8855247897879028072492) (lf 2056381) (lf 2056381)) (node (lf 16644776150) (lf 9150666036628746534988) (lf 16644776150) (lf 16644776150)) (node (lf 139104664576181) (lf 118757188632596) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 125905692565637) (lf 1144021519816441908) (lf 125905692565637) (lf 125905692565637)) (node (lf 963880284776317062) (lf 819750794927980590) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925283) (lf 1130512367516958732) (lf 1925283) (lf 1925283)) (node (lf 136905641107641) (lf 130856380121176) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3020201997) (lf 1135019269370642508) (lf 3020201997) (lf 3020201997)) (node (lf 44535388872717) (lf 1135006070465888308) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 138003206307928) (lf 132506789388489) (lf 132506789388489)) (lf 3195173)))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 1138823) (lf 1138823)) (node (lf 7449468967) (lf 131952334995552) (lf 7449468967) (lf 7449468967)) (node (lf 8707854107422429315212) (lf 1135006070466150452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 1130517868967493702) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 3309935) (lf 9597722763) (lf 9597722763)) (node (lf 9002839869819446395028) (lf 7896107275837910876200) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65427317907527) (lf 1117010363385823296) (lf 65427317907527) (lf 65427317907527)) (node (lf 62129856913489) (lf 127552476479496) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1543675913) (lf 1080971124496269356) (lf 1543675913) (lf 1543675913)) (node (lf 2072765) (lf 1116987273641459756) (lf 2072765) (lf 2072765)) (node (lf 1728715) (lf 9150666042126304673878) (lf 1728715) (lf 1728715)) (node (lf 69826975260759) (lf 134151425392676) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 127005875364007) (lf 5235015715) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 9298059828740921819182) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 1130537656418992142) (lf 16443613413) (lf 16443613413)) (lf 14020088513050138345532))) (node (node (node (lf 2483200005) (lf 3211591) (lf 2483200005) (lf 2483200005)) (node (lf 385069) (lf 1144050653250650179) (lf 385069) (lf 385069)) (node (lf 62127843434573) (lf 1144014369366474806) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873069) (lf 13959651408) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828891447050372) (lf 3416479) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7010591510958326464662) (lf 9150548923247225389096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 1080973869248528456) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507124957392) (lf 8707836057283482812428) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1237135) (lf 107214061174830) (lf 1237135) (lf 1237135)) (node (lf 565315) (lf 1144008871808450604) (lf 565315) (lf 565315)) (node (lf 6510338127) (lf 138005084799003) (lf 6510338127) (lf 6510338127)) (node (lf 140204310421687) (lf 15570763880) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7046766629) (lf 136350381572160) (lf 7046766629) (lf 7046766629)) (node (lf 119311039013061) (lf 9150548926545760272430) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986798631) (lf 9932333076) (lf 7986798631) (lf 7986798631)) (lf 1148555360443547838))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (node (lf 3691421747) (lf 783718698434543656) (lf 3691421747) (lf 3691421747)) (node (lf 16107839688) (lf 8855401025763917086774) (lf 16107839688) (lf 16107839688)) (node (lf 8855504637150434525356) (lf 16846258284) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1225023080049508360) (lf 878297596123529256) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 499763) (lf 7895990184446622285868) (lf 499763) (lf 499763)) (node (lf 8120901719) (lf 112156629123148) (lf 8120901719) (lf 8120901719)) (node (lf 68727597867109) (lf 8781587005880947834894) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 88255274414894044227608610) (lf 1144021519413788718) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412634141899923931268) (lf 6715425586424339398702) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 1130538755527983112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 66528306077785) (lf 127556637229126) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1044936279962468488) (lf 1117002671837872200) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5302231115) (lf 7896026217641687826484) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487820840) (lf 16845668388) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3490059))) (node (node (node (lf 7305658333200028598407) (lf 3228003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973740181) (lf 7379517376979811090472) (lf 101716973740181) (lf 101716973740181)) (node (lf 7852466245) (lf 1144024264971190336) (lf 7852466245) (lf 7852466245)) (node (lf 132507192090799) (lf 828752500516749320) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12147925139) (lf 1144021519011135528) (lf 12147925139) (lf 12147925139)) (node (lf 1466539) (lf 819749694476828716) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 9372062994310682837068) (lf 778333) (lf 778333)) (node (lf 139104664461493) (lf 936849887629803542) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8412490009117514285188) (lf 107214598045750) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 9150404811357684154414) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 1130531059214909452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1121531563521802424) (lf 135255768875116) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 90673421238057828838834188) (lf 117660831105102) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344237589254090412032012) (lf 918833285265195060) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803273) (lf 138005085356148) (lf 136905372803273) (lf 136905372803273)) (lf 3162407)))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 131403384971431) (lf 138549404860512) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523106831) (lf 9372026952319524274228) (lf 44535523106831) (lf 44535523106831)) (node (lf 59930564993069) (lf 1130534361642156102) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 909820592747806859) (lf 3162487) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 65424633258007) (lf 9371846801737359360040) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151126) (lf 136347495694400) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584194665) (lf 7674485122781442850828) (lf 7584194665) (lf 7584194665))) (node (node (lf 1261056275651919880) (lf 1135001675037114412) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8523358271) (lf 8855337969871575646252) (lf 8523358271) (lf 8523358271)) (node (lf 1810525) (lf 1117024657037197408) (lf 1810525) (lf 1810525)) (node (lf 69826975031351) (lf 114360350015526) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8486322024707362447522) (lf 117653516058659) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745161) (lf 918829987938271278) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547813) (lf 1130494775867523092) (lf 16443547813) (lf 16443547813)) (lf 1139548160517701820))) (node (node (node (lf 10000343173) (lf 3375437) (lf 10000343173) (lf 10000343173)) (node (lf 532527) (lf 6420241649148895789096) (lf 532527) (lf 532527)) (node (lf 6510223439) (lf 9298059833138968330294) (lf 6510223439) (lf 6510223439)) (node (lf 139104396091621) (lf 1130534362850115672) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301723143) (lf 3539325) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651826838) (lf 1134999473396383784) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 9150548940839411433544) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443662547) (lf 135249326424076) (lf 16443662547) (lf 16443662547))) (node (node (lf 1826959) (lf 963865983540813870) (lf 1826959) (lf 1826959)) (node (lf 1614019) (lf 9298122878036193493036) (lf 1614019) (lf 1614019)) (node (lf 8523604047) (lf 1130485978969063432) (lf 8523604047) (lf 8523604047)) (node (lf 140204310192311) (lf 7969885260326791331908) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 92919941079177) (lf 138549404860480) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502109321) (lf 1116988373153349678) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 1130511268676403222) (lf 15638257863) (lf 15638257863)) (lf 3195139))) (node (node (node (lf 4764917767) (lf 3440987) (lf 4764917767) (lf 4764917767)) (node (lf 16308936883) (lf 8855220874082240544808) (lf 16308936883) (lf 16308936883)) (node (lf 942163) (lf 1135007169977778230) (lf 942163) (lf 942163)) (node (lf 1957999) (lf 1130538762775740532) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 107213658521640) (lf 12013707411) (lf 12013707411)) (node (lf 516139) (lf 9297942734051098345516) (lf 516139) (lf 516139)) (node (lf 729161) (lf 1144026463994495052) (lf 729161) (lf 729161)) (node (lf 8121131061) (lf 135249460641806) (lf 8121131061) (lf 8121131061))) (node (node (lf 99517413531813) (lf 98960543318068) (lf 99517413531813) (lf 99517413531813)) (node (lf 47834058006599) (lf 7896017207143898185774) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 1130484879725854732) (lf 1876163) (lf 1876163)) (node (lf 136905775554793) (lf 118761215164496) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745468587) (lf 112155421147203) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 9371765743541136310324) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205353373736) (lf 1130531060959739942) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3358995))) (node (node (node (lf 335881) (lf 3178857) (lf 335881) (lf 335881)) (node (lf 134702322573461) (lf 9150404808059149271080) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852302357) (lf 1080976068271767616) (lf 7852302357) (lf 7852302357)) (node (lf 140203773485231) (lf 7969741112153366380552) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3691175955) (lf 878300894926897196) (lf 3691175955) (lf 3691175955)) (node (lf 4362575925) (lf 7896026213243641315372) (lf 4362575925) (lf 4362575925)) (node (lf 778323) (lf 1144031961552699470) (lf 778323) (lf 778323)) (node (lf 1117027414004498612) (lf 118757322850326) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 30239724216359) (lf 1080963977066709046) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 918829986595995694) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 1130538755796418572) (lf 7047258181) (lf 7047258181)) (lf 2056315)) (node (node (lf 130304812884133) (lf 136347495546947) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 9371864822732938641460) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063144) (lf 1130512371275055172) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391789))))) (node (node (node (node (node (lf 286725) (lf 3473717) (lf 286725) (lf 286725)) (node (lf 1062944631225090188) (lf 139651063988302) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323533) (lf 1144013269854961716) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 1130533261996294212) (lf 7449976939) (lf 7449976939))) (node (node (lf 92368171745412) (lf 3195245) (lf 92368171745412) (lf 92368171745412)) (node (lf 134702591025301) (lf 963862685005905960) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262711091220) (lf 6443089984) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 1144046262788374702) (lf 12349145096) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14429642899) (lf 107213926957100) (lf 14429642899) (lf 14429642899)) (node (lf 8389107757) (lf 9371765739143089799212) (lf 8389107757) (lf 8389107757)) (node (lf 1827037) (lf 1135043453861691470) (lf 1827037) (lf 1827037)) (node (lf 66528440377431) (lf 1062950678135930916) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 100617059377319) (lf 1144021519950659638) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964745) (lf 1116988373153087534) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564549) (lf 1130511268139532302) (lf 7852564549) (lf 7852564549)) (lf 2089211))) (node (node (node (lf 1089541) (lf 3506497) (lf 1089541) (lf 1089541)) (node (lf 855780147877691534) (lf 139651063988320) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100948774286038799349235726) (lf 918834384642506806) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792429613) (lf 1130522267685158992) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5167751181) (lf 3449251) (lf 5167751181) (lf 5167751181)) (node (lf 11437512780695877238806) (lf 9298077839840896450600) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610110881991) (lf 1144046255204073536) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192107217) (lf 936849886958714892) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 221195) (lf 1144008871808360492) (lf 221195) (lf 221195)) (node (lf 1564855) (lf 9298077842039919706156) (lf 1564855) (lf 1564855)) (node (lf 1024093) (lf 1144052852273938528) (lf 1024093) (lf 1024093)) (node (lf 140204444672231) (lf 13289062470) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 2751782949) (lf 6442999872) (lf 2751782949) (lf 2751782949)) (node (lf 110514274869385) (lf 963865983540903982) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986815079) (lf 972858889278283796) (lf 7986815079) (lf 7986815079)) (lf 14093884496544902529086))) (node (node (node (lf 13221601413) (lf 3408207) (lf 13221601413) (lf 13221601413)) (node (lf 925741) (lf 7895981175048344272936) (lf 925741) (lf 925741)) (node (lf 6510223437) (lf 9150503894947532996662) (lf 6510223437) (lf 6510223437)) (node (lf 132507057627309) (lf 1130533264412213352) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1006739465) (lf 3473791) (lf 1006739465) (lf 1006739465)) (node (lf 136901614280873) (lf 9372062974519473537064) (lf 136901614280873) (lf 136901614280873)) (node (lf 5973401673) (lf 1135017065582428232) (lf 5973401673) (lf 5973401673)) (node (lf 2007157) (lf 91268994875406) (lf 2007157) (lf 2007157))) (node (node (lf 1368227) (lf 1080959579020197934) (lf 1368227) (lf 1368227)) (node (lf 5167980613) (lf 1144008871808598060) (lf 5167980613) (lf 5167980613)) (node (lf 12986944728738600517712) (lf 891787497707888648) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9150697582724241866934) (lf 8707836088069808390212) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 128105521160357) (lf 139646432993344) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906121) (lf 9372026949020989390894) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781959) (lf 1130534358420930582) (lf 16577781959) (lf 16577781959)) (lf 3416479))) (node (node (node (lf 13355786375) (lf 3440993) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 7379508369780556333096) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 9372080996614564446262) (lf 14430134419) (lf 14430134419)) (node (lf 69826438324271) (lf 7674476113383164837896) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 945853788350218387) (lf 963877533915988008) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1564861) (lf 810742496161595436) (lf 1564861) (lf 1564861)) (node (lf 8120901705) (lf 1080976068271931468) (lf 8120901705) (lf 8120901705)) (node (lf 112434676557187077582389300) (lf 108861583835156) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 125905424130181) (lf 1116999922052169780) (lf 125905424130181) (lf 125905424130181)) (node (lf 118210990497927) (lf 9371756733043346669614) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892515) (lf 138001058463756) (lf 1892515) (lf 1892515)) (node (lf 136905775325369) (lf 135253889826896) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8633859947400709554314) (lf 1080976073842098252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551710789) (lf 98962489475124) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915945) (lf 16845684774) (lf 136904835915945) (lf 136904835915945)) (lf 3490073)))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 1117010363385823299) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 9371909858729212428340) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 13153894427) (lf 15906726059) (lf 15906726059))) (node (node (lf 109962438189190) (lf 3211631) (lf 109962438189190) (lf 109962438189190)) (node (lf 6936804533563976614036) (lf 1134999473396121640) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254295) (lf 139646433083456) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856946281) (lf 114358336749576) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429905047) (lf 94568939520044) (lf 14429905047) (lf 14429905047)) (node (lf 16980091061) (lf 963864884029161516) (lf 16980091061) (lf 16980091061)) (node (lf 1827027) (lf 1117010363385905238) (lf 1827027) (lf 1827027)) (node (lf 69827109511223) (lf 8707836070477622345764) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 127005875314855) (lf 112155286831139) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120437257) (lf 900815588220796974) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 1130531059349127182) (lf 16443580645) (lf 16443580645)) (lf 14020088513050675347548))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664227982) (lf 1144046255204073539) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364644899552838074382) (lf 1080963973643763766) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016382146554406048989228) (lf 1130537660848177232) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13758472325) (lf 3219847) (lf 13758472325) (lf 13758472325)) (node (lf 135802102669463) (lf 1144006672785195048) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 918844280381472840) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507124990184) (lf 7969876222341210996748) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1548429) (lf 819750793317302307) (lf 1548429) (lf 1548429)) (node (lf 2089151) (lf 1080958476085739564) (lf 2089151) (lf 2089151)) (node (lf 2072797) (lf 137998641618964) (lf 2072797) (lf 2072797)) (node (lf 136905775440055) (lf 1044953873154637912) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 7046766631) (lf 131948912074816) (lf 7046766631) (lf 7046766631)) (node (lf 128107668906183) (lf 1135002771931119662) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927751) (lf 1130534358286712852) (lf 7449927751) (lf 7449927751)) (lf 140204310388959))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 925761) (lf 9297933724652820332584) (lf 925761) (lf 925761)) (node (lf 132505178579145) (lf 1080963973643878454) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127393965) (lf 16846225512) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 106505) (lf 131954482479139) (lf 106505) (lf 106505)) (node (lf 136351858475176) (lf 783720897457799212) (lf 136351858475176) (lf 136351858475176)) (node (lf 6510288983) (lf 9372062992111659581512) (lf 6510288983) (lf 6510288983)) (node (lf 8389566579) (lf 7674728318260832927758) (lf 8389566579) (lf 8389566579))) (node (node (lf 29140078338053) (lf 1135002774548742190) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840344261) (lf 9298276000423524368428) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401323098192) (lf 1130533257969762312) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 66528440393833) (lf 129755526299716) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1044936279962468516) (lf 1080973869248479267) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8560262138234951729288) (lf 819754092523339828) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 1130494776941264932) (lf 1908841) (lf 1908841)) (lf 3358987))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (node (lf 11363716799950764785684) (lf 9297969753449839362088) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 5570600981) (lf 109957605818432) (lf 5570600981) (lf 5570600981)) (node (lf 69826438094895) (lf 78074452492296) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3556941829) (lf 1080971124227833896) (lf 3556941829) (lf 3556941829)) (node (lf 1564851) (lf 9150395803058917769260) (lf 1564851) (lf 1564851)) (node (lf 136354006221000) (lf 9298239989218691383372) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104933028069) (lf 127553281785876) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 125906229436549) (lf 100059853537315) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035937878814244998) (lf 7896026214343152943150) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990851) (lf 1130517865075179532) (lf 1990851) (lf 1990851)) (node (lf 136904835801273) (lf 134154915053656) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7315234853) (lf 1144026463994478659) (lf 7315234853) (lf 7315234853)) (node (lf 59928820162573) (lf 1144013269854847028) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388457) (lf 138004280049768) (lf 132506789388457) (lf 132506789388457)) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 7449468943) (lf 131948912312387) (lf 7449468943) (lf 7449468943)) (node (lf 8707854109071898083468) (lf 1144013269855109172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930667) (lf 972886377069330459) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624254603) (lf 3457393) (lf 13624254603) (lf 13624254603)) (node (lf 9002857884217955877012) (lf 8855337967672552390696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 1135024762163740736) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584211049) (lf 130851011411976) (lf 7584211049) (lf 7584211049))) (node (node (lf 5972877333) (lf 1116987273641295907) (lf 5972877333) (lf 5972877333)) (node (lf 1564735) (lf 1135001672419377196) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 9298239994716249522262) (lf 2056403) (lf 2056403)) (node (lf 69826975260727) (lf 1044936279760633894) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 127005338427527) (lf 10939383872) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333810761) (lf 9371846805035894243374) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676933) (lf 1130538755930636302) (lf 15906676933) (lf 15906676933)) (lf 114852565098911132447113276))) (node (node (node (lf 4630683653) (lf 3293511) (lf 4630683653) (lf 4630683653)) (node (lf 4362461225) (lf 1144050657881211000) (lf 4362461225) (lf 4362461225)) (node (lf 5436465229) (lf 7896107283534492270646) (lf 5436465229) (lf 5436465229)) (node (lf 139104127639757) (lf 16846028880) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 9371909852132142661672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 1144024264971239496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132506990739664) (lf 9002983962463372509196) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1564823) (lf 900815593925050414) (lf 1564823) (lf 1564823)) (node (lf 581699) (lf 963864884700430380) (lf 581699) (lf 581699)) (node (lf 8523620447) (lf 1130480481410842632) (lf 8523620447) (lf 8523620447)) (node (lf 135805995245751) (lf 15839199340) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 57727112224777) (lf 136347495456832) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 9298122879135705120814) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 9933119508) (lf 6912794663) (lf 6912794663)) (lf 1148555359906676926))) (node (node (node (lf 2617368583) (lf 3490135) (lf 2617368583) (lf 2617368583)) (node (lf 7717969971) (lf 7379481348182792060968) (lf 7717969971) (lf 7717969971)) (node (lf 131955422757064) (lf 9150548930943806783542) (lf 131955422757064) (lf 131955422757064)) (node (lf 9298240007368015970476) (lf 1130537662861443182) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1543675923) (lf 878300894658461736) (lf 1543675923) (lf 1543675923)) (node (lf 499739) (lf 783720899605282860) (lf 499739) (lf 499739)) (node (lf 6510288969) (lf 1080976068271784012) (lf 6510288969) (lf 6510288969)) (node (lf 8389599349) (lf 114358739402766) (lf 8389599349) (lf 8389599349))) (node (node (lf 88255274378863047984037892) (lf 878301994975412276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 810743594733699118) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892581) (lf 16845438984) (lf 1892581) (lf 1892581)) (node (lf 1693419988264583256) (lf 8560262142076933308496) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1044936279962452104) (lf 1135017070347386952) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7181279307) (lf 819754094670823476) (lf 7181279307) (lf 7181279307)) (node (lf 108807456308923179341512744) (lf 138001058676774) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522827))) (node (node (node (lf 1122313) (lf 3260771) (lf 1122313) (lf 1122313)) (node (lf 134702591025331) (lf 7896026211044618059816) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973254165) (lf 112155421147200) (lf 5973254165) (lf 5973254165)) (node (lf 140203907735783) (lf 7969732104954111623176) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12147925125) (lf 783720896249823267) (lf 12147925125) (lf 12147925125)) (node (lf 2056371) (lf 7379517379178834346028) (lf 2056371) (lf 2056371)) (node (lf 761939) (lf 9372081008709192351820) (lf 761939) (lf 761939)) (node (lf 1135043461982863588) (lf 12349259798) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 8412526037914533249156) (lf 100066497658934) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453701) (lf 9297978763947629002798) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 1130533258238197772) (lf 1876069) (lf 1876069)) (lf 9187586568371679461560)) (node (node (lf 95119232770189) (lf 6443089987) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 918833286473154612) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803241) (lf 138005219573878) (lf 136905372803241) (lf 136905372803241)) (lf 3211559)))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 1335435) (lf 1335435)) (node (lf 131403384971407) (lf 138546787385411) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028331806735) (lf 9298276004821570879540) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930637) (lf 1130537660177088582) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 65424633159703) (lf 918826688195428392) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215052822) (lf 138546787385408) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7584194641) (lf 78074720927756) (lf 7584194641) (lf 7584194641))) (node (node (lf 153937533648916) (lf 1135001672419401772) (lf 153937533648916) (lf 153937533648916)) (node (lf 4228309039) (lf 918828887218683948) (lf 4228309039) (lf 4228309039)) (node (lf 794717) (lf 1135039055815114848) (lf 794717) (lf 794717)) (node (lf 113038991888536552793096246) (lf 8560262118987189125158) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8486285992611741450374) (lf 117653516083264) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99135164195684672269221896) (lf 8855355985369596788782) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 138001058529300) (lf 15369543845) (lf 15369543845)) (lf 9335178535360133824700))) (node (node (node (lf 11074084997) (lf 3391821) (lf 11074084997) (lf 11074084997)) (node (lf 925743) (lf 6641602578033813061672) (lf 925743) (lf 925743)) (node (lf 7583965263) (lf 9371846809433940754486) (lf 7583965263) (lf 7583965263)) (node (lf 132507057823949) (lf 1130537661385048152) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5301985295) (lf 3359103) (lf 5301985295) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 1144006672785342504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 9298122893429356281928) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443662515) (lf 7674512145478718750734) (lf 16443662515) (lf 16443662515))) (node (node (lf 122058542596238) (lf 963877534318641198) (lf 122058542596238) (lf 122058542596238)) (node (lf 1630403) (lf 9371909854331165917228) (lf 1630403) (lf 1630403)) (node (lf 17114587351) (lf 1130494775062216712) (lf 17114587351) (lf 17114587351)) (node (lf 135805189939383) (lf 108864805060676) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 101716168335497) (lf 138546787147840) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595131529) (lf 1135002771931267118) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 1130512368188047382) (lf 15638257831) (lf 15638257831)) (lf 3219847))) (node (node (node (lf 4765048839) (lf 3490139) (lf 4765048839) (lf 4765048839)) (node (lf 12282388627) (lf 9150368779262130241576) (lf 12282388627) (lf 12282388627)) (node (lf 679955) (lf 1144014369366736950) (lf 679955) (lf 679955)) (node (lf 69826572574799) (lf 16846323828) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161191059) (lf 900812295390167080) (lf 14161191059) (lf 14161191059)) (node (lf 516123) (lf 9371729710346070769708) (lf 516123) (lf 516123)) (node (lf 991321) (lf 8855401037858544992332) (lf 991321) (lf 991321)) (node (lf 8389566565) (lf 8560027921910960783380) (lf 8389566565) (lf 8389566565))) (node (node (lf 95119098552453) (lf 107214463828020) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821735768226848834) (lf 810743596881182766) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876131) (lf 1130485979237498892) (lf 1876131) (lf 1876131)) (node (lf 136905775554777) (lf 127557308317776) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11611234443) (lf 112163272900684) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 900818886352961588) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803303) (lf 1130533259983028262) (lf 136905372803303) (lf 136905372803303)) (lf 3391763))) (node (node (node (lf 598025) (lf 3211625) (lf 598025) (lf 598025)) (node (lf 103916265447589) (lf 9371765736944066543656) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262711205956) (lf 1117004865827602496) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 140203773452463) (lf 91268592222216) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3691175943) (lf 819749701120606252) (lf 3691175943) (lf 3691175943)) (node (lf 4362575917) (lf 819749696624312364) (lf 4362575917) (lf 4362575917)) (node (lf 778315) (lf 131948912312398) (lf 778315) (lf 778315)) (node (lf 1135041812513980596) (lf 127553416003606) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 88858040197222780681601030) (lf 1080971125167358006) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852103) (lf 95662746632238) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258149) (lf 16845471756) (lf 7047258149) (lf 7047258149)) (lf 1024123)) (node (node (lf 130303739076749) (lf 136352529055822) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 98962489589812) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855486620552901755048) (lf 1130517868833275972) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3326257))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763674252) (lf 117654187327555) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629957) (lf 963869282746941492) (lf 130306960629957) (lf 130306960629957)) (node (lf 109412288176133265261412394) (lf 1130534361507938372) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 109960357789828) (lf 3244397) (lf 109960357789828) (lf 109960357789828)) (node (lf 103915996881045) (lf 92365419708456) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 131948912164928) (lf 1761367) (lf 1761367)) (node (lf 1144046262788341934) (lf 7674728314962298044424) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 118209782145171) (lf 918841537910636588) (lf 118209782145171) (lf 118209782145171)) (node (lf 11658900736126696718380) (lf 900814488306450476) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1810643) (lf 1144050653250650190) (lf 1810643) (lf 1810643)) (node (lf 66528440377399) (lf 12349374500) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 96218610196615) (lf 109962102112320) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 1135002771931004974) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 1130512367651176462) (lf 7852564517) (lf 7852564517)) (lf 2056435))) (node (node (node (lf 872488965) (lf 3522881) (lf 872488965) (lf 872488965)) (node (lf 1071961176664260774) (lf 1117024657037197347) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364581849158054887438) (lf 100060793143350) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 59930162339885) (lf 1130531063778312272) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 11610988683) (lf 3506553) (lf 11610988683) (lf 11610988683)) (node (lf 11437512784544503480342) (lf 9371864816135868874792) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610110881943) (lf 1135043453861691456) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192074449) (lf 972878683977744396) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220749) (lf 1144021519279570988) (lf 1220749) (lf 1220749)) (node (lf 17114325175) (lf 9371864818334892130348) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 9298276037806919712880) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672215) (lf 972891881070067792) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 22542605918217) (lf 13087014976) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013063) (lf 95663954706478) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047274567) (lf 1130522263658627092) (lf 7047274567) (lf 7047274567)) (lf 14093884496544902398014))) (node (node (node (lf 11074183301) (lf 3457359) (lf 11074183301) (lf 11074183301)) (node (lf 532521) (lf 774711501327269928) (lf 532521) (lf 532521)) (node (lf 7583965261) (lf 9298077847537477845046) (lf 7583965261) (lf 7583965261)) (node (lf 139104127590605) (lf 1130534363923857512) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 122893) (lf 3506559) (lf 122893) (lf 122893)) (node (lf 101717040857256) (lf 9372080988917983051816) (lf 101717040857256) (lf 101717040857256)) (node (lf 8120901719) (lf 1144024264971386952) (lf 8120901719) (lf 8120901719)) (node (lf 68727597867123) (lf 936849887092932622) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1400995) (lf 1080971124630487086) (lf 1400995) (lf 1400995)) (node (lf 6778626117) (lf 9150666019036560490540) (lf 6778626117) (lf 6778626117)) (node (lf 1585320401457348696) (lf 972852292208517128) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9372063017957162926262) (lf 9002983993249698086980) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 128104447385737) (lf 139651063988288) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769540) (lf 9298276001523035996206) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 1130537656955863062) (lf 16577781927) (lf 16577781927)) (lf 3449251))) (node (node (node (lf 10134610055) (lf 3473761) (lf 10134610055) (lf 10134610055)) (node (lf 64324987297813) (lf 7896017203845363302440) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 918844280247222336) (lf 16309182611) (lf 16309182611)) (node (lf 61030076637231) (lf 76974940848136) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1220629) (lf 92369916264488) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 7896017206044386557996) (lf 1548467) (lf 1548467)) (node (lf 136903762043081) (lf 1117004865827766348) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104933028083) (lf 7969930269934786052116) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 99517413499013) (lf 1135014320561684532) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 819750793988456494) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990891) (lf 882782497342185484) (lf 1990891) (lf 1990891)) (node (lf 136905641238745) (lf 127557845188696) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1417261) (lf 1117004870861127756) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1080962874132135988) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608430249) (lf 138001864130628) (lf 128108608430249) (lf 128108608430249)) (lf 3522841)))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 1135024762163740739) (lf 3154468903) (lf 3154468903)) (node (lf 8707800064226900869260) (lf 1080962874132398132) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 13154345028) (lf 16040943819) (lf 16040943819))) (node (node (lf 109962438189188) (lf 3244399) (lf 109962438189188) (lf 109962438189188)) (node (lf 9002857885867424759972) (lf 1144006672785080360) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003847) (lf 117654187327552) (lf 65426781003847) (lf 65426781003847)) (node (lf 62129856946257) (lf 8560262102494514708488) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782145159) (lf 107213927219244) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548461) (lf 94564442964012) (lf 1548461) (lf 1548461)) (node (lf 1827019) (lf 1135024762163822678) (lf 1827019) (lf 1827019)) (node (lf 66528440279095) (lf 118758262374436) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 127004935774343) (lf 112161125400640) (lf 127004935774343) (lf 127004935774343)) (node (lf 57730333745221) (lf 900815589428756526) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 1130533258372415502) (lf 15638241477) (lf 15638241477)) (lf 14020088513050675347516))) (node (node (node (lf 2483134469) (lf 3293509) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 1144046259834699888) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 1116992771199598646) (lf 1712209) (lf 1712209)) (node (lf 139104396091627) (lf 1130538760359821392) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112711552835717) (lf 3375485) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968418967) (lf 963862685677174824) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 8855355999663247949896) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919587536) (lf 7969930265536739541004) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1810573) (lf 95661806960675) (lf 1810573) (lf 1810573)) (node (lf 175926223028284) (lf 1116987273641574444) (lf 175926223028284) (lf 175926223028284)) (node (lf 1826911) (lf 137999849668635) (lf 1826911) (lf 1826911)) (node (lf 136905775308983) (lf 1098997068683182168) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 57727112241161) (lf 131954482479168) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125705) (lf 1144009971320078382) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927719) (lf 1130537656821645332) (lf 7449927719) (lf 7449927719)) (lf 1148555360443678942))) (node (node (node (lf 1105927) (lf 3473749) (lf 1105927) (lf 1105927)) (node (lf 11216124835161132335144) (lf 9371720700947792756776) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 14027423944) (lf 1135007169977630774) (lf 14027423944) (lf 14027423944)) (node (lf 9298240007368016167116) (lf 1130534364192292972) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 663565) (lf 774711505823563816) (lf 663565) (lf 663565)) (node (lf 136351858458792) (lf 7527055302971760164908) (lf 136351858458792) (lf 136351858458792)) (node (lf 66526426882121) (lf 9372081006510169096264) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727329415221) (lf 7969930266636251168782) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 55528894341157) (lf 1135014320159031342) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878649893058) (lf 9372062976718496792620) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 843877) (lf 1130534357481406472) (lf 843877) (lf 843877)) (node (lf 66528440393817) (lf 114362497499206) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1044928033423917192) (lf 1080973874818842696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443753096) (lf 7527091336166825705524) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500509225) (lf 1130531060825522212) (lf 66527500509225) (lf 66527500509225)) (lf 3391755))) (node (node (node (lf 13355901063) (lf 3162467) (lf 13355901063) (lf 13355901063)) (node (lf 11363716799950764670996) (lf 9371756729744811786280) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 6241853509) (lf 1117002666804314176) (lf 6241853509) (lf 6241853509)) (node (lf 110621361578709332567834670) (lf 9076473698983914684424) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 172037) (lf 1116999921246863400) (lf 172037) (lf 172037)) (node (lf 1564843) (lf 9297969755648862617644) (lf 1564843) (lf 1564843)) (node (lf 136354006221000) (lf 9372026965513663807564) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104933028021) (lf 129752305074196) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6641602578041397330052) (lf 100066497396790) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 819750796135940142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 972854491231772684) (lf 1990819) (lf 1990819)) (node (lf 1121531563521933528) (lf 135254426697816) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7315234829) (lf 1144026468625399884) (lf 7315234829) (lf 7315234829)) (node (lf 59928551661581) (lf 7896107282434980642868) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899593) (lf 138004548485228) (lf 136904835899593) (lf 136904835899593)) (lf 3309861)))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 1335431) (lf 1335431)) (node (lf 61026049777679) (lf 131954482479200) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523139655) (lf 9150666023434607001652) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792478797) (lf 1130522267014070342) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424645268) (lf 9150485872852442087464) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 1144031961552699456) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7584211025) (lf 134149546344456) (lf 7584211025) (lf 7584211025))) (node (node (lf 5972877321) (lf 1116987276527599660) (lf 5972877321) (lf 5972877321)) (node (lf 4362592311) (lf 1144008871808335916) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 9372026971011221946454) (lf 2056395) (lf 2056395)) (node (lf 69826975162455) (lf 12349390886) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 127005875298439) (lf 5235040320) (lf 127005875298439) (lf 127005875298439)) (node (lf 48933703852041) (lf 918829986730311726) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676901) (lf 16845488142) (lf 15906676901) (lf 15906676901)) (lf 1139548161054703804))) (node (node (node (lf 4630814725) (lf 3342663) (lf 4630814725) (lf 4630814725)) (node (lf 385065) (lf 1144052852273938499) (lf 385065) (lf 385065)) (node (lf 5436465225) (lf 900819987475267638) (lf 5436465225) (lf 5436465225)) (node (lf 139104127639725) (lf 1130531064315183192) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3154239499) (lf 3473789) (lf 3154239499) (lf 3154239499)) (node (lf 9076653869361651925142) (lf 1080956277062631464) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 963880277863219272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913395) (lf 118756651761676) (lf 7986913395) (lf 7986913395))) (node (node (lf 1826967) (lf 918829992434565166) (lf 1826967) (lf 1826967)) (node (lf 614467) (lf 8855401020266358947884) (lf 614467) (lf 614467)) (node (lf 6376054863) (lf 1130481580922486792) (lf 6376054863) (lf 6376054863)) (node (lf 140204310323415) (lf 16376070260) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7046766601) (lf 136352529055808) (lf 7046766601) (lf 7046766601)) (node (lf 114912455598217) (lf 9371909855430677545006) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 16845537300) (lf 16040927463) (lf 16040927463)) (lf 9408965512754617893054))) (node (node (node (lf 4764852231) (lf 3359067) (lf 4764852231) (lf 4764852231)) (node (lf 12282405043) (lf 7895990182247599030312) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 9371909859828724056118) (lf 1728595) (lf 1728595)) (node (lf 9298226494919463764140) (lf 1130538762373087342) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 82814444134824463330082835) (lf 878301994170105896) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1007677) (lf 8855220876281263800364) (lf 1007677) (lf 1007677)) (node (lf 8120967257) (lf 1117004865827618892) (lf 8120967257) (lf 8120967257)) (node (lf 68727597867061) (lf 118756785979406) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 88255274414891845003001860) (lf 98960341893155) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026932878448541828) (lf 7527082325669036064814) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925349) (lf 1130481581190922252) (lf 1925349) (lf 1925349)) (node (lf 1693419988264484952) (lf 8707836094666878156880) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1400875) (lf 1144024267454660680) (lf 1400875) (lf 1400875)) (node (lf 5167996939) (lf 8855256909476329340980) (lf 5167996939) (lf 5167996939)) (node (lf 108807751456828358694338600) (lf 1130511269750145062) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457297))) (node (node (node (lf 73735) (lf 3309923) (lf 73735) (lf 73735)) (node (lf 99517816152213) (lf 819747497601056808) (lf 99517816152213) (lf 99517816152213)) (node (lf 7852466197) (lf 963882476215304256) (lf 7852466197) (lf 7852466197)) (node (lf 132507192058031) (lf 90169080578056) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 98966046916740) (lf 783720904101576748) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056363) (lf 7527091331768779194412) (lf 2056363) (lf 2056363)) (node (lf 761931) (lf 1080981565829988430) (lf 761931) (lf 761931)) (node (lf 9298276040563618513076) (lf 7969930271034297679894) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8412526040113556504708) (lf 100062001127478) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 9371765740242601426990) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315726437) (lf 1130534357749841932) (lf 7315726437) (lf 7315726437)) (lf 1121531562716496056)) (node (node (lf 130303739125925) (lf 13087014990) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939107644646129676) (lf 8855355988668131672116) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789159081) (lf 2056376) (lf 132506789159081) (lf 132506789159081)) (lf 3309863)))) (node (node (node (node (lf 1597579) (lf 3408193) (lf 1597579) (lf 1597579)) (node (lf 105015105872015) (lf 138551552344160) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556295) (lf 9372062981116543303732) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930605) (lf 1130538759688732742) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3020005387) (lf 3277175) (lf 3020005387) (lf 3020005387)) (node (lf 11437260579116744491030) (lf 918826689403387944) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441748167) (lf 139646433230912) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584161873) (lf 7969660049559096819724) (lf 7584161873) (lf 7584161873))) (node (node (lf 153937533648904) (lf 1135014320024813612) (lf 153937533648904) (lf 153937533648904)) (node (lf 8523341879) (lf 918828888426643500) (lf 8523341879) (lf 8523341879)) (node (lf 6510321741) (lf 1144046255204073568) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672243) (lf 118758396592166) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8486322021408760414342) (lf 117660831105088) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485861384) (lf 9150503890549486485550) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9003074085041038983332) (lf 1130511268542185492) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 2089087))) (node (node (node (lf 13221568645) (lf 3457357) (lf 13221568645) (lf 13221568645)) (node (lf 368681) (lf 6715389554328785485864) (lf 368681) (lf 368681)) (node (lf 53331750395977) (lf 918834384776822838) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823917) (lf 1130538760896692312) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745222795) (lf 3383707) (lf 11745222795) (lf 11745222795)) (node (lf 101717107974313) (lf 9150666016837537234984) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798001593970114710) (lf 9371909869724328706120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880275) (lf 7305586271203111387150) (lf 16577880275) (lf 16577880275))) (node (node (lf 303139) (lf 95663954616366) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 1080958476085887020) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 138001058430984) (lf 1827031) (lf 1827031)) (node (lf 9372063017957968363734) (lf 7969930296323065118788) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 128105521160359) (lf 138551552344128) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668971721) (lf 1144009971320225838) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 1130522263792844822) (lf 16577847527) (lf 16577847527)) (lf 3293443))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 16308953267) (lf 9297942731852075089960) (lf 16308953267) (lf 16308953267)) (node (lf 7718232147) (lf 9298239977124063477814) (lf 7718232147) (lf 7718232147)) (node (lf 69826572574767) (lf 16846340214) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013723795) (lf 900827139132686376) (lf 12013723795) (lf 12013723795)) (node (lf 1007679) (lf 810742495222071340) (lf 1007679) (lf 1007679)) (node (lf 66526963769417) (lf 9150548943038434689100) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329300533) (lf 936849887495585812) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 125905692598437) (lf 98962489376803) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 8855247898978539700270) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 1130493675819008012) (lf 1925351) (lf 1925351)) (node (lf 136905775554745) (lf 129756331606096) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15772000427) (lf 963882476215304259) (lf 15772000427) (lf 15772000427)) (node (lf 15772246155) (lf 918833285130879028) (lf 15772246155) (lf 15772246155)) (node (lf 132506789404873) (lf 1130534359494672422) (lf 132506789404873) (lf 132506789404873)) (lf 3375385))) (node (node (node (lf 4899282953) (lf 3260777) (lf 4899282953) (lf 4899282953)) (node (lf 103916265447573) (lf 900812289283194920) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544200349672228290580) (lf 1135019264605519936) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 1144046262788374758) (lf 936849886690279432) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5838659591) (lf 878301994438541356) (lf 5838659591) (lf 5838659591)) (node (lf 8389140541) (lf 8855256905078282829868) (lf 8389140541) (lf 8389140541)) (node (lf 778267) (lf 138546787385422) (lf 778267) (lf 778267)) (node (lf 1135043461982748852) (lf 828753601907441700) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 88859811084653856798556166) (lf 1116999922186387510) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874311) (lf 963865983540789294) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852630117) (lf 1130485979371716622) (lf 7852630117) (lf 7852630117)) (lf 1040507)) (node (node (lf 130304812884109) (lf 138546787237955) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323589) (lf 1080962874132250676) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150634525732254580904) (lf 972885277557686299) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375413))))) (node (node (node (node (node (lf 1106053) (lf 3522869) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 1080981565829988419) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 8855401024664405458996) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 1130537660042870852) (lf 16040960235) (lf 16040960235))) (node (node (lf 900812293645844612) (lf 3309933) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702859460773) (lf 1080956277062369320) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426915254343) (lf 136347495546944) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144045712696983726) (lf 107761266884616) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12282159239) (lf 94568939372588) (lf 12282159239) (lf 12282159239)) (node (lf 12685058221) (lf 918828887084367916) (lf 12685058221) (lf 12685058221)) (node (lf 1810635) (lf 1144052852273938510) (lf 1810635) (lf 1810635)) (node (lf 69827109511271) (lf 114360215797796) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 127005338443943) (lf 109955995164736) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933703852101) (lf 1144009971319963694) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778560549) (lf 1130517865209397262) (lf 6778560549) (lf 6778560549)) (lf 2056427))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 1071952929991475342) (lf 1117024662070427760) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364644900102929465358) (lf 963870381587300406) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792233005) (lf 1130533262801600592) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13758472331) (lf 3539321) (lf 13758472331) (lf 13758472331)) (node (lf 101717107859607) (lf 92365419823144) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 1144050653250650176) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507057856721) (lf 1062950676525318156) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1548437) (lf 810743593928343587) (lf 1548437) (lf 1548437)) (node (lf 1564847) (lf 963864884029276204) (lf 1564847) (lf 1564847)) (node (lf 16980353229) (lf 9372063014101892137072) (lf 16980353229) (lf 16980353229)) (node (lf 140204444672183) (lf 1107999869891428432) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 57727112241189) (lf 131948912050211) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 1080959575597367342) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 1130531059751780372) (lf 7047274535) (lf 7047274535)) (lf 14093884496544365527102))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (node (lf 7583834153) (lf 8855211866882985787432) (lf 7583834153) (lf 7583834153)) (node (lf 6510223433) (lf 9371864823832450269238) (lf 6510223433) (lf 6510223433)) (node (lf 139104127590573) (lf 1130537662458789992) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 122889) (lf 3539327) (lf 122889) (lf 122889)) (node (lf 136351858475188) (lf 6641611587432091074604) (lf 136351858475188) (lf 136351858475188)) (node (lf 729175) (lf 9298239987019668127816) (lf 729175) (lf 729175)) (node (lf 8121131123) (lf 972878684111962126) (lf 8121131123) (lf 8121131123))) (node (node (lf 1466531) (lf 1116999921649516590) (lf 1466531) (lf 1466531)) (node (lf 5167947781) (lf 9298239971626505338924) (lf 5167947781) (lf 5167947781)) (node (lf 1585320401457348688) (lf 1130522262853320712) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372058511608756486326) (lf 118760409858116) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 128105521160329) (lf 963880282359513160) (lf 128105521160329) (lf 128105521160329)) (node (lf 7969930299079227113608) (lf 9372062977818008420398) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 1130538756467507222) (lf 15503777959) (lf 15503777959)) (lf 3482023))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (node (lf 11363464594523139899412) (lf 810740298346299432) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1089988771729391762) (lf 109956397858880) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 69826438291535) (lf 828740405888663560) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3556941843) (lf 107213658783784) (lf 3556941843) (lf 3556941843)) (node (lf 1548459) (lf 810742497369554988) (lf 1548459) (lf 1548459)) (node (lf 14564376776) (lf 1144026463994642508) (lf 14564376776) (lf 14564376776)) (node (lf 136905641320629) (lf 114359142055956) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 125906229502117) (lf 1144013269854871604) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789314) (lf 7527091332868290822190) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925315) (lf 1130511268005314572) (lf 1925315) (lf 1925315)) (node (lf 136905641238713) (lf 129756868477016) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7315234859) (lf 1135019264605519939) (lf 7315234859) (lf 7315234859)) (node (lf 59928820162629) (lf 1116991671687970868) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803301) (lf 138002669437008) (lf 136905372803301) (lf 136905372803301)) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3473719) (lf 1597573) (lf 1597573)) (node (lf 3154436111) (lf 1135024766928781398) (lf 3154436111) (lf 3154436111)) (node (lf 8707854109071898132620) (lf 1116991671688233012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023324234301610) (lf 16845930564) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 80396297311661228071944203) (lf 3285391) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 9002857885867424759956) (lf 7527172394363048755240) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 47834326425623) (lf 1080981565829988416) (lf 47834326425623) (lf 47834326425623)) (node (lf 7584211053) (lf 118756383326216) (lf 7584211053) (lf 7584211053))) (node (node (lf 963870385950048390) (lf 1080958479508570156) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091053) (lf 1080958476085624876) (lf 16980091053) (lf 16980091053)) (node (lf 2056415) (lf 1144031961552781398) (lf 2056415) (lf 2056415)) (node (lf 66528440148023) (lf 127554355527716) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 100617059360903) (lf 112163272884288) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166948361) (lf 8855337970971087274030) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 1130534357884059662) (lf 15638241445) (lf 15638241445)) (lf 14020088513050675216444))) (node (node (node (lf 4630618117) (lf 3162439) (lf 4630618117) (lf 4630618117)) (node (lf 4362461229) (lf 1135043458626453624) (lf 4362461229) (lf 4362461229)) (node (lf 53331750412365) (lf 1135007169977516086) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057873101) (lf 13959299099) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13758734477) (lf 3391869) (lf 13758734477) (lf 13758734477)) (node (lf 135801968320663) (lf 8855401018067335692328) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 109957605867592) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507124990160) (lf 114358605185036) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 120958896734348) (lf 95668450885678) (lf 120958896734348) (lf 120958896734348)) (node (lf 1597507) (lf 1135001672419491884) (lf 1597507) (lf 1597507)) (node (lf 6510338135) (lf 138004682096667) (lf 6510338135) (lf 6510338135)) (node (lf 140204310421719) (lf 14497022040) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 2751766537) (lf 136347495432227) (lf 2751766537) (lf 2751766537)) (node (lf 128106595147913) (lf 8855401021365870575662) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798663) (lf 1130538756333289492) (lf 7986798663) (lf 7986798663)) (lf 1148555360443678910))) (node (node (node (lf 2617319431) (lf 3539285) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 6715398561528040243240) (lf 1466419) (lf 1466419)) (node (lf 16107839692) (lf 1144014369366589494) (lf 16107839692) (lf 16107839692)) (node (lf 9298240007368016167084) (lf 1130537662727225452) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 663561) (lf 878296496611885096) (lf 663561) (lf 663561)) (node (lf 516157) (lf 783720898397323308) (lf 516157) (lf 516157)) (node (lf 5973401673) (lf 963882476215320652) (lf 5973401673) (lf 5973401673)) (node (lf 7852679221) (lf 8560226076996030562318) (lf 7852679221) (lf 7852679221))) (node (node (lf 88253503491431971867082756) (lf 1144009973803499566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 918844288368394372) (lf 9372080991117006307372) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 942187) (lf 1130537656016338952) (lf 942187) (lf 942187)) (node (lf 66528440295513) (lf 118760544075846) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8560118005452542083208) (lf 1117002669690388552) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1663051) (lf 819754093462863924) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820872) (lf 1130533259848810532) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3457291))) (node (node (node (lf 13356032135) (lf 3195235) (lf 13356032135) (lf 13356032135)) (node (lf 101716973740197) (lf 819747495453573160) (lf 101716973740197) (lf 101716973740197)) (node (lf 6241853461) (lf 1135017065582231616) (lf 6241853461) (lf 6241853461)) (node (lf 140203907735787) (lf 82472499068936) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 434197) (lf 1135014319756378152) (lf 434197) (lf 434197)) (node (lf 2056383) (lf 9371756731943835041836) (lf 2056383) (lf 2056383)) (node (lf 16644776136) (lf 9298276018015710412876) (lf 16644776136) (lf 16644776136)) (node (lf 136905641205941) (lf 134150351650836) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8412526040113757855906) (lf 100060054945846) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575395639430) (lf 8855256906177794457646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1597603) (lf 1130522263121756172) (lf 1597603) (lf 1597603)) (node (lf 1121531563521933496) (lf 135255500439656) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 59926403915789) (lf 117653516173379) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 900818887963639860) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899561) (lf 138004682702958) (lf 136904835899561) (lf 136904835899561)) (lf 3326245)))) (node (node (node (node (lf 1597575) (lf 3277117) (lf 1597575) (lf 1597575)) (node (lf 96218744414351) (lf 136347495694403) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806791) (lf 9298239976024551850036) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792478765) (lf 1130533262130511942) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624270987) (lf 3195253) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 9298059825442386935848) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 131948912312384) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129722695761) (lf 135249057988616) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5972860937) (lf 1116999921515298860) (lf 5972860937) (lf 5972860937)) (node (lf 4362592303) (lf 7527172396562072010796) (lf 4362592303) (lf 4362592303)) (node (lf 1126021967398977738) (lf 9372081014206750490710) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 69826975162423) (lf 7969930279830390702118) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 6715398561535624495238) (lf 13086867520) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874249) (lf 7896125293534955274286) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 1130485979774369812) (lf 16443547845) (lf 16443547845)) (lf 1139548161054572732))) (node (node (node (lf 9463472261) (lf 3457353) (lf 9463472261) (lf 9463472261)) (node (lf 7583686697) (lf 1144052856904466556) (lf 7583686697) (lf 7583686697)) (node (lf 62128917192783) (lf 8855337975369133785142) (lf 62128917192783) (lf 62128917192783)) (node (lf 130307900154029) (lf 1130533263338471512) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5301723147) (lf 3506557) (lf 5301723147) (lf 5301723147)) (node (lf 9076626847213796245654) (lf 1116985074618466344) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 8855401035659521736776) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896691) (lf 134149814779916) (lf 16577896691) (lf 16577896691))) (node (node (lf 1564815) (lf 107214061289518) (lf 1564815) (lf 1564815)) (node (lf 680003) (lf 9150548925446248644652) (lf 680003) (lf 680003)) (node (lf 8523604055) (lf 1130484879457419272) (lf 8523604055) (lf 8523604055)) (node (lf 140204310323383) (lf 16510287990) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 101716168335525) (lf 138546787123235) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906181) (lf 1080959575597514798) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 138001058545686) (lf 16577798375) (lf 16577798375)) (lf 3187075))) (node (node (node (lf 2617434119) (lf 3391835) (lf 2617434119) (lf 2617434119)) (node (lf 12148170899) (lf 783718700582027304) (lf 12148170899) (lf 12148170899)) (node (lf 712787) (lf 1080963973644025910) (lf 712787) (lf 712787)) (node (lf 9298240007367613317292) (lf 16846274670) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10134659219) (lf 92369916002344) (lf 10134659219) (lf 10134659219)) (node (lf 516147) (lf 9150368781461153497132) (lf 516147) (lf 516147)) (node (lf 794713) (lf 1135019264605536332) (lf 794713) (lf 794713)) (node (lf 66528306044981) (lf 134149948997646) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 88255274414894044026257412) (lf 98966985769012) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 810743595673223214) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 666609712476880908) (lf 1990885) (lf 1990885)) (node (lf 1693419988130267224) (lf 9076770976141740277840) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3020251147) (lf 1144024264971190339) (lf 3020251147) (lf 3020251147)) (node (lf 5302214667) (lf 9297978767246163886132) (lf 5302214667) (lf 5302214667)) (node (lf 108807751488355205487591464) (lf 1130522264866586662) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3522833))) (node (node (node (lf 73733) (lf 3342691) (lf 73733) (lf 73733)) (node (lf 134702322573477) (lf 8855256902879259574312) (lf 134702322573477) (lf 134702322573477)) (node (lf 7852499013) (lf 112156629106752) (lf 7852499013) (lf 7852499013)) (node (lf 140203907735727) (lf 828753600028393480) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1237015) (lf 810742501865848876) (lf 1237015) (lf 1237015)) (node (lf 1126004373065187498) (lf 819749695416352812) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 761883) (lf 1135024762163740750) (lf 761883) (lf 761883)) (node (lf 1135043461982863540) (lf 114359276273686) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1368103) (lf 107214598307894) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 900815587818078254) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 1130537656284774412) (lf 7852597349) (lf 7852597349)) (lf 1121530463204868280)) (node (node (lf 130303739125901) (lf 131954482479182) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323595) (lf 9298077846437966217268) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835670185) (lf 891820483057057819) (lf 136904835670185) (lf 136904835670185)) (lf 3326247)))) (node (node (node (node (lf 1597587) (lf 3440961) (lf 1597587) (lf 1597587)) (node (lf 131404458746023) (lf 139648916504672) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197523471) (lf 9372080995515052818484) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722466349) (lf 16845946950) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5167489035) (lf 3309943) (lf 5167489035) (lf 5167489035)) (node (lf 11437512784544503578662) (lf 8855355982071061905448) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804250415315) (lf 1117024657037197376) (lf 135804250415315) (lf 135804250415315)) (node (lf 13577312605488510992464) (lf 828752500785184780) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 153937533632520) (lf 1144008871808172067) (lf 153937533632520) (lf 153937533632520)) (node (lf 8523341871) (lf 8855355984270085161004) (lf 8523341871) (lf 8523341871)) (node (lf 8389402717) (lf 1135043453861691488) (lf 8389402717) (lf 8389402717)) (node (lf 136905775538391) (lf 134151559610406) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8486322024707295297670) (lf 6442975267) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 9298077843139431333934) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 1130512368053829652) (lf 1892455) (lf 1892455)) (lf 69826975227999))) (node (node (node (lf 10000375941) (lf 3490125) (lf 10000375941) (lf 10000375941)) (node (lf 532525) (lf 774711499179786280) (lf 532525) (lf 532525)) (node (lf 5436448841) (lf 918834385984782390) (lf 5436448841) (lf 5436448841)) (node (lf 139104396091597) (lf 14496235547) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11745222791) (lf 3408255) (lf 11745222791) (lf 11745222791)) (node (lf 136901614297269) (lf 9298239969427482083368) (lf 136901614297269) (lf 136901614297269)) (node (lf 1777753) (lf 1080973869248675912) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 90169483231246) (lf 16577880243) (lf 16577880243))) (node (node (lf 319523) (lf 107214061436974) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 1116987273641721900) (lf 1728707) (lf 1728707)) (node (lf 2089183) (lf 882780298318929928) (lf 2089183) (lf 2089183)) (node (lf 9372063017957968363702) (lf 114362363281476) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 128104447402121) (lf 139646432968739) (lf 128104447402121) (lf 128104447402121)) (node (lf 119311039013001) (lf 9150666020136072118318) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911047) (lf 1130531059885998102) (lf 16040911047) (lf 16040911047)) (lf 3326211))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 16308920467) (lf 9371729708147047514152) (lf 16308920467) (lf 16308920467)) (node (lf 5839151123) (lf 9372026953419035902006) (lf 5839151123) (lf 5839151123)) (node (lf 62129856700463) (lf 5239505895649074839560) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14161207443) (lf 918826688060915747) (lf 14161207443) (lf 14161207443)) (node (lf 417819) (lf 7379508371979579588652) (lf 417819) (lf 417819)) (node (lf 6510288969) (lf 9298122895628379537484) (lf 6510288969) (lf 6510288969)) (node (lf 8389566517) (lf 12349243412) (lf 8389566517) (lf 8389566517))) (node (node (lf 99517145063557) (lf 98962489499700) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821732469624815622) (lf 9150395804158429397038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 747674506507804684) (lf 1990887) (lf 1990887)) (node (lf 136905775456473) (lf 130855843250256) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11745452171) (lf 112156629106755) (lf 11745452171) (lf 11745452171)) (node (lf 1053954476615417994) (lf 98961281515572) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789404841) (lf 1130537658029604902) (lf 132506789404841) (lf 132506789404841)) (lf 3408153))) (node (node (node (lf 110512261111943) (lf 3309929) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716973625493) (lf 918826688061112360) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262711205908) (lf 1144026463994478656) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 9372026984762366017710) (lf 972878683709308936) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5838921751) (lf 94562295316515) (lf 5838921751) (lf 5838921751)) (node (lf 4094074925) (lf 9150404810258172526636) (lf 4094074925) (lf 4094074925)) (node (lf 680011) (lf 1135039055815114830) (lf 680011) (lf 680011)) (node (lf 2023543) (lf 7969741127546529169444) (lf 2023543) (lf 2023543))) (node (node (lf 88859811120682653817520134) (lf 1135014320695902262) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 95663954591790) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693637) (lf 1130494775464869902) (lf 7315693637) (lf 7315693637)) (lf 1007723)) (node (node (lf 846771849111306380) (lf 138551552344142) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724033677) (lf 1116991671688085556) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579047833768) (lf 1130522266879852612) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p34441 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2126458884889130ccc24450d78d72145c06f8466a1ab1da427550d3827e05fa0cfc06b02860abc0cf50d18aee1d448344fc982863f22244c48906bd420609f90809f930a9c7e450cf80d23f5a866c5790b421a4c2e9508fa11e212284ec5c52139432e0fb82f69fa701bc7e950c99f7a41a2806c7f70aa2206443b43ab80da0eaa455c33b00da12c41b6489b8a664032441c8ab1105223644d888ca18f07b42bf83ed20dd431601c8088a11b163484650c3807a0212409c8bd10260b82860c6b70e7942fe2c486070d42194285ec5ab083e0d7285dc039010942e60a18fc8a16f1cb415b50b58e5a12e21a9c33906a542ce01c8082a163144428684b2a15f0bc411150ad806e020a855c037010942861dd90a0a14f0ce402190a684fb0aac165427184fa09c417b506f8c0618aa1d5c5b906760eac83750a986660a6c83c90912113422441950a7880e0d42852c20b0181428e38e857091530144845486f915621bc2a8419d8286067244cc8a9113142862c685fca13f181c328509d8552067284dc6070d01426635085b50d01425e2429095852e043a846c339211941fe83f864ca127078417b45b1827e16c414d817ea11b011c8465091827e16cc0bf50058b7640123e6c7cd011d423e45888610a8542361db8352a1170ccc2d7848706bd422642e87f4a10b20cc84285ce894b143420444a1894a128428b5087a1061752842c85d10fd420e8178878a10308440be507f8aca1bca81bc73f0cf215c225dc33b074640da25cc4b90a1612ea7f0c06f1fc141f635b85970ae141ee2cb90389f070ce47c1506d853641b283cc5af09260d7a15cc05f01110ade15b82eb057141de2c587650bf941d601b8744a0e7162c3b385fca0db04fc83650718f621a1a837c4a906d941b62d3805702fd41ae35b875d0e850d9e19d836686d7071c1e1808a852b01a41b54291852a0b941484fc980de3f227ffc6fd17d20c0c56e46fd85fa0be417d8aec8def1c9c7ff46578dfa155c37b46538cae155432950698b4a1752833c59b02e941962cb86f4a0c7040406e8293058d418619082b099a310ec224844519a1054e09e802d03de054a3a2c09101611d063a0855f0e89417e0a1819f8b8a067a82ec0c103b60244103505b8c363d7282cc4630a7a12ca82bc2a111822036451880ca0ab1cfc39e82af0969225e4558896a0a705140ed8020a0a3082c340504f802a15c2826c5b306bb0ccc1ae504b8666016c1af504984aa0bda823c1430b8215c2822c5d3208705f4820c68510f140fe21c8cb0a07b11ec81dc8b31097228c425503986720ee481bc03d06a522be2b887850d7a145a3e1c8af0f8640d64308544914322cc3a987c58f8a2282819c51f0f150d261988348a0631f9c817c8a9105d40b609e81528f1b1dec3c6502b80be0212814c1cb03a6061404250278ef60c043c646b98f0a1ae2812c3310af20e241a446b98d72145a811c579071a1752810c3d10a3a0fc280fc53f06561eca80ec7830a761ce43d8501b8be2112c35950198efa1c243d050178606189c3c8501590ce21a441147998a4e1e62809c7810f2e1e6435b85910ae102360a0803b0b320a040e0817281170234003808a8f77011c1a747b9800a1eec3dc50118c1a0f7a1b7c06d06dd403e3c1871d0f62142c360500d8a8e1e9c805cf7d10bd402643187e191461f821b7c33b0962170c1b7500786521ed2802c143054e06f40ce50038d2616842eb50018af6054a7ffc3250f5d3ff612e82f69ff709541594ff9808e03d27fbc8a910f13fd606b810e8f6b1e0c3da436986760da2202c593080a0d52444c8a911113fce3f4887a9fe3166c0248350905b217441647e991561fa21b4c4a9074a0da27f7c3a71fdb16e47f34feb81b20bda3f7c045051203d23e0c7c10fdd3fa619d83689fcf0cec1b54fe186763f827f2c2770b321aec37d4f818b2a19423c5c77b0f1521167c088449fc71e0c0cf85c10b8a1ed27f0c5c706d53f7e2e2819c9fbb050c0cf4841908222f442f4fdb8aca1bd27ecc1d904513f5e19d836e9fab3f142a34fd38676171c1b74fd18286171c0cf4fcf917a2102442c89b1109201e35b86f28f931f244034fcd86163f2e3c08798905722ac4154fc98b8e06727e3c85f10a322f442847c78f8e21123fcc8b10ff13f167bf88609f8717d41e6485390d2214a7e0c85310d220427dfc82d10ba1fb23d7c7830f5d3ef641588ab10f53eee18c831f16ed3ee636a83010f1d3ede303864e9f6b200445188b2917722ec45e87fc9f6707641124fb183b219240ae82008c03154c39f45ff8bfe154c3004faf8abe159433e4fad8aa6155433e4fab8b7a1cfa449c7c711253ea67be88ac9f4f1df429c865b0f413e9616882a09f4705140a382f69f4307641024b19849608fc58c4f9f8f020c3c325879a9f3b3e241964f9b82b20c1c0ff4f99903a1ffe45887fe9f2f0cf419f851687f30fe428b4f9588ae12627c9c26f1f193e4612a8f8c9f1f22bc45887de9f1b076418382f69f17039408d4f899efe20727c3c4550a2d3e1612882a09f07165c1a9486d8fce1a1645487f08d071a0c2ae8684904b1f2441247b78f6e21b42a84f81912a230a7bfc8b1115d3df645e88ba9ef707647bcc30704013dde2a88879115221b27bac8bb117a206a7b9c4370a62151a2a5c3d9081115262a584f10a91) (ReplayFast.packedGroup 6 0x14e41e8919ea34b184410251a38cd61e9a688c70b0e3234428d0cfb504d5467e3d38845084d4676149919b85e208028ccc5230da61e3a8cbc7c511811f663ec88c4a32b212c23d51938e321e928c8c0ff0541463e18e918d8e161e928c5c80104d517ee7d685b50bf546263e288b2a30f214c4625185903222da8c1c8b30f8a1d5a8c0c3df0a2d45fe45a883d07e545f62c886f50aca19328bdc04502d945e60c18222a273161c89c4fe3807605c21d7c3af1fc545de2d9817ca2eb036413051738e921532886c067221945c611080c0a2df0cac3d8516d80d2439a8b5c6a50bf545a62cd83b11101400e0339002a2cf01040b844a38b36128a8a8c04522a1410e2c39042a2cb1aec130516383363e440ce516180d60a9c0ce515f808a16641448172a2bb010c1a7515b87420d4a8acc59b00920d52808c0932021455e2b285550df1449e2bd85a10d26449c89c515581ae09fc07a4fc9836e3f22251c04906a51276251849d0a2d454e1cf8880a10316341d988809f07011c7c14881808622022d6c5ad210145460e1858f229f09fc0b9514d80da3fb28a5c58706910e9e2dc83a6a2930f64307514784aa0ad28a2c065214917fe3b583bd0bfd0e9e1d38294a287171c0cd5141a1c6021289fc69d06fa174a89ec48509d944ee1a48fbd0ba544e601681e9205944de2cc8172a26b00d41bb81551fe641a2899c25506420ad2898c5531fcd44be01d8088a25b154c0b8512b860e3e82894c58f02e1449e3f4887b0ba5449602d85b32101448e02f83bb0109448601d9096a23f166c0b9511d877e022a88dc59b02e144660318feca22f00ec0415115803203d2821c03520860552889c5a7035a05f2209c80b0541103620685070825425634290a520ce006484a51118b66016c1088417202d42962d9805b0d0a42940be510f8c861ab2864c579219240da886c2210b823f72801c221200541e683c9036a2130c8c15a446588ca1afc071448980b2122275fd1091d7d442e22b9106a213032478351078a8a1f4c4305105824a0a42881c1e10ae144060718020a1ff21ec2e75085a10a0d7280cc5bd203143f60318082a04b0f9c81250fb864a0bda87ccfaf0e8d43de2ba8697210943d62c9864ca1e715d434b85cea1e316fc7eb5037805e40da877c0ff06bd435e107817ca1a316dc3b085fc9e03095c07145d9837e018404345d79e0206ac77e454d8bb215342eb50c790f2173a7f1c0631fc542a629f813aa1130f6c04c508785e20aea83ec0050fe941e67de904ca0c716941ae505580a6083c2d3817ca09b15e42e95045a112419a81bc3e9204940863bb86b70ee9405e80b904ca0333ebc39e5017906a1fdc0be50038b82066a800c5c706d93f8e2dc836c9f73035c83148bd9f2e435a458c5bd206d228e2e29054913b169c82248958b4e400a447c1431fc5220619c908690ef0e0486848758d1e431a439c33920f921c602d90a890d30ccc83c4867827a400242ec77b202d216e29b901890b310bc81047938ef61e4a0a8c13d02a1055e09e8156829f04f40a74155827a05520c0c13f030105ee09f817a86bf0ccc1af417d827e05f23d1c77d0f451ea63be87a88f4b1df43d247a18efa1e82413c77b1f711e3e3bd878e8f231dec3c847a78efa1e9a3e8c8270fa11f9641387e48faf209c3eb47d990d21f623e7c8690f9d20fe4348866903321a441f47e390d21f8a3dfc8190f7d1fee40c87fa800b2174002483390ba20ca3dec8950f7920f644a883c906f225441b47d5912a1f52400c8a310011f4e45887d28f9722c43e547cd91621f3241dc8b110751f6e45e87da81ab22f406a408f917a023a404c8bd10110c16447830490af223c44e4605910218122a8c8770aa1215643a8550902f21cc2a8481590e21542280c8590a011f6e42a85008fb3216c28047d390ae1402182c81706090b8640a82e081ab1f6406a47cb8fb60352047c7cb011d1f463e9808e8f9f1f4404747bd8f9e023a002c7bd00091efe3df8004a1db159432750bd80aa42f2848c05f2159419e02d909091530e0c454429586760a522c0c14120cd054e2c08152a09b016c8265011867a40423ccc7810f311eee19c87ba86d301b41b4440586721012360c7850d81078e0a281e28f5b1e0c3d647b18f061ec23d9c7830f65066e0a1819a8333050c0cc43df867a0f7a0bac14102e905ce0a0817282df05040b74171828205c20cbc143032d0d3e19c834e86ab0ce41aa460f8f0e183a3cbc7810f2d1e563c0879486db0cec1b64261828e0982233c33f08cd05b60a0816c8f371e043cd435186720d421a6c33906990abe03582ae9157170c455500580d6401280ec3252039407e3c1901e9fa301bc7e84ff186723fc27cfc5271f3d421e1ff83509fbf0bc417682b286b71694199908706b508260dd8fc882ff169c09f8fdf02fd080e10182e7041143ae0318fe6a08b06ac82250e980c6439e2df8fe69fef181c32647f18b4a1fc47fb9068a14f164c853509780be020a7c8c3211f21410e13180f4905f01840dd909c8fef20643fb47f1827e0ccc3f8882f02fe425c1af5003835604fc80182112085439602e8084a1c700240605045827e08443499044a08341042e950e1807a0ee415c50df821e002c04150dd8a76401a7efd0410ba90abe0a182af1fbd436e3dc8830a13b050c84e50d990c2)) (q (ReplayFast.packedGroup 6 0x3dee19182f69a430564948828a943f348c64e82fd1446287c93d8d211ef64b4c68e92d5103a091411c823f15762ef45a186310c7a4a9c189832ca5ab327495cc2fd25714b4e1258c9ca5930c1c0ac929105254ae67bf9198a3d3186c8f4527b993a4b242f8927b1ef64b4c1228abb1446287c11c823f177a2d0c318863d25714b4e5118a1f0dce091411c823f15762ef45a181592392061c0e552d182c2074a967c1df22f13dee7bd8c9ca59b4a543554f7b848a08e411f8abb177a2d0c0ac8f7aa5970d2c2ce52c9993a4b1e1258d1ca58b15c4395819105654b0e12a9126a5830bc410352bf84ea081a95ec6cb10dd4aee03c811c8e571c843958570a573449c17592a6a56f0494145510984aa442295ac15903a54ace183816725630764100527ba4f6327294ac6710cea15c293dc2c3048a2aea44dc77d1135494e1bb927aa46b169c92951dd85fa48d289fc51b23b944d62c39134a1930df486450798b4a44fa1c4c38920f148562cb9214a3870c7c8e1526d8a5e4a52935c57724d949562c2926aa443014492a5209860248228dac42f244117f62c685fca24f0c1c8da50d78362449a3bfc05321ad035609080d48c0b1dfc30247cb82421f2a3e7c1230f9d023e091808e8fa3048c3e847bd82461ef23e6c1230f99464e18e9192a5270c2c949514b806a452a8bbc05b22ed48e62cc9238a38b148c8e251db8606476a8adc04722b541560d5905490d30164434527f8b2a49fa93bc27924ed49d62cb9274a237012488d52058a564812800c06f200116060248580a55f0ca433d81871f654ab60c4805d039941860c19060a32714dc8c946198c3e186290ac34d0a524852955c5330a894aa60ec830d03fe080405480a5004206140e581c90d42017411352a7a54215c43c282591f194a960ec8783065219dc7c692a384ae46c2950c1870cea3eca94fc677203d4a766b78516a537132c2a452998a8a4a5e80587a4a52b13047ca5179864245e28b7c53f22dd4a4e3768794a5230bc41728159040146c61128229012246c28cdc30723360a32947c307058605648cd91b4a51b0bf48cc528b85da0b8c3218204a37f011c8df52898c961e62943c3290cee1eba851c48d0fa51c8e39190a2a50b0cac29f901f0f6219cc851528385164a060789052a1530cac854527f808207ec0ba527d8b22491293dc5a50af249ec26d9068a4f721e481782a5898e491a151c2a505ae0a8a93cc6030cd949de06c9164a227013c88950438fd2410a93ac04706a944661dd91189feb017c7fa527394b608e454452718c0e49be2df867ca0ff164483f526d8b461d2c2ea526b84ca0552820d04102f949a63a885d4a4cf15e41c6889ca02f016c80b50518b66016c342905102f9499601a85872059413e00b904ea02f16cc80b52638c9a02b432750ef8d0a40bc8779066a4c30f8492fc579069149761cf8ff09fab3f543c84ff187fa3fc292dc0410b2a07ec0b850a18b6e428292cc5bd0d0117fe35385fea4af03e43dc524b8b2e492a92ac37906b9494e2ba81ad0ba5450e0379142a4a30aec165524f8e4a12ca7dfc0350b0e3efc89c43518b2600f41da83509f7f3efc1a4520981de482284cc607213149363728796a4970ec41a64fdb9fb6193a84fc593213d492602d889ca13f0ff484f524780a20d7a922c607208d490e2d1874f0ba949060b281fea47f164c1d8835187fa0d423e0c7c10aa117f61db876b0bf948f61f683910691221e443882d069122464198890a47701fc0c481d0a4730a040b752378c5e18ec2b852358a3e48ce7ce8790a46314f4396810b096d48be188852b240a3f2c372921ea45b17c439483610cea061c2e4522b862a0a74196880d103d48a63c3860d0a2d489e08181090041489627784b8a447077c11452218a3a475290fc6390c5a15c290ec6e90de215c2903c533231a402c2a246258e0a1b1c3a946198c4a1864903521b8a5e14cc64a52198abe154c37c518d863a46323ebc7d710d5485e2ee8361078948562cb8f8306a6484e055812ea423144428684b6a41f1144206509f8d46427a1c5c38b07123a427a4cf3f1d0e0e5c7a4520d83d609b2905c183044d482629186df0f2640ec90152079eee174a902c3110f2d480e22b84c708fd48068088516a3ff14948bf91daa3b314ac8ec4fb59f6a09b28fec59902e947ee194822b8e4a14ec3d8422784560bb4113485d8a3a46b442e51f98c7e10228fbc183056d47ce33b91f2a3eb3f7c11251f386521eca8f8c5c5033147be28f8826a3db118c07151cfa39e22ca8f5c59502e147a62928790a3cf1afc8ba51e58e4e1ec28f1c1830449478628d84d50a81477e2cc85950f354636299918ca3bb135423f51db8c4e14943c951d986223f2a8ebc52510b947561e883f2a3a71bb43cb51d189f211fa8e7c84b08fd47360c79060a397195c7b551c98c7a18c42b851b78a6e46da8e3c3190f4946e629c91b8a38b0c0436f878ea30f461c24c48a5907e22928e1c65d0f4d470612a828e9e5b195c7964f899f121e3a8dfc59306a546f60c482b0a313148c3a991890f1d3f067e082a0a3430c048d0878ea3773df43d348a7904a229a8dcc65b0f4d46de38487a4a36b0564146417982f20a7a8d9c3d1084d46c60338020a35f19047e551ad916e20fc2a051ab9efe40ca87cc5bd21f146a64228420a34f) (ReplayFast.packedGroup 6 0x3a729cfc07303a54e760c38224a73716f43a3539981863a0a9cbc15904054e5633d867926794e4e377816105214e460ac938f8c86080a942d01f0cde4a129c6c43319f54e2e7cb9012a713057c145538782be0a429c2c6450f354e0e194867b044a1714978535b865214fc7cb857125b619ec116488f911e4d6c97853818c7e1e628d1c53923454dfe97088c6a5470bac17892a2a6fb128c9bdc5050a2210429bcc5f30d554dde0a39344a50f07641948677250e4ca42e28fb2a6eb1e1c0ee82f6a6e70c1c0b386ef0519021e02e8086a6c30c1c0ac9360a66302bc998536f8dfe45ba21ac43506b2108a9b1c6ab0d62190c226536185160a4494886c326c54d762f9815903954d3612b8f8ca5eb17b43778772a5b702fc9a651898da6136c8c4523ba3ae46168c292e8a42703cc909510f839601840e95091a12204ea55bd28d156d4416225910e943f02a401049f5943e4b6c43992f526c248ec569910513ea407c339832b0f060c1c17b931b03ba3e8c29f916f26de1adc9ae93718c7a4c629b7d12714ad4d76379935ca6370c1c0f992b693eb407c339866f04b20bc41958783060e3e8c98d936d209e15c400e89f501823b2298dc2f10ce619bc12c832b0f060c1c7d1853f025a3e5c2b891c902ce0802882c32b0f060c1c7d1853f201e407c3378673220a4d743779285003e4c6a882c32b201e1e0c1838fa305e2095c98d86ef02ce44149b6531ba2de1c9480f86730cde0cac29f904f2636043c09d536d860e18f40b38206a637407c339866f250a413c98d5201825a02bc900536b80d6066a9b4c6f3051d4d9e06090a8a4772b4c19282550f060c1c7d182f703b60c1c12a823914ae24fc2fa815924760a2c9b2c0f101e600829b1c6110f194d8697a929f143d4ba6292862725d14bd697a9354a6bf0c1c178827503fd4d76183828d051e059c0948f970ae1223e0cf888f00ce42a29add10d111e01ac09d535981fe046a9aac24b26a94d5e32492caa6ab08e45db535385e20b9c8815351830a01fc0e7534f85e20b9c146534d817a008297aca1f25b621cc97a8b3ca69709643605349851a0a3c0228170942b242c48685709423284450a8570a01f0964373900ea68f10441d8840ea5eb4bd480f50dd8e4a43729a2c25700414bd697a83290f064d143249346a68b19e433d9344a68f07641838529015e3e341038275025d4d161948783267a4d0e1258a14a68319e433d83290f064cf299fc6ef0edd4cf61838f8d1f4609642b852f58cf2076418392f50c9a16440b39311852204940ff4873a5b6287c97d887326224a7c99c533b8bd21aca99ccb0d04622dfa99bc83d23aa320a99ac6d32667136c3a953318a5204ba997c7e102394b7e39b92dea65b061405f8226a657091411f8a44a65308947c98228a63f0c2412a931ea64f0f641ed81e2a63f0ca43c187370e62440e7d1910305ed4c4650f92db25f621cc9888a57057a0b0c98f4ad3847208fc569531f847e0bf459f92b915f54c4650f92db253e4bea7dcc06721393e4e033819c90e73ee47c9901f1342269431e8631250a21ca7c9cfb9203e26844d28f93215209f63c1832b25f2076c339866f22de4c44155827d02b2080c09280a92592489c8354f939f262dfc99386b30bea4c7a993cf9306561e0c97c81db0182019c02e86a526464c960ac81cca6472dfc98fc23515094c468b7878306564be41788307250a1d740b38293024a080a7dcd3111f72407a98dc01d01813ee698f88738ce619dc35186a1060e1e0c195916f1f464c6c85482ab04fa0dbc0cf8159039a01fc43983c5095641ac7dc810e90e70aac318833910e647247dc872f021d4c6e195916f0ce619dc350863d263644341658159039a01fc060809501223e6a990c25905ed4c7e33986a30d420c1c3c1832b22de3e8c38e876323920ce419d83c4a627096414952c1a5820a4a988d31126254c7617b8fa303ba15c298dc3070f06095439882f703b6077482780c0a62b08e498a8bb8a633059c10149f593ea02ec49f53179f2e414a989cf932626295c15e8239262b0bf45b692b9862a0cb495c881ca62708e45dc4f93860e1e0c19481d91f260802988c2c30be249ec52b530fa12e42a2986c04306a94bfe00c810e94af091411c8a56a5f74bfc97d9303992e090c58652fba5fe4c3c9869303262218dc97d5311992e4c0c63b844516fe325c641844f0cbe3d7c303925922dd4c0e64b8c8308760ca43c18f8d04e6326498193110806113a988c6d31ec14c3e97f92ef192e31dc2228c9720b631da986cc9705864c2e1248a84a613017485452ffa5fe2cf4308930785fa1e0c11c824b156a2edc15e832918ae4c0c18a832d103a3dfc3c8852526014c1630885230f214c0e0ec83071f2607fa980c0af19c54bfe97a8b3ca5fb02540f14b3d849608fc59e52fba2de496480f52f9860e080497bc26f05ed4bd6183823904962ad45db815925614bce32c92f18a7e1eb2977c3070a5202bc097827f04054bb633d8570956b09141258ab4a5d709bc10352df8e6215c296dd2db143d416e227905aa5b72f8c96f929f25b54ba605191d588664752973c1dd22914b963c892e3862a3e72970c82506594b7e11c8b5aa5bb2f8c96dc24b18194b6618680af04094b5e18680af1f414b56393916ea5a7196480f527b8cee1aaa50fca1f1825))) (q (q (ReplayFast.packedGroup 6 0x286498585c1134226940ec830702b206141008607143e4dcc7c94fdd833e2394641865b0876417a75ccdf51f2128660cf81d91f66286447289a1134a4ed49528e911906325c21d92fb134a26847d992a503b2088c32c8c9d0cfa417c2de8eb9063a4b6c614825702020aea50cc19f03b2088c7d988e51342269418380bf017a3f743c18a19269a059c96d820103fe00fc2c893d69fbb23944d289a1033e3ecc9528c9703b2088c641843b0cb232747d6905f063a30a412a82b30b7a3f7282fcc830a7202cc4d089a5060e467c1e88c77266203cc07892da87830f040454e918f0e417a73ace91036239d282fc60725f140a60ec830702b240a4100505982ca39c27eecf910f0a1e1c2b84f93a546411a76cc1d90f064e0c7c891631f2601ac8544eb98aba154c18392629cf701e473d81ab1d210d66183924084fb0954158419f91ca0d6413e8b7f134a4c8c16182bd037606f464c8c29111e3274385823b192e067c75c80670276320c29e80bb27753ae60a183071fba417c50f85c11cba3a5c35582f7019607dc75c419f833e04c476c80c71d2d21ce282812e8d7b01ec271811c84fb23945bf823511ca2dfc1ac8a8502b20b0c15e8c2904fa21cc64e87830a7e45bc80f93090b7a073411d8c970cde17ac350904f04061af49004873863632640ac870b0476325c9ef8c9900be017403f813b18d6320c29e84e3017613b476a427d91ca2a141ac82c302b22dfc4d089a5276a0c1c1318a1f20b221cc64e878322de407c17b85bd03b64a040e6823b192e4d9c350827ca5030c1c0429281006e4cc414982030d6e472483f5059950a0af4614831b058632640ac870b0476325c82c93df839a172c2fa8c6b09c61d543e2807b118239ec10887a2a0b3325c54282bd18520b0c64c870b134a268450f831b02b20c1c82c928126670a4c36193332346320a999c8c10f8a4cca940c0392501416617b90591bc639742de82111cad4c2602f9308a7bb04949644a1f85e2095c50f53db822236d29e3ce6b041e39ea941c0cb1af53af60638d9486b3239418389a513423af4991815906b209540c4828b01e64a0a1acc8e516fe30a475e932302b2223c1ac8c9d03a616ec7ee806700d604ec29e8c83191a02ec38c823b192e17cc9ddc7411db13af64728ebd1852095415889a1134a4f1a75ec8e516fe4f6c0ac81c906b34eec47289a1134a4a0c02e807f00c6017c09d8c6b0a7a320c64680bb06b203fc75e528382b20c1c94153db91ca4c8a941d1bd1f360bc494153d98bbe15c29ebc30705220a3c0b29344a777056418393baa76301e49d88e7aa7ab3df43d153d38b6e1cfa233c4670a2d4f4618f91b6a79f01e46a953cd8cd633ea9e5c27505ed4f26071851305ed4f1e0838101060e4f14829802105ee029428a813101314f16183816501e60a2a9e1c2550e4e0aca9e0c5bf097146f605491bca77f01ec63553b980be043a9dac8e519354e5601b81fea4834904041526382ca080493181fea6c7059c8cd533da40621243ef50df80be437a98ac00b021d4c1e0c88224a56708a411185c1254f01840ce5241a15a4902952c9730ce219d494a92a38f0a4cf28dec307024a02949a2828a943f3e6c0528a1ea0b3080417b8785239140a64b98631254d34763c28570956f4dd42b8872b03160aca53ac107237927d615088090fb9239647289f50496346a50cc329272927d64fa831914320bf453a8f9d02b24f024faca1903b2239418389f514ea0564100861104964c1c68e49f584c627d450c81d911ca0c1c53a815904023e6c05780a92052162432687870ace15a430392a31f1a0ca49634a7591ca2ad250cc8e526a9239e1a0847c91cb0c1c98a81d911ca286450e897311ce05641008631064e4a9a4bbc3271f1925ce31e92b291cf23941228ab891cb4c540ec826305fa23940ac8f9b0152239c16185f3205227d418c8f9d02b24efa473d31503b20c1c4728159040218447cd80af275e0bf44738319065a206c40e8f7d1efe1e4427885250f4a30fc3858ce491cf4c5447293af03b23e6c054815911ce0c5417e8f9d277d239e4bb8973254a316a472d315048a4ed418c88e511ce0bf4196881b103a3df47bf93b9156e29d415f93a294eb239447381d914ea464c55683270452089499490b90bb61ca482c930589ca4d8a82cc1d9060e4164982816525b54ed6122931503b22aec3c18f9127694f060ec93bf860e4c169828200a77b02a40ff53b98cb21e9c29c8aa6a76b0c9c33b938326514c5698a823917753e562638f94a74303e407487caa6c31cb408582b4a62b0bf452b815927720c6498a82c30be64d740e980611f3a050c9da93611fba03cc07885610042414c9d05315a7720c6417e8f9d14ae0bf49da9314a773295c0ac830704c627d49dc82c30be64d740e98061010a4eee05480391f360bc414553b984c627d452b9315057a0c1c0ac82550516039417e93b511661f8411c8b8d276f01ec26c811ea76b0af412a91270d86148c3c753b38e261c5c863c7b7218d065e8f88fd1032e01ac25c53b19cea069c74853a384aa4dcc7c8878527454ebe19081d9060e056415e818304023ecc35081caa75b0c54196488f8a7e0cac44753ab85fa1e3a9d4c7390f694e9e3769204a6374c6c17b53a58c824a4a9d1c2551f220c843c392c4a74302947cd4e9d88d6) (ReplayFast.packedGroup 6 0x4d0a668ccd1271a338a9ccc011000e02c299fcea927323b22285c50b02754c0e0ef80a72111476e058812e8803067c20091db057a47328edd1db27ae067c8c2929f27ea067ca028b0d15f62d0c59f8b2905fa4ade18c8539065a3dd48c751db833e100416191cda6562a1695b8b0c92170394097440192161002486c1072399242e12a93d7033e2a1411f932b121a242c8ed4a8584aa2c344d289a1047a2a148edd061271229d40988101259e0082200c401033e461659e93029f1346146414a158b22193a200c19f27ea4f5c94f840127f2067c7c48a150cb2502418191db267d4ade11e8a84a3b7067c32c940904ae09640a3823f27ae19d44d292950bce05ac96d92b682d703cc0b58290942b3e24200825705e2051c9fc93d7033e08a450a93d7033e08fc8ed4a1584ae051c48692db01e60a440af8a14a3b708a458689a519064b6c9099185a47631da7c4d40b27ae100412c8147033e1bbc7c48659252a500ca044f8988021b0c9eb82f127f2067c1149185047e3e228c2c257028e2c344d28c8325b6484c63b918523b510060cf840127eb2d0411f8c9a8803100494f93d68803067c20093f50cb25014a04533f847e4cfa9fad3f906124f5c0cf940d051e04a409293f50ad615642b0940112195036200940b833e1b0c7c49405847e0c0c99fcc29193a3264385918888034fe418493d7033e10041478129024a501432c867528124cfc2b5855928014cfe0cf93f908020c241478129024a50149eb80f101e60a340a092db0cea502c2ab85e7256f4cfc95b8776a81719d4146814121264d242b885f306b24c843bb81df0432139c9f98020a8132c3457d8b4316520c5417e8539280f4dfc3d35405833e4ffc9fac309051a050414780f101e64f5c0cf92db2446089c010818500d64c9c88d813b0a1a104450a823d27e928569958b0c88034f5c18493f92126067c37786e7080219d450a9401a802500e11f89a4a803424c2b8823f134110069eb830927f2424c0cf8400a7f74fdc07993fa9f132c3457d831505fa148c7c4832c880310049ffc9a527fb08fc4864401a7ee1b9c37783090ae2176c35586b10caa100c2009213025e4fee07892db2446089c0c98020a7f30c9c9eb53f7828a050c11253f5954e48ec54e53f380fe07429f8c28b267205c29f7c5950c9d4fb60c38226a7d71c643d453e984aa1bbc37392c4a1271e1c84953e7820e040401053e5a7c201ac11153218f0a4c829f1c03f00820a429f0c229044617040ce51d38616474a9efcfa31db127d64fa811c9db314ac8ec8ed90c0e407a3ccc5270f3218cc76c53d7833e2b4a9ddd3090109484e294830924254ed685990ad025d180635b86010de54e5664c84d1191946463879190a717118c28b5389861203cc9c453838fc2046a9b3c6c301ca480a9b0c32326c14d0e99c91670515479619291e4a6730a2c2cc828ea66710cc21f8cae917b04d445e4a75864629d27bdc2551ef52b4e5699338a64f0a342ca9348a6470c0c8cc531b89b20d0c23d84ff07dd4c5e99382f6903320641f953118a4e18fc3cd530b821609f2982c079023d4bee37f87a2a5f3017404152b78e8e12ac952c53d02754a8e39382b4a5030c6c40952638a6a3f3c4289241884e13fc24c51638fc20462887c53d021604ea75cc5c50e7d067e0cf8eb92409417e07b811aa053029488780209d73067c82f8eb9064e3a4275cc19f060e3ae40ac905f2562192c31a864103b207fc3c08f910de21ba43769163064e3e8c9a19028a2c726944d08c9918ee325c6148571088a4abc0c38c9d03961c2c2f285b708a63d8a82fd05f26aa458a8dec53f1f2d458e82f90cb96fe08ec64b505f833e416632091d8956b2ad45428249192d3f7609a810702024c5a75cceb9033e4e9c16583231d213e4e29c919e9d73295c0ec819f0f020c1c7ee8f8d1f463e442958eb904f209dc7c9812f0c8218d476c90290ac219f499450298f0214ac7c9863503b239b49a692db237a48740c982229fbb0c9c52b4f93860e3e4c98d8fb985e209dc1004f93860e080c144812e9d7314ac3c083070f363e4c1789311060e09d475c4f93860e0bdc0fa828c9db31e048b7901f0a7e16f49c54a5794ae4c8a75cc1fb025d3a463c083070a5648148ec828304e6432c0974e6d860e05949de4a1f8ac2159c33e48e5860e05949ca419f833e0c9c4724a19836a06a478948e5833e0cac4728c9d16fe067c18982ed05d60c1c1918c2914324c8c0ac82c31f363264092870b26652866472819f05da0bac183932302b24adc7cd435988c21c7c373934a833f23940cf8a19143e3ae450c88e5033e076473682bd031e0d6454293cf1f2139b675c8a1911ca26844d2819f03b239b42e08e91254a19f2736c8e5193a23940cf81d9045228640338c29063a3ae44d089a51fba325c81490b926523ee42dd82cb134226948148a8503b208a41ac8079026239b46469305097139b638c80ff1cd93ae6472819f14323ae450fc7831342269476c8f8d030a287a75cc19f1d72239450c89a1134a067c0ec8f9320524a949948229032616ec54289a1134a07641ac80791a7a3a049a681b120b24b6a7c9c8e5193a30a418e8a1902ee067c0ec93b5192e3f7411486591f26326438587a3117e23047bf880d23320b4414f4f93833e07644728c9d18520c7464b8fdd0452)) (q (ReplayFast.packedGroup 6 0x1b541908183100217ac2fa81c718d64efc74a84e30dea517c74786b721aa042c15d48018306320c29c819f17c6326436a8301064226844d290bf05ae465c3089027115a22cc45a8f7d1f9e20043e287d504d24e54085910f0166467c32c86750f4250e437f8c770576097491b519f830605240e68073280e1ac4586842d03d203428cbc183217e0b5c641853919321b5418083210d561acc32c8675232e112c63b85252476209c58688b3061a4ac44009408a32f326463584e3232e1bfc3848c8d0216443c14a9224a32f1d4c8cb87a0a17f320c29c8c990daa0c0419090bf0c22409c45688b31efa1f143d387a5272a196437f810b210f421c11250bf8a721aac3598659085a1e9c45f88c111863dfc3e287c70f1e4e5427a910f0166109a45dc4ed0642060c4d089a5033e22ec2958311240a47649c086410c5a505c2ef90bf202647d245dc4ed1932067c5f18c9b0daa060c79a9419282913b655b84ed16fe507c64e819f17c6326464d86d516fe0c8c45d85eb0bea06f40e393bf1d2a4f1c37a945f02621adc15d48bb833e2f8c64c86d5060222ec5bf44ed89da2ade8ec864115a513b65bf941f193a067c5bf8323156e17ac2fa8c6b17c6326464d86d5277e138c79a8e831e5e1bd4a2f81bf09da1ccc1594ab797c6326464d86d5060222ee64180bb0cd614e48d188bf1efe1e343c7861109ea1acc216919e8c5f10ec4d089a5033e18bc90291d9245e1bac32088ba8c5f0b0421d85f3134226940cf862f03060c840e881cb00762adc0ec940702ba088c33880bd28912ade2f982c1030607440e5803b064226844d291fd02ea1ddc2ca86b3077e40ac7fb82f104b64b6c111462f8876326c0cf862f15a60c3464d82c10be626844d28be3156e1844318863d0e561dbc904825d0df52ade19185f30d561acca1a82c10be60bc412e8205040202a4052815d156e06249f9844ca86b0c8c16093750d0e157ca1a462f934226940cf8be32902190c317863b117615c412e947ea90314a419182c11342269456980af25b24f3410182f105ea07747ee815d0e560ad2a3fc61124130b049b09209191951f60779202a8f7138c08f539d8c864b628bec073023944563359438a1970c043c94ff785824182402c80504d5213e3ff826a8fcb002488a443b887648140cf8c9d230a1f94614884f19321c2c865832703b24e747dac2c71e6d213e8ec8635134226949028591062214ac3c0924d0ae2432c19381d9030e088c11282f724ee459409780e1027248023f2c43b230a067c5f191d9240a164436183110a561e0419187e52196076417b825d0df11f969448c770c6a26844d2924d05821cac2b885210bc6062c3ba82b7097e03dc0858c8d01de480c42787e5023201cc0e84c97897e13949df811e91770b042f1818b03a2072c01d81748877067c5f18c9719364614a3d81d91176326436a8c8308763ed463b844f0c363d748be8f609f6b0c3418080af26624b640ff80e50c2205247da878c9177326c1808c97193a320c32d843b117631dc227861b1ebe3d747d8cfad1fed22ee0ec830d1342269405793311f624b640ff80e50c6e0524a3e8c292802094445d547d85821caca0a547b99362f8c64e8b7f283e320c8d188bf28f33dfc8e254778d721bea9cad39519314a261879288a49b0c3c92654758cb2501aa39c15d03fd51c618782f6a8df4d54865546d82ba080aa35c15d03954f662f593d8a8d307fc30394678b2a193204bc09707bd519600c80130181518e1289446a8c3172c03981cca8bf1aec37a545d9f460bdc100944b0d7e05742b8545b82b64b6aa2cc25104d108760ec821d030e51348e4540783060c847d953eb8632501a82bc31d27d61c6407f9056a45709449155457a8a203340678e64a8ab3b4ca29c0c71d15514675780cb1d15347619390931a3a0bdaa27cee702223bdaa26c78504be0bdaa24c2c128912ade160802104b62adaa25c56b003e0982a24c72b27ce47daa23c6df0a4603bc8d048bb9176099aa22c31d0a7250043d2870b1a315036a068fb2a8870be4a1953eb8a6e4faa9cad395191a51063848752a87f17d435551e9860247a2a1ec5f71fd950ee0a08143039550e61e88433084d4f360ad80ad04052ede9e68bb70cb62e929e6c65d279950de060813aa82703fca0954358aa62adaa19c319065950c640d8f7d236d50be199907ca85b10ec210539d8d6e1cfc7d5939ca82f072ca0b81d0a8571b64a0754298d6e1cfa9d4c3252751509e2dc8570a84b1b0ca045423800e0302a10c323221d507e18b831f193941f602d907d22ed50762fb81d0a83745e41789060a8331adc37a85eb0b32072aa0bc03b23f950560c18fdf23ee04c48bc5413863a1c6482b9192a82309ac08f88058fc62012a07c0ef04d5503632c86ff0f413f6e2c88fdaa817163c0b95409829209a2a02c6110401500e2a986f4a8030c748dc53ff8cb24ca288fc049223d4fee005801301054fe6102820127af010489b531f863246e2976c67925d94c569cc9315016147362fa81d288031e04295853f1f2e0c2c193825521263e8c378921d263e19ec978419f833e4f5c20091cd230a481437886e9061647649c093ff06161e041938fa30a56487c94a81870bbe4fec113812f20ea1d140af81cca39b067c8e653f5851e0114146538d82723e5c96d5343824a) (q (ReplayFast.packedGroup 6 0x6ac8bb4fb789aa134c6364f8f88862a3a0bcc31b02f13c9e09780210a0a038a763c28f0d6e3a9699c93689d2b20fc2a44a39847e08e41228a389a3b13843aa4d1b89be01ec223839a9a3314bc24a4cfb899613846484ce39d8e39fc0618ea4914b1d4c452854899a32b2c1818b84901b004497f479986561e6214fc80d053d325e3618796981b16247db4b3d8b321bd255ac6d30db2304245ac125241d22c616081831fbe45e2156c5990df50386161939281432ad40cf80a122de407c2de832b0f0646141868fa301c222d4163946f03b219e417b945d055a1afca2590a9116244340ae8589039522d60508a11033e1e0c1959185061a51bc96e81d922f20bdc127825b167a092c45a8bb782b64ef259ed4471a3503860508783065646141868fa3033e14fc80f916f25aa1c74a3781d905ee22bca2580e125da4804a394a1186561e0c18893de91770cac96a822b021d0ab615688ba93eb0024a11499f82e6004c2ab82609187191c37587948f331e0c7d187989177037445748b5934a268496d48af8d7e098241cc539017644523c9c21705751e362c886fa89e342943f344cf8bc20f2a21dc30d266102860508ab4885304bc8af81fe814310ec96381a10142133c0cf84f10f2610a441c824b181a315c17c943310363df43c6483983b24a2418c940722f202cc125865919c633ec66891a6900b0be4135478da88a33ea278c0a1099e1e4c125830d0632067c6068d1b1a320be4a1986d5103620747be8f7f104e1e3427885250c221e9c9808fa1176d1e4e59e80a0899f02849638793099e10a4050824b240a47640cf91850dca1bac31a8a11030e07646068c5704a20c443c0832705ee088c7d991650cb249c42de905701ba038468481390979200e02281fe8f270284267824b033e303462b82f90f264eb23e0c0e50292099a3c9c81d1efe067c60691c51a35177e17c82fb15cd138e12d8ff6899f10a416080a104960c640cf8c0d05f20cb440d8f7d230a501c32c92fb282910a69aa80a0843b0bf43c840a1833e10ec64e84e3014208742958311240a47640cf8be30c822c3417f938118ee18b46148c990e160c744d089a5058e10a4a0b85f50bbe1a9c99990131e4d10a6361825102ee0a7c457880a843b30a464e8c990e162f8c64d86d5058e3cdc79a94290d6e500a050c19f08762f8c2718c2904a20284188920523b24e0436186110c8231dc586852101de0bfc051826b266e200a050c43b09c608742f9819f17c630a41288c9d063a26844d28c9b06021f04267865920ae320c6468805014218443c98c770a4a10cc21489f516191e4e30883011342269445a876d0d86148c3c940a1833e2f8c128865920ae32344028c830cea0c042f9831d13422694359842d014231dc2148b0d061a0764958815d252a1c7c3b686bb1a3910a61e885390c4e4ba4051883923fe3df436187a90dfe1db2050c6b3085a112c9df80a125ae2c32050cc6b033e2f8c128865920ae3234641820b1346267c193853d01421bfc3b686c301de1364a0840a18a720c743d488c1118620343ea87c705420a7c07b80f9027602cc21380d108520f5c050907c899f067c5f18c9b060217cc61482511342269435586111906133c186864318ee149445d880513eb20043b686c30f271e4c45980ef231522ee0ec8c83033e2f8c128831d191a1c6407f82a1101620ec8ea809b064e07fc0db8fb2899f17cc358842d0d5618440cf8be319360c041288b0d099e323440289f518ee0f4405188ba93eb17cc35886ab1342269429483f7116a1db431d853d28ed22d638f88b4899f067c5f18251063a1c6407f82a1101620ec9748c77089631ac9df84ce8f83067c21d8be31936138c2f98c2904a2268c4cf8c9d16fe27d432c9057191a201464b8ad303ca190c63b87c11905325e21d819f17c6138c6148251193a27d432c9057191a20145bf85f3134226944d1899f15a6079464187c1192e31da3e0c53901760c04128831d0a4a445442187c70ffe3dfc46187a90dfe1c5c389876d0d8609a413590cb01d6185431087c12059325e96c93cd03b6077491386870e524f0255bc71f08c212ca4facb7f0be6067c5f1825113422694355861115a6190c63b8525190602ec3358539222a415c4218c8d1efe201440090cb0d861db2400c71f0e52472210ec5f3134226940cf8801043a48148ec922f0c82061ca0b421d833e2f8c64d83010be630a41288c9d063a087432c90571906323429c88050eea1ddc37f86c30f5222fc457c7ff281d20160cf8be306021b7c0778805192d087640085f31342269435588af061a0c9c7ec8fb3043a516c95448af993a30a42f98c9b033e2f8c35586b1115e31dc3088b0d014631dc216830119060f4445dc6df23fd22be308819f17c609444d089a5089631ac9df84cf191a22bc3ba9021116b1ca491b48af833e2f8c36f852301de432c7c78c96899f0c7438c80ff099e27d2400cab7033e326c614946317c518be23180e305e6145a276c5c3115d138e21d819f0c5e13b427191d90c822c34188938118ee028c0c18c83086620048ec86390c5a0c442958321193226844d28be30cea1a8c94a901304ba0aec08584db01de13a477281251d5920068ec86390c5a0c449c092050a56482c05e83df02721ae437c44e3887618bc45d84ed193a067c5f18c991936) (ReplayFast.packedGroup 6 0x35526ddcd5b1b1f49fc3594d89819e38b26b7d4230b7e033c7084ccb85022cf2454c1a1009e16b4a4c90552846169ca4f88790196363c2df85bd1152361470e906d026236ea454d423034252642d39055009e16b4a4f88790196363c2de902f21a6444c1058df528e60bd41748783110e1a0c35188a91ade0ec48b48d79040a1c3c38c85810586332a6b7d0551c7a35bc6c4906d012245146de48a98b4e1224454947f1b8d363e817859b1b1e35d48b49153012238e470c90a5091201946e1549f8342013c2d694230b36012419c94991bea070ca3987870a2a1e1428785090f02050491a949f0b7a13b47268e19247e0ff471c865510ee4c94729875d1679527e91a804f0b5a508ca5085bf293d5286a1185c924ba393291ac6992469527ea11911304161e0c2e486830d121a8c91a8e50a93b1e1c17a82ef0f0616fc8b682230d0d526e8b4923f040952666fa81c31c95525e3c287830e7a1cfc2428297208952563848e5ca08b411444354278f0e1e1419d94269a5b04840918d2d027e0012a49c7870a2a143c2848e091bf2524619d84eca91f2e4c32d8b8ea47b1e0c50f50ef8b4e013c8778878804b00942ba923ca91b0fb41a4548b9c2a37fc71c85bf284552262538746a90f15d434585d0a90b2dc45b5870916e9520e70f94819c1e0de46a94db79b6e04546f44c9fa9022d145df822f193d52063498e56a8ef1e1c3c19476a8ff04c46c954778b7e1a1aa39c1c11be951be2de8686a8471e1c3c281410672166c2b8526f8f0e1e0c6e98de50b4e43348268def0d1249ba9ebce4d219a380a80bc211202d45d62bc85771c0d448e0d5911980b63fba750c1eb1d414396220861b1fa9412e13a9174a083169c2ea4fef8b4e41027c6d01527593d1e18c851f28453cce26a8f218a364aaa782c65d11353a1e181861d1fa91616018858502ad1dfe0dc90ac8ebf0a049eb45d9860e3e349ba8680872b17643af8e88870f0e547a68f3b070e3d3a3afcf3b071e3d3a2ecc5d91d1e0de47a345d986ea0e0c7434395872a3d1c1b98f58872b0d5c1bd946e810f1d843af8f2f1e4217641b8877f072a3c1474191191e460dec79490811d52021c0628ec89e0b0dc478243959e5e001c01e8e83072a0e0c7948fef1e451dfe2ec83711e421d843af8f2f0efe011c01e8edf1d060e0c79188ab02223bca3bfc3710efe3a0c782c3831e4622ac825477f83420dc488c81c5037e3c8c7828f1506f616cc794835121023ccc75481530fce1a143bf90e51d9117663b08f2128e63a0c88c8f230ebe3cbc1dd803d0bb23c5402d85b322463bcc24488350fee022c04281a100ba05f41078ec8a2473c843b094731d0600f489154739e421d840658ea92102033c794504b822a3bca443c5b3209521d61f6802f110e21d2790c7590ec23c82a37cf3f06ea3d32a2fc03502ad517603090c4a8b71d643b0858d1e431d7c7908f2ea6ff4dfc8e3507d8a6641f48e3544b88a23d62790cf2108e23cd2a24c447088632b294bc533252d423e28d852f211e480a975c30705e24baaa09c2512825511629982fd063250d6a0f8546a8470bf4955941fa5c221aaa0cc8a12755505e26a86d30a4a1dec22b852f23c2217c43088491efe11ec3c7878b05a60f8c3ed53378dda4cdaa0ac4e10a915046196940f9d2a208aa04d0152865500e3199148a7c70be419644c98a5e13242a251cfa38a1b7c8e753df863e39da76cc3111db14f0e15f93c2a6bb0b0c9ae48c3861e230a8d1c31f2345495601892548fe3016c3f8509580ca42528d8d3f723613f5628f8fd4a79b0c249b2937705254f1e18e8b64a6c7162c9b153c18e5a12ca8ddc533237615129b4c4a926d14efe18c8317062a2dd29dec4e109962cda9cac3030f1d4e4e17182b49cc7031c06280c91cc5397e06780cd1cbd4da6036836ca6ab171c2b8518b880e462a8bbc2af09650d3e8bb834ea68b154c1b6533786161e6a83ed07d11894a5e94b8546a37746ec42f533384622c52998c533238d4c7611c823f15b54c3617582e305194b1e0a092c6a6030f2419c834b0ae14bfe18c889aa5f70bc412a93289e5701ec08e4e739ce63caa97bcd3d036a37aa96ec8d90472234226ecac309ba2a62963c145040130866368c21240e31c2960c5950ca94aa69f187449e4f0c249b293771e4d3e3e8268fbd24bd09ce18587810a560bdc139879a9e57111c7c74e7f9cfe06d47954d6f9ade032c6a3529982523e5c9b2520f8b16163c14652098a36481a8ffc70b0e3232428bbc04922ed398673080cd1cf93ee61838fb8919b233411f88d69d030c2c90e879a9cef14cc94c4a1994323a040d58e769d032864740446784ae0bcc12c8466a3fb0c249bb828f051a05049b251f58a5210228cec141233923d611f823911e93f8e2ca8fe2a33f0c1c98e519d828607228cbc30723390d362c9834ca317164c9864b1787da2c5a87dc2fd06593bf6031912e84f709ec97b4e8d8f06095487d4e798262038a738cf311ce2069c0d98e769ce339c40d68efc9ce73a3473981a7036639e2739ce73035a3bfa746cf091d1a069478d518589c2137c54a5177860e010c02392c0a22b0194033827ca21f08c45be502194724082886c51f0a3a31f2865c309217f3e8c9a282f6a0fb20fc2a35021a04208d41188a3ea0432b2c11e8a509f3b4a3417e8f9c9fef))))) (q (q (q (ReplayFast.packedGroup 6 0x8943e58de28fc706a46f147cf811e163c3d18e568f9b1f3432f866b19911f36659865d19611f2e1088a528783023c1e08d528f4716d48b541818f4606041b884a329051ee63b584ee8813023c28a85090816496c20447a386e21b8e047808a8c5704fca1742538e921d2c6f282531c0d1816301868b0c5506060c083710946383a0c0c33b0f0e0bd428a87850a1e0bbc284878305e6050419886c70af20e44302854d09da15c42cf85bf0dc60134036806900c60d9469c82bb045a34d469d8d511a9a0a6c10a813f16d62da45ba81810cc21c4480646e38d8e0e441b88d53011e44ba302c6c7071a0e441b882b18b3216542a9857906620bbc179829522620134036806f00c634e469d8d471a96353c69a85a7293a353430182150dc6354406a82b10c091b8e09f86b5053615443fb81808d9f023c04446c79c9618a60a0858f284d18163c287830b8652222c0c1311b2115363c3878506764d52222c883257a18a2212c51f28890f563c3878127de19340fd83e11a6600bc92f41b789ca2622047c08f036e37d2170c7850f06171439e408f811e378a156c04522a90a861568dd7041a0a846ef40d58f0a1e0c3b180d4855b1e143c084731b3209fc23882ad1bbd0a8623c8d99024a032c6b042538f0a1e04665408fa8e6023c6a940d58b86129c39e408f9bea363ca4c808f0d0a21e406a83850342094c91a80cb0b4e1e1c3c091750ba61a24150926b1aee0b8472742a1a932023c3428879034203541c285a70ba61a248348749009e37d4129889d246a1fd40658833110e12143c182a1060a1d042de82bd27ae49fc6ba43058f0e1e047b88d7905c307ec9f742a18f0e1e0c33e94971ca9094e6fa9499011e1fd4342887901aa0e146c48833110e12140d080cb246a094c43b8d771ade0c12129d4990342145428785090a26094c17082a11c6e49fc94e42e18e92508c1ab94991bea070c0d08783057a05646b787410aee1d2c2e490791ee2427c71642a185420b8483c85771aee0c1693f8e4e85c3389c93f8d6a84a752646fa81a120d215342bb869d1c7635bc1508e2a81ab023c34288792932169c6fa81a10f0a1e0406a830507aa166c6aa94230b360ce43c385150a1e14240a082e10aee094c70d8e3b072e1a74276854d0e9e3962182c30507ab363c8ba85a70f060f542098391209a433491a84db0d1238e470a92711c6d104e70387511bfd0f562d390410ba20e641c8869329150c1621683051b12094a182cd890b4e0c1492e8ff11c3638541b89268860b128c1b8839f246a385a06ac08f0d0a21e4a4c85a71bea068417485090282083406a83390b36508c18282e1054245a413f812e860b15d42bb8e1b1c9e032c1d090a71aed0b8617083970d3a174a170c7870a2a143c2848e111c5613b42df8e2d1c521d2c34985d081ab37d4106808f0d0a21e43f9882b293206848ba80d505c20e5c1c88dfa85c3169c2e982e10d3a37ea170c5a70ba61a2402787830052497c2228e11113a48d471492711c4d03566fa820d011e1a1443c87f3105652642d387870f0203541b883a51bf2032c91a802924be35a470b83e10b2a07ec32a40d5a2ea068470783910baa1d24277408f809e52646fa81c30342023c1b8839707320e441c280d5041a0f540af8161058605641708df90b5a0c12170c04f082641542d682e088270ce402791130416050491f91690b5a104ca4e80cb1ad1104e3c385150a1e14247298e190d5613b464f874b1ca90f5682a85ad05c20a846fc8305a93a3812150c2a10b010b867148e1122da361a150c04905ea0ba4a4d42538aea15dc7278e2b24ba386a106c7850f020a043b48b3c81ab16b4a45408f9bea363c0d0804f293222a42d690552226082c6e380d5011e394c6c894771c3604c48778dc481ab013c0d094991152032c43c85ad20aa444c1058e051b06359c04880d520da36e40329477214a37e206ace050f0e1e0ca378e08811f013c0d094991152371c43f80cb10f620ac43e91752226083482a85a721a60c6c09f8779066200a492f847908d211c469682390462023c43782530d6a1b2c36780d507aa1ee407c87cb082503563e7830505c1023e0d094991152371c01480cf10f620ac238804f22ea11a423b847924be0cc436380cb112e444c10685ad20aa169c869813f0a9e0f4c30287cf0c2a20443718251054241b408d87dd011e03543dc42a1a932444c0d0820d0b4e013c869831b0052094411c80cf0662032c43d85ad20aa04fc3c082a101f243bc3dc87cd1086109464446c7809e371c065887b105621e48ba9113041a06842d690550b4e434c14b831b027e1e043c187490e961d446dd83310052497c23c86d30d8e08e43db83d30f9e23143d18ca88f9f1f8c3e79257023518161e988190c09371e8ba81a10b4e174c11d91129b771e143c18e091f5638126c7c7850f020a041564d898b361e143c08d5585021bea454c04f034216b44548d55019e38a26aac8a92932508c0d08df50f0a1e042de80cb1b12355491a926b1ade36ec93f8d6b1b1e35da6ddc7850f02389c7278d8f8d3a45cc59e4d6f8b361e1c3c0828102b2393c6bb84070ca93556a4c81a11bea169c02790d320aa22a4a1185bd1ade444c1058d8920da032c3c18879205e221c38787190d0635541618159169a08bc6534d559bea070c6dd81311b1e) (ReplayFast.packedGroup 6 0x27364e680e505d2142404d812e939b11e444b49cb8f0a1e042cc86f30e921d9472590c911d33944471c08f0fb923462d286972099225e0478e4f24b635da3e7c6151eed04fe09f85f9804a38ca209c02f291904fe0478db522be104c1f383e9027e17e43e787dda4b635ea3e7c58f0302023c3c387850282393c3e785710b7616d46ed91111c991f3e46e83c308e238da2fcc08f0bf2496c0678d4a8bf3033c699413f87d20f9c09f8d63011e496c6f6413f811e457c012835703021e043cf827f0b2a393c156813f0791104e0128409011e2a7421c8a9a8783023c1f383e9054b36a492d8d58804b06040478025078217e42d282a522be220c3a4841324a6408c23988791a6e40bc01d85a511a1104e1528025011e457c6ce8413022636e2209c2a5004a023c8af8d9d2242045c6a042a58bf216941e08025097e06048ba87cf0826175443c902f091236e43ee82a51a811f3e01285f90782494c44b87ce91a3122484b8d96912f11c42398d4f112e36b23e7c02508e237c21e0c3c10f9e392a441c59911051f3e3e781b51aa5232e0da8d4a8f9f1f3c0468df48f9f00941e087cf1bd6225c6d387dd022636fa44bc08f027d1f3e3e788a9011e04fc44b48a98356374a3eec03b011e425a3e7c061092300ec0478082835b10743ed40259bea00940d68e5c841b1e143c185c505521cfa0d6ce41035a390410688968593380423c8da6835b1d8c1e08181011e1e7c13f855305920aa488e81ad1a9222a46ec41ad9aa6378c0d69496855b2a5c36f8a62827f00ec13f93fb01e900961e08357027e1a246fa88cb004a38d446883ca804b232c6fa813f0d1216bc1e08181041a0efc70780251a92353c2bc874b0b9e21e4817847910d234dc1568d38804b04fc6fa8e0f0b5e0f040c0808f09221e7c2b985950fba1f3c43d8879105640bc43482ad1b8200940928d5a8fbb023c3cf85950ae600a40c08e43055a36fc434883110560d241f681251ae1124609f8df51c1e0f04725802900a208342d7842d0302023c3bc85790f9e21ec43c882b205e0d24434924720c614841e88491091a06d447184791a561f6c3ee811a91c71de46988dad0fb603bc42f8543033e299a465cdf5027e3904707820d0b5e0f040c0808f11c6232c2fc8579055a272c6a787cf10f240bc47447cf8d1206043e785ce91d316bc47449cb8af21a242d7874b08f2173c43c902f1a6e23a6923848509cd238e28786ff0a260d5c25e84e691a300ec6ff85790b5e06040468e3b0e96173c43c902f08f221a46d291551b7901566c68e0300aa15e484248cb80760efc15c413f827e0f040c087870f06392c72b8e0f0af2232c72886990d0619f410585c12246378a3e7c7cf1111232e2bc8181011e1e1c3c0878324b616543268d7b07c200bc1a488290d0a03146ca90030d06378c1058ff6827f04fc2a98e410f9e023c6fa879f112f396c70784791b691e7e022914e8bf30f04725413f8bf204fc3cf87cf841a37d23cfc08f02821e143c38571001e05cc82783c11c961e7c0c08693139a0efc6a9479f87822224047879f0d2623ac51381ad057e06746f1479f811e0f0403992f70d2623aa09fc3c10b2a04fc728868b1c9504fe1e08599111216542b985af030204fc72185cf10f240bc43490bd1b8204c46c6413f878217e42cc88890ae616bc1998181011e180c3cf8e011c0e173c35a887b10f221bc817813f139623a44348dd5077e36e48b092f68f3f180c1e085f90b3222242b985af0dfe10b41ab83330302023c28785130f9e12f407b86ff0f021e0c44b84e50ede33246638a93197e45843cf85230a82378c7258e5b10c606b423c9162912f1e045128d251c96396c36590c69113392c3a58e5a8f9f16642b985f9078206040478e4b0c0616bc19987830b9e21e4817888910d242f43e787b70d6a37146c88065112e1c44664927915820efc1058d4f033606b46ef4897996e491c1df8d4e8f9f16bc2e7887b1056000c92f83e1089d17e62d786ff07820d5c1998181011e143c2898e351bfe12cc2bc85f90b2a166471b8e3b0d16180c35a874b0b9e21ec43c886f205e04fc51288691bae1dcc8b08dbc8bf315e40c0808f0f0e14543c2850f0a121e043c18513028215c42fc8e3724b6193494e83e1005e1a4c1a48a2d141220ac38490fe8bf31a2c30188cb145a28243848711218d0f063e783bd0782163c2fc8897110623446ff8e3b08f236948a88de891a30f044688471022e37948a88d9c91a30f042fc87cf077a225c2c788831c0e37c48a884731b59225e2c7808f0f0e1e140a085f10bc215c428783570a261bfc2598897090e124c6de88d10352375c8028de8912f282412488e28bf31f3c1de83c10b1e023c3c38785028217e42f885e10ae2413c007940b112e1d846db82af11a206a46e948d191d6092c46c4897912e067415f8df2912f0bd41778de1035223ac91e823b044a23422fcc7cf077a0f040c085f906ae1e1428787830a2638242db88a3115237522fcc7cf077a144c2c7888307820d5c0c0808f0f0e0bd43c2850f05de1e0c0a08e5d0b6e228c2b885f90d4a089444b84711bbe22a60d49496912f375c0d492dc91071e143c086f290fb394c8af8daa903336a48af8e4e8feb383c72084711cb51f3e1e087cf011e163c3d181810f0e0bd43c282ef028201e446e85710b76)) (q (ReplayFast.packedGroup 6 0x15421684090302023c3c38785028235246a68d410aea1a5c2df833107ce15c42cc8d4f0352094c879887b10f220ac44c902508e2000c0008d47088a153c0378d3b03563fbc105947680df16fc85c806f052e3f5c24284a70e363542129cd490b4e168c69d8d5100de427497b86b3153d06a63a587511aa2351c06a8d3c82db01540d48d4107ce35242ba868d0cb2184419d842d0812060404782f505de1e04179851302da21d43568b9b1a662a7c675822500824bdc7e491b11b1e038c6a7827f0dbe2fd20d4c0630921015609f86c71c1e38cc02a80251c3e0ab46a94055827e06a471980550aea0ac472b87870f0616fc343867d04161a2412981b503020a841eac04f1fdd0ac60d48e3305620e940b48dee856306a415842c98ea237c2158c33b0f0e1e140a082b11c7216fc2b885990fe90ac6238808f1bca37a46f8847322be366a0d4ce33027e06a4156c03b00c60ea436741a99c6604fc2d080550d1615d40c081a91a8206d42e988790d0a0ab46ea82531bc90ab6108911284a7023c28785130b8e42e40378fc905523f9c7eb83a5096d06a6719813f00aa15d40c0808f10ea37d40d48d330ebe353c04784791a6e1e7c2388d47074a0ac20d4c1810aea21d419d8611011e0bcc2898141036a433443d882b035201043af80c704a636440348091024a16048804253830200a492f83e108e211e40928da5074a11320d4c08f05ea0ba410292391aee11e46ac827f22f505b61058211228634ea09fc0251c3d01560128e1f011e18a402a8e4324b635c4065813f1a91015619d87870f0a050402a85bf0ae2165472841699fc2527202ac14100aa05a42a685951fc20ea44654169811e06ac0da8d3b027f0ea477e4055827e015404781691c9a496c7f18d75019635320b4c181219a21ec4158169011e06a40b8816d0b32393c23c8da904fe37b20d4c2e90a120114020812e82d3060404791eb0066008c930413f804a060404782f505de05047018e050b2a1534a498dd5044a094c108889514a6013c1d48d4080ab0cec0c087870a2a143c284814100aa4f5c86685950a9a13b49378e551b1e49ac729405590f21a1419d808f0f0e145428785090282015472685950a9a13b46ee8e5520da370c1b48e3908e611c443e405590f620ac2bc8181011e1a4c02a8a93074a0ea409f859506ba0f541f08029069104fe0478e3708e611c440c40558676060404787870a2a1e1428785090f02050402a85c309da47242cc81671c9e11c471b83a50559015643c868500aa0cec04782f50f0a0ba428782ef0a2605048a185c7217201bc2a691c902d23f847eb820523620e9408284b680ab0bd417782250302023c6f182112226294c1d48d5280671e1c3c092c0804b17e409f80250812023c3c38785028200cc02a858f0b6a413c2b8800f225206a417a82e9040a03246ca90030fc642b46a941a98f0e1e04350864c80ab383c04781a907ce0fa402a8e4324b635c202ace0f03520fa404787dd0066383c0d482c90b4a0f9c3098689027e06044658695035610646f68ddb00aa20bc0468f710e96393a309c02508120d743bf8e42835300cc012840906ae060404781a906ba20a472186a90d3632b430983c8905306a4019877f85921aa63c382f505de1e0c33e86830b82088a34ac5a50302023c6c686a90b8206d469a8d81105e02348b08d931b2235f43a590f710d10b2609f808f20060b240da86131a750b260d5813e83530094359802508121654019813f011e1a546f181a91bc604fc0d58d49027e023c0d58deb011a1e7c1648e468d53362c0d58d7e8d2b1e14801924513b610646ca40338066395a1e0c05d092100ce0128e0f0812105c414803311a20d74721869119a600942048e0f06ae20a420b8033030223441ae8e430d2232c41e483e91ae61a54030877e86bb1e1c3c09466806700942048e0f10521aa4707808f24b6165446e813f00660fa40da8d631a661e7c04683c108f235da019ce0f082e023c92d8025081223742bc8357030232ac1e48033069220ac1ae48dd819a35c2019c595011e496c019802f1ab21e7c6b1435d882e16ac0c0808f10620d7402691168d5300942048e0f0d5220a620b87870f0a05042c788290ae2276c1f383e911d120a62c784170f0e1e042dd88290c9a234434ac2f505de089434a48d187ce1a3466946959bb61a541088ba6905316ec2c781810f0e0bd43c282ef02821a242ee882907ce0fa44718ddb044a08445c5482999a632ac4ed85dd0ae1184e02e9116827f383c01284090666060404787870f0a1e043c18141027e00cc46e857f11a2163c2fc83e7151e2a8c47088df154a0d242b888290b3e17842da85b70bba2a8454f868d0c26395438087b691a3237409f8033004a06044e58599139a234423c8e2a91a340947de88d0939b11e472349cb91ba15fc09f8033004a10241998181011e1e1c3c287810f0605044e589cd1c4a0f9c55188e111be2a941a48a9f0c2615c4414868d0b3e1a1472287b7208e16f46ec8e490e26419a4e6c9cb11ba0094204808f0bf20f9c34b8a9e9397237430880250d6523760128e33027e00942048181011e05044e589cd0b32220c3a48a6308e61e1c3c287811c6e38d432685db0be223742b84a63811e145428785090a2611cc8648a259c6e496c94e49cd939a04fa4e5c13f1396) (q (ReplayFast.packedGroup 6 0x7c00783391c1e11e46da80f508ee12fc3c087830da6287451b83c30dfe26f4314c3191ced0f0e3c08783146e0ba400082f3051a374419d833f097a3974385888912fe40141e182bd1bc6354c0d288ee8c271e0430989d30da6274230ec3710c270cec70f8339002e003c04294808bf31d240008dd105d20bcc131828d0ed60b0c8628e4b1aa606cc89a45cf834e378a2cdc0011ba2007c007826304ca03d46da45998672383c2388e408b1f0cf419f8e5b0a2d160621c89f68a9f14a4057841089db51e44304491864a4f0a237c4430a8d11169d6832d0632260a182c0f7022204ec05980d0855b0ab429589bc8563402c2a042ad934a14a422282ad09962672156c503134a0ab44d68529088a11bc4da898f0c36159c2ac87890c9a0cec19c833f056212cc18289c50dfe25c47a58533063a1e9445f8f7f08e240ca237c4e11349111615689ad0f12159c2ac898f0c9a186c7b342ad934a14a44c78443088a04b41564445934a135c16489890a5614a44c789a5137a265c29884450be21d241e88689119214642a18861107621247bf846f09220fb4819449185920cec19783391e820fbc23d8f390b4a188430a8459218d11be28c89a50592262429589bd132e14c42a188611076217c2f887490a52263c1e8877b0d12232419d832f06721b6c36f86cb12b611bc7a083ef1e7216943e785ce88df146428485030ade005c00e846908f21f6c94c8da2888b26f44d285590ad60ce44da86f309aa1b4c8f08f4510c20fb48d542ad8a560ab44de89a50ab215ac4da86f309aa1b4c75942ad86720ab46b28d6d08e604a46ab42ad8a52263c4cb83d1134a14c4221852b137a1dec16489890a32140c19c8129055a135c42f8eab1d3a1f6a20dc33d067247e220cc9ed23ae249220bc41713c6189c48844178c36187448244158362068c78d441383d649921c4c343131d0b261648388881307a475843c19d2a22da1ddd0d908f90e2619c833b07290ac629d82b086bb3e342a4430586760cfc9e042c986e2005c0078084856721842a442b186760cfc92742a58a5a0a92156c547054b0cec19f852f0a6214cc4f88a0309ca493a150c83d07dd094e21c89da8353067c4b041818a6205b626b8544827f1d9c37a408f8c0e182c114408d8aa61574328406f8af6174a02ac3030c3a147c3c8404987d23efa001c57f0825000600180551bce012400180551c46023c000911f0b360a043cf8e2b08ea368202ac08f0002446c8ac83ff07fa0bd417482048093000402483b109450126719800380de172c02a808f0002446ca11859b06721e1c3c2850f0a2612ec2519159207204fc82385c50d3a4414259804915522abc001816c809300042cd8055207204fc047878706721e1482380491c7237bc046879f1ca611d46d5404980aa0124001c417000505b670c8e55090e38e2024c06f0002166c02a84bb20724564a11813f0b8a1e1c19c8785208e143c28984b30d3a023c88d84a30b96441467a87831a0201240b6819118961c64066830482db08d45d3413f800245642cd80552072128c25d806f0b96508c047911b05ea0bbc09f869d044a172488281810dfe1e043c18ac1155229640b6866b0e5238e44038abd0ea2394a0c0c08f000201bc2cd8055207206ac4548dd7011a1e7c6ef84751b3105b63bc87810f062b0455f8aa914b22abc29185390cd60c7c22b8e191a5e1ea420a87d8827f00048ac859b00aa40e425d806f0092508c047911f2236143c3c185130b7a12cc09f8e371bae38f4321869d03562abc56087090e3237a455e82bf14ed04fe28780010b36015425d90390a26508c2de84b322b201bc2e58049011e446c177878305e605b409f915f0f3e0b2415987730d3a22a455e8ab114f22b0c32187191ee105b628780010b36015425d90390a2612cc8ac806f0092023c88d82ef05e611bc23a816d011a0acc0c086431bd906063c087830d3a22a45578a7715822afc8c98fa90f1504fe6cf8da91b5e04fc6cc416d9c36393c72c8ddf027f190c34e848703562aba037c05500920004047806f0776390c92d88dc80df1b8c02ac0cf0092023c6a5925b019a34ca024c0cf1aa6023c000911b0c220bd417482050a1e0bbc1e090908007000437183a3011e012420d8002806710e4554402589c23d1a000c001019e0152000c025000218a470f4001800204fa001d2f91b09000602a842d0812023c0a0800100de000c6a58d4124b616541ae81a91a66153434485a1030234ea001c03302da000c0d48e3702821e143c3833b1c9a16fc2b8859908e2393a0d4c33b00aa10b4204808f0f0e1e140a0925b0b2a0d742a685710d12167c2df8d751bba06060d5838882db0cec3c387850282380c70285950b7e15c2019c055011e00cc701925b019a359a019c5a100aa1a440c0808f0af2000c01985cf10f620ac81b816d08e611c444b915f054905b604785150a1e14242898a2480670cec02a842d08121e140a08749110605b43a8874f1c9e39641ae80330b8647220b6c33b0f0e14542878509028238dc71d85950e9613b471e400380c600ec047800280df000419d8055085a10240c0808f0f0e0bd43c282ef0282390c7008d4924b616546b8854d0ae20fa46ec85bf1c8a08941088b89075a0d8471a84c7172d00060478001007643f2001c3ad011100060b686110676) (ReplayFast.packedGroup 6 0x94e197858e838b3e5c17482f5005300040ff401f8052007c28e8389131d007e0148659038a094c29992ff1136151c4c7856b10be159ca108fcf016650e44cb401d803e003c00e83110a564e9c82c80f523b50e2612981c50cb2146c97f42a587122622129c02904a5071620b8583138a105c2c1802913da07142178a02838b156420b8583005227b428e82a50cb2151c42f88611f9e20ec50183d1084e07143598611078703148da41c58cb2105c2c1802913da0f0c50183d10ab214742a3885f1f9e109c15288611efe1a8420c81d928a60c341228201038a23c22acc4170b061582152c4170b06156415285618a62280a152c4170b0600a42ac89c5054a1a8c2b0842d0cb215bc430886b1efe209420c83070d2e0c5c18a8951130607644688f908d2f27148ec90fb1191106620c91d9146d15be21685468ad70c6418e89708acf1df432c885f10c23df47e787a70f420b6c18c898f133a265c1e890a308411566299877d0052105c3518561085a196497f889b0a8e263c16d831d10be21844b88f7d1f9e1e844cb83d1084e10843e980b3091a50844ce42c98a7a042c25e42a5854a00a420b842d0b06196416485588ac347643ec455993ca26d42b08a328593105c351842d005213842a488611efe0b244c7895b0a3a209c8ec89bc854b105c35182a50593476420b86a3085a00a42c186590ab2003c3ec88c905fa4bfc4f689690d2e0cb4222831712a2280c29883d10a8e217c4308fcf1efe109c20c80b3061a07648bc82c88ac3147497f42a589ae0a944ad43e3863a226a152c0290ac2105c35186a50ab2007c007856b0df603d43ec833b067203bc6d88ee11dc63bac7768db31dde0ddc36f846913a627a415283e28ac3105c35191d88787105c2c185670ac21a1a164c173040100a61e183e1082e160c34485670ac20cec19e83390ece14a416491f508163cfc7a68f5b119616942bc87791e0e496c0d0913b00523a2c0dc86871e32082c89142c98a52105c2a783c30896105c2b085670b061a1c20b86a323b2160c32c88a90592249411f89c48593147c2b7801f001e14cc44d854706320c7442f8903131225c47be82c90f4208f430e938d0dfe2364a1088b109d122a648e823f13791de62bc8035036244ea1e1c33d067210b48fa842d082e106c30886430ef20f0c3bfc51f0e961e423bcc4170b0622b47be87790872280a3bcc6590a661e9c18c875e8e970bf41818902882f06a450f8779082d146679a8f310e963cda20bc5191152287c3c1853f0efe166c20b88e1889e3d7228cca1f11521b8c2b385590a32194246fc5310a85105e20b8a29123a187c4f44413a0a21f9c20948dd821613a2454c8dd143e1e0c45448dd943e229c2b785670ac2156476c864d0d02287c29f830d0f060cfc9008fa091a3000410048cb86760ce479f8f4d06ee3d6a1c5c38b1e9123264de92ff146d22fe00082f505d20802454c44f0a7e1dfa453c33d067214a4057840a8a33149c327422b8656229c28c822b1339146628c88a70a5e1b8c15684bf0a7e160c3c185670ab2166c3bf812d137a263c326844910ba4394481830112b608ec8958930914f092c28cc32b04564b542c18a09135a25ec2c184cb0a5e1b8c28c856f0a8a21ac41285991db228a244fc2f92759226616091f68b0311242c04897889e3d621f1c3e3220d1fd622494488ecf0cf419c86a50d4247d22c1c7f50ade3b643b388190fb2225c4f289e909aa4a3445b883f0b05225e3ec8819253e407c32c88990a6210bc1e8854710be21844358fcf1efe20942138897251a02ec4a6489993f627fc26a928d116e20fc2218548912f1e0c51782fd23ae471448b89630b3225f47c88947112b0c5c1964883885e151a43ec32b045521d63e388650a85206640c88d9253e08d4498482990be152240cc7790fea26d44cb853109c21b8c28c812d0a5214ac2a1898f137a21843698f7f247640cc41389030c224e5c4ad47f5803e005c00e853f253e0cac45d94368fc704e411447dd8bea02123ecc51f0a3a27a23e7c0bb28711ea627382c88eff14a47cb477984a61d9e29486e28ebf10e44cb42538886094a3a8c3bf1e511b8e3c191bc8d9f18fc8ec41a9934a06a405091d90c824ff2363c30f0c821e5234ac30f235d106e293841a83531a540d446a9823e1f8440f832c8d2b02844d28695143a1a6e17e832d0d2f51e440e4695862e0c6449f929f1445153e19e83390c86153a348c64125611a3645387568b9f0c642e74655862204ba309c52723a517e612a83252545173e17c94312865166e3c0852b1f2d166617e93ac8b07151429889da88ef502495543c3887227fa197cf970b320ce4707800105d20bcc00f800f08f2166c6da80f5051a0cbc27480011ba20cec70f83391c1e158400b8749057e1dac1618e4b033a173c89a432f803e003c19c8e0f08f236d407a85990676387c00b832f09ca17e2197c48505d20004179801f001e0ce470784791b6a03d4146859b0b32160c19d8e1f0f02158400b833f0c260dc41e18a2f0d9611dc25e8e5d0b5e1a341978831110e491c6f18d5303760672197c3391c1e00046e88035027a1e042b38559065e20ac3f4886f2296055c30b83e103ca1954728468d8b5e0a5c153871b1bc6227c419888688ef1e0c0008dd10ac215ac39f820d057a378c0d188ec8787)))) (q (q (ReplayFast.packedGroup 6 0x13c1cc8d5300db00f4815404f81aa014c2e385b90412378c027806d1aa5082672e8e4b0e9e378c25f850f05de0bcc2898dc9096e0aec245829b18a6044c156876c80a712fc06a8e5d0002374428785130672392c2bd8053248621e434282091b9212dc83690011bc5082606a8e5d0672392c0008dd10af6014c921887b0fd201b46a9802710ce013c6f181430a9a164c2ac404f8002374472e8e4b0af6490c43d87e9004e055413188790d0a168c25f8df5009e045c8698db5052e3e0c3b682c680db01b4861405381aa397419c8e4b0e9e168c25f8df50a1e144c1cc83931aa638cc03190e706a20a541b68e571ca2365425b9487041221e46f18685042a014c0be43398f0e1e142c6904f1fcd03562e180d521d6354a06ac8ab1b9237d406a81151c810b267f08de2855b3e0c6da42a58f0a1e0c9e94253801e050c3c3878507020dd47258e0f0b7616342b84153800237441bd838106ea38cc7258e0f21020d446bd81531ca108ae2de87850f063eac3a3848506be0e040438e4a838b06840008dd1035e068c6a9945d1bc506de7078e510002374417a851505d214246bd8207082207bc58b41ad8f561cf20d4c2f105ce0a2a041c4d7098e2ab200fc01f01063ab41f38eaa81070fac1f68f3c803f3d5475883e91e85007629b877d08ae146c2a0885f1efa21443d287a1092a0b6c0d6400f801e06a200bc3190a6650d2007c4d7036e007419d833f001e20644e28017137a147c2b0920710c625c43e2801f0d861d4c37f87090592267200fc1b7003a003c00b89bd0a3e20642b088611efe007c4c7875f10c61f144e2920712e21d2419d833f282e4cd4369899d0dfe3dac29e88dd0979007e2a7874b2331005e0db800f1032271429980170a8a152428e842d0836263a00bc1b70b360c44295800f1032271400e885f10c2218c7be883b0f8a14f48c6899d12e21c249e887531262265c361825326221e6c481898f0c22028c8da400f926e06dc4d684490a9221847bf885f1efa007400f8017001e271429991c3231a24c44b881c5137a147c02a88271206256ca038f9101064f3c46c41c590c61f142cd92050a7a1b0ca20899c836f06dc0e2822b0b0620a2115c1b7126e23ba0e2c1b70a560c442cd852d038a21ac412822b0dc623ba115c01f0b0608e4122823f12a223c449294070d2211140ac82f912d107162a285490a3a10b42c08583083627b20dbc01d1e8e3ccc0e283110b361e04299885f1efa471c37f8319236e46343ce8749036e08fc1258239048a08ac152865d0d2e276c46a42a584aa3e4419088cf05ee060c15e8fde845714f449d41c590be3df43ce801f119608fc11c8245123a245c4a641b78632007c42f886b1efa20948c6832d047e08e412282f911f224a44a9940711a5007600b800f06720e244da822b138a14cc00e89bd0a3e158442f88611efa3dfc3af81b70a120ab4294898f238a21744ad8903038a13940428989054a01ec2268e84838b27144ce919312e23e444b041b7871226d4115801d137a147c2b088611efe217c7be89c5067a0ce42b589ad036e26748c98971038a3e5c4cb91a31262094c481877f23ae18444c791f508961ea44c442538646007c0ec87e2838b0e244da856b135a08ac00e89bd0a3e15844308f7f1076143c0e2850f0a3e094c48141c59f2e0c342a7898f038a105c04d8611236a265a2b5c22b003a26f428f856110be3df44e285331d0e470c48189310ad606de0db853d1f2d06de720861d036d15ae34489c5003e005c007899d232625c4a03808311b201e449f8e92803b08ac4e28533003a26b4224854910be3df42b5893f0f4d15ae4d6822b138a14cc224854910be3df48e18931003e15ac124824311b2501c4814389871223ac476822b003a23be1258a2c91d70e2447588ed926e28ca475c22b105320a451b45618ac21512414c01f049608e4122823f145a25444788925280e153c4c189ed0b32110ca0747d98896139a1c4c8ed071208fc3ec8f4712391f6600e8911089220a47be8908803b0c449c0801c871323b418c824b047209141c487d910d6209447590fb129923ae4358825063223ac87d88ee91d7007ca03853310be3df48e386ff10d6209418c88eb21f625fa475c3190676005c007833f232616641968a0f14520be42f9853d12ca12cc16192b509ca0212453c8250b310e2618c83891e42217c7be801f20b2166c475940712f6464c29e8a088fb34aac2a488a70fb1245ea0388ee871314cc82c89450892152442f8f7d07121e9a476c97d145e0c444e982f905f6258c48b824b04720914513894711da276e0ac869093a7146c23b497d803e147c955886b0472091411f8825128e23b448b8599280e25f24e8c4490a91273630891d893970c6487d490992224c7c48449a58e5a22624b0c997234624c249fc9ad138a196c4cb48a7885a229a49bc01f203d241629991c291fb1124474c31f1e09238e26a920688df14cc23748d185624632465ca37231a25fa464c4d70a9122c636993949153147c9ca45d78bae06c40d18f128ecf402c8f04697924a245c8c688fc8cbb28b4513918d12f5158629985608b1f3abc74580c31da515be1e88567863e19ac05d8f928ab307ac7284253a72a1b0c12944198f861e4220bc2f511a10e2632e865b126d0cbe291845701de473a00fc01f0351) (ReplayFast.packedGroup 6 0x516c106405f806a1fa436f815480a316d43c38783037a071c6f18d530b66016c44388350fee05f410580cf0cfe1a94719404f8092392c01f8e1f1bea2a440de81c71bc6354c2d9805b110e20d43fb817d0b5a395c067823b1c661a9465b4049807e387c1998df50002374409e850f0f06144c2bd80491c820e040288e5700be397425984870e9e32f465c804f15220d6c160865b0cc24ecc619405f9bea00046e8805f034e06cc6f1882f1aa5017e0288e57007e387c0248e411bea017c1068de3007e387c0288e57009239041c080011ba215ec924405f870216940008dd10af61d243ae85d51cb621ec43c87e9205e495424490bd1b6a37246ca80d7055601943f8810f1bc6121441792471aa5014601f8e1f009239041c085a51bea00046e887850a1e1e0c28980511bc6170402f88a3055220bc3ae87471aa6396c24281b3248e420c43b405f801e1e143c3803f1c3e012472080511bc6411c1c085cb1bea143c3c085131cba12cc243874f197632e43b686ef0d86165c5f68e0f08da11cc8d08db504a2071461982c1152101461c080011ba215ec0d3805b00a2397492190832115014602d80011ba2069c1c085a50af616f4a4b8749208205fc43c8297205e08aa024c03f1c3e16940008dd10af6172c6fa87850f06013c0248763041a378c0288d5300be0ddc1be8e0f1c6641ec1a88e5b1ca21a640f5806d1f560a5c83387f30d0a1fa443c81510db21742036c0011ba239440f582f505d208046f182ef1cae0894355821115a9017e6fa80490ec608346f1804f000237442bd803f1c3e525c2de92491cad01466fa80490ec608346f1804f007e387c2d280011ba2009c1c294970aa616f472b8051227a491a028c0011ba21e1c3c0883110661fa443f886700de0794344868b0c9e3942024c04f007e387c2d280011ba239740248d53004e0e140288dc910d220c441987e910fe219c121806e80a300fc70f80491aa60e140008dd1004e397402785a50af6172c199813d0f021e0c02f8de300a241a43a4888901120a5c0369067208a39443f987f70e121c0c3f48551199a185c4334051870a01442d288790d0a40bc889924720c6121405d90951b29022601f8e1f070a00046e880270b4a15ec3c1808902d21c3c06a9247206240b20b4d0450e1230ea06ac1e50b9622243a483850002374401385a50af60ccc09e87810e1e1c14923883110661fa4437887f02aa185c03782631ca21a247ed40898f021e0c666870b187101b63c287810b221bca02fc03f1c3e37d4153800f070a16940008dd10af6172c3c2805f20d201bc44486930d32395c93e8e5080bf0e140008dd1019635ec01385a510f621e43f4902f10ce491c0f281eb090a033c728880d262a100c71940499cba013c6fa8089009206ec0454049807e387c6f1805b00be37d402780011ba215ec3c382f505d201b444e8e5701aa383c0248e33215635ec0ff81b71f7e44e435183e10fce023482840d580be00046e8857b0b9641ec72d888924d61fc443d80d70fd20ce46da406d807e387c1bb806d1c1d022672e803f1c3e00046e882f505d2143c17782f30a26372425e84930112378c15d887105360ddc1be8e0f1c660d441008e5103d62be2044c03f1c3e37d40dd8061152202241bb803d1c1d013e00081b11ba100fe0008dd1007e013c72581a70591013e01f81c51b6a06846fa85b920e6396c02784791c1d013e6da8e5b0bfa11d4720403f9bea00fc720804f01aa392c2dc83ab211a17f46e48db5038e04446a940d5809e00fc72080d51cba37d40008dd10b9615ec2d18209055a36d419c87e910f605a471983971aa641ec444869d0ba105a66fa803f1c82013c0008dd10af60ab46da83390fd221ec3f5888501aa39740b48e5706760ffc0f78d7a8677168c0008dd10af6172c3c38781249622242e894870d1243d472841ef800237442bd83e107fa39440f78604855b013c01f8e4122b6154c1568d7b052a03146ca42ad809e1eec10483ff1c660e5c6a98063215508260008dd10af6013c01f8e4101aa39746fa85150a1208241568dc906760ce46da915b0b261eec092840e86771f9c3f4868510f641b49358de31cb6050c2cb854c867300046e880310f0a1e040aa925504c6396c3b49064855b00fc720804f01aa39746fa80011ba24da4254855321aa456c72d8db524d63fcc92a4209855a354c1048dc927b6013c01f8e4122b6154c3dd829507fe36540618d7a841300fc1b48e40809f00fc72080d51cba383c104804f1aa60ce419d8e4b067a0da46e4433d8b4600046e88587006a04446da84ef0e92175443d882b0fd20d2493280a3024a35ea19dc3a71d790ce60278d53019e38ca027c209009e0ab472540498002374402490ab1af50ab603180011ba243a48558e5721ae35ea104ce0f01aa39740008dd10412392c1c88d5300c642ac6bd90eb0b8e378c89c87e7018a1a146ca906d02623722104c03f1c82014e3dc8df4809f16e4707803f1c8237d403181c7218a41dc6da84791cb500fe06a8e5d0a1e0bbc1798513097e013c707803f1b9212dc24590011bc60aec14d8c33071a0e3c72583af1aa500fe02780d51cba00fc8a68e4a807f00046e88e0f1bea1e143c085a30e9e0e3423884732046396c6da887b0506035c821803f0f1a06da027c0d500a6171c2dc8e4b0412)) (q (ReplayFast.packedGroup 6 0xb9c30742e385c60bb47e585070c1d0df639a837c883710c48d944198cee1ed220bc5b9219d104e0c18ffa8807398c72f8e6901963a621ffcef11dba044473e41b7845206dc11143eb84524fdc12943838c964b621c0c77b0a461f4a134c1e1280504ae6258c57087230ac298812b04d22dbc19383ff10be21ac1c08f7d104a317c18c87a70cb24f8c5ea83090a360fac62e87810a5604bc1c1823f15f90fae62b83ff1856146c4308f7f04d20fac5b743ff9896315c1fec43911910e064308f7f04d22dbc6158c570702317428f83eb843a18441f543eda6de3e521f5c12b185608fc57e830d1f410e064bc8ed884d308e4615412b98960494095812d0136315c6158439119221843ff883b04722dbc193823f048a2bf453b843b03b231041c08859082e080417b814902b2093c5ea82f904d211e413343e987a210cc3ea883d0f8e03441f8842300e60d041ab83ca87cf148498d43afa38a3f148f043ab8b16201a1d3c4cb0a890e66297836a872f118c08184b687270064009800e871f1cd43978088871b14cc28d87c323890e2686c847e8703315c62586110a3a14c4217854710c220ec8da80a315fa0e041c2c23916dd0e0604d86110a62151c4308f7f043a3174188812f0f02191c1c0832707070764298854710d6209417b935f17aa479c978944318bd0e060ec83110f0225e432c92ff18be0ca4153837f85ee1aec3cb437d8a761eb20fcc1f503f20bda1bdc7970a061ec47d181bc86ef019c8b841a78aba0afc12a855f0aa6069a1bac30f249a230c7e5863501110dce2de8fcb0c0e03521b6c0691fd10dae28d854486d30bf495c42f388ae14bc24b42e985e61e04174800105161bea1adc7431d1a1cf2021c04323160d542cb879a8127182404983de801f003c8fe4351801e4f3219fc00f233d0cf60078e808677003c9bb4339801e3c9a177c00f217d0b8600790ca8593003c9b242b9801e4f9a156c00f10010aae00793e8854f003c97642a5801e40a2129c00f25b508ae0079340841b003c8814209801e4d4a0f7c00f2509071e00793a2838b003c96f41bf801e46c20dec00f0e4506de00792448367003c8e441a7801e4b120d2c00f252905fe00792cc82fb003c3954169801e489a0aac00f245d054e007921e82a3003c91b413f801e487209ec00f20a5035e007904681ab003c8094089801e15c2010c00f004101be7f3855d07bd01b629d87250f59019615f8ffa80bf147c299841880b7148c8e740538b7606fc9534051800206c40d58dca809f06c40d18dd88093000402780491b9d013e0f581e91ae501260f68d5c807f1f34a478b8a807b013c01f8e41038a36d401e84731c1d00fe02480531c9500f602781a10092392c6fa80011ba200f42fe85bb0346378a01ec00f007e387c0248e4b009e06846fa858d21a239740e28db5000237443c387850a1e144c72084b3090e01444e385710b76378c0d28d53007a0ae40898dc880a339040248e4b0b1a00fc70f83831aa600f41a9404f8092392c01f8e1f1bea143c289804f00a21d843b580890966390406b838306ea354c70781c7007a0ae2028c04f0092392c01f8e1f1bea143c3c1851300a2017c02d8e410706354c0e390a11586137425984cd1a1d016e6fa803f1c3e01247258065037a378c2d9805a80cb01247258df5007e387c027805f0b1a143c3c1851321a239740328dc9097a124c559405f8002374417a82e90f06383ca40837306ea071c7198e410bfe080472881eb1499014602780491c9600fc70f8df50a1e144c02f85b7041a0a940288de3055616cc25a805b0279017e02780491c9600fc70f8df50a1e144c72e85af00be01b425984bd1bc6016c06a8065a1c2354c1bf8e3321024a0a02dc03f1c3e016c02780491c9637d40008dd10f06071c6a99481004e0dfc2c6908d1c6622046da8d7b03d201943f3868502fa16b41058e570d4a1a0a032c0011ba21e143c09255029e396c131813e80bf3974032804f0092392c01f8e1f1bea01bc06b805e827b17f406a40d79b92397417782f30706094c6a98de30576071c14d8a7280df019402780491c9600fc70f8df5200a378c0378ab10e16419c3f987e909d639041c181531aa503561b5948080df0124725803f1c3e37d40e38d530706017a032c0491c9600fc70f848500a23974243805f89d63902028c7850f0616dc39e404f8092392c01f8e1f1bea1e0c0278485011201446f181bd05c22a64a4a8a9480a3003c6fa803f1c3e0124725804f01121e1c3c2878300a2395c2da805f00ca15c403789d481131d843b58e5d090e3902037c4850f0a1e0c39e9495139d01962da80011ba21e1c2c685890bd6383c2098e5080bf003c0248e4b00a2395c2da804f090a00fc70f8df5000237443c387850f021e0c46d8a97153241cc2b88e5b0ae61634707805f0fe6419c14b87190e8e3972028c0510cb205dc17a82ef044a1f2a028c00f0cb205dc0248e4b007e387c3c382f50f0a0bbc3c182250422405c4998b930cb64f645c7404f8092392c01f8e1f1bea013c0288e570b56019441a87f700da44946f1406d8a1e144c80284bd096a1d8c1064065910e0d7c6f18059200a3722028c00f009e0124725803f1c3e37d40008dd10f0e1e1428787810a2616d402888db152e41cc2b88e5b0ae61634707805f1062221c6f19005097a) (q (ReplayFast.packedGroup 6 0x4bc40598659085627f21fac331066e0cd429583110ebe14bc28d8a110ec211f423d80e50d8604bc2c0809b0c22270c1b5886110760fd44f58f9f047e248a3b0c84920691d7e5088a208e9f03bc3a746a786620cdc353474f8db2120236ec53906660cd436e474b86620cdc8e286df20791cae2aa83de8e4b1b0c2c0470586321c12391c2d123211c8612a93608e0b46e442286f48e07206c19646f58a720ccc19a865b28591b8e2a580888dbb4c7c32d91a88d770cc419b86d30a4640f494645018a461402353c6d30a4611ea280c331066e0cd43bd86d3232a1402240c48109e6120a20ac125100603d20d5c41503551a86545823517091a760f981428d2f067c28d8a511502181c54646918a620052345c253027519fe2708c868cbb095415e938914ea008232ac25523820a4c15e91668c9f10ec1ef456783b20b9412d82011f42010401044f58c0e13d42b3464d83b206949bc93f889f34f749cb405b89ae471402d88b709f2187641f84dc8c132ad460786df1a3d05162f181591ef205148cd81dd0dce0222303c31f087219ac44d46058a3a11ba2ffc0ff24c517f60cf8bee89c73c7414d8ef8801b0034271404f801a013a1c7c00d071d0dce006837286eb00341ba41a7801a069a1a8c00d06a10cf6006833c8bf300349804339801a0ce2164c00d059116c600694908573003415c42ad801a0ab213dc00d04f50a9e00682a6854b00341524253801a094a0f7c00d03dd051e0068146838b00340e2456b801a4d6a0dec00d037906ce00681b2834b00340d2417f801a05fa0bec00d02f905a6006816882ab00340aa4153801a054a0a8c00d02a104fe006813e81ab003406a4089801a0222010c00d00410e460fc81708423015c2d841c787a2071a006c391001a08421c8c56b001b0794006438b9e920e2c7ad83911d15175628f81808b8f112474345b98a3e46b48e245b3860e3a322d6c15d2561169685c91768b47059419d44e3817e02f401082b909c5066e2f9803b83a200ec0e54141828200840ef813d225a066a069c0d321b621a22bdc25b23d9158643d8560804f009c2bd87e710f240b412185d28b231c8412e82b48b0b147c36a88a1104d160618887948ae30a0489b456d8016001c087446d863214e43d3846d118d15a619082f104ba06da13dc2bf04f50ba63c282e885e7130417941f9800207e22b0c5a1290d156e3508c0c872f14f41cb4419865210621c9c00b072514b615f85f889e3161ca2f443f84ca1612028c2ed00a1024e1fd8092886b18dc9734429875243a2152c0a905490d3e38593b2869b0c3421442ab86124d0a13dc3210555083e1a6834e84130bac97d41fd85f248aa0e3c5350869051e15f81c6828b16249b14143800209ea028c2f50411013e29d838f0f61006e0ec939c802b507c2a2400d8ae2003418692c6801b013c2b8800d00360c4c02886110c82190c11c894b002a24d200dc01b00a308e42c0894280631e04a38401b8c221904321801b047224d200dc145028e006c18682f680371e0c2b082391296005617e85252465003602785710ad2156c0068015125e15b40fe8591137202bc4c6864d046a235c21f80850bea01447d187831382049400d866b1325006e0a18de3125e08d400a81410036083c6e88d951c9636d472b94770af600c470f84f12059014609b852d062624bc2928143138226842218051113515b62b881450282158e18681fe887f050c0a081cd0bea1a9c4c2807b087e3a2a027c571041615a42b1855b028605142b681470282164418692c703fe02bc3268689064e0894111820d0d4200f46e8804f1c96378c1b8857b02623fbc02b8dc88b370ca417b4597861e1a422c8c7810ae20c3c7d183270b2216044d482391285164682c85708b07030c7454581849608ec4974571842215ae4668245047a24022b0c319062e253a2acc6a3044d154636e86cd0aa1153e191930a88270af4209454d85fa4b8c3c744c58a461b4c262941889933f1426445418d360b5ca23450d8a3e4eaa268c4d10e1e1d4a254c4d506d511ce7bf91ee888b147c2a24211895208442398901088a143490289b88a1b0b0c4ab82c128c625b2245c76322dd1116161855b0ada1bec22283270a1911ce2548211058611cc2a6855b0ada1bea239c4a904220b0c160920508e6122c18a823f0d36246226ec4d706d5122e11f88fa842308443c0848b06163e8c2a084dc84231374108823f122a23ec1b489188a9b11142a0c32711e914b63c1832b1f451376254848b042225b44d089b1028e050427083090a5a1374149452d828a146c90389c10f060cac13844dd9362156c2b686f3088a146c19592071381122e10882c70951084625482bd09ba0c8c480895705fe26c42ad856d088a26e437a86d50422122c286c231125d122e22289b91362050494f89c113421384245805e89bb12a415e832309b913ae21c88de89bb050c0a288f5042208fc11288f70cb219dc48382f91242133629c93ea89534674a1d800d002a02142fa8210890f14ac32a4211890e26a4121890080a3084c1088ec2809f050c0a08051009e3732245c1eb1e2106ae77f81ab1e1107a678181e91d4d12263268206890f08fc125890e88eb0c6434d4473847e23da238c8b908db20949f144458f020c447d1443180f651ea171c62d05c61ecc281850d1f96) (ReplayFast.packedGroup 6 0x39e2090c5310b8e323c090929f1929137e909830904aa0afc8e0890d07260b240f3c25326050486023851f0a62171c64783030baa21847bf878f0d861e4431186170c22218c3f087ff10be3df491d8c75087226643bd823d03d6079c54187ad17c2209c3668c910be61f2c613831d07c6094432c86671026099c35688550242048c075844b000a31a407d84df1e551f2e16081830336003498182b928351eb628f87ad057a0b0c613918f19211eb6909839304a64c0c32e800f184e1eb499647c3a56a4c9415e888e8f732df411a8a830476323c640874b16161d8464a85d510be3f3c05d84390a62135c2dc8be102b21dfc63a92d328711dfe057938e85c3324c170824b1a250b8664982e11a2e08e494f8bb285c31ee45d9877f064e0c6411f8b3903b2006c66f851d0c0a4bfc4358659104a3ecc11493e300ce02f460482c91cda0b8419d85131cf2094a3dcc76119ed1ece41c884523451ec621c8443199d1eb632c83e286b74c841ad46f588721bd23d5c30121c91ea62a3853319f11dfe21c8cf68ec310e427a475f842603423a6d3e315c91d2e11f910e8e0b3cbc741911d1e511b7636e8bb08deb112467a46dd904e2d6235dc1b30acd1a9e32382a6821f0764a0391790cb202cc20d40dd81ba043a254d1991f8a12a2087c06b021d170e217866b25fd10de21b865b25fd162e80a89ca8b1310dc7434471a31e3dd49d6438383b20e0a1b7c5c31fae0dbc03490a8837b1e048e9929306161bb428285030c7218b41bd81bd05d61b043d6867302a510ae394871f01110fee0ef82b88777023484d43a388c24d2a171c66f05c50cc639c841880db1d343c74047808e01b419884db142d0e7e04d836b81ca121a198c06d1346011c2638a0506d6286c5088a2109b22724198842a86d701b40cf854112bd0cde29e816902750cce238821c86630cc419986cf02aa010c1b08f3a8157029c0558020866b162c2c485808543060480a859880db135c023c3a300da011c150877d0a3e0dac2998331066e0ccc19a91070a8a21844328849106e1a9c1dd89b31a36261c2728dfd1c260e7c3bf8e208777147c35d436b8a66147c3a5899a85430e8c1b58a0d008e01b415089dd07761b3c50343bb8a66274442f8fcf13de196c3d4436b80da011c29983bb13760dac4f3851d0e950dae299836b01ca10ec11f891a877701b402383bb01ca14cc1b542a188860a821ddc06d008e0eec1fd89ab0892152442f8fcf0dea26521fdc04700da0fec36e44078a2e024c8ec43fb890e14ac3c085330efa0cc419b83350a361514883886110920fec2c086c308f50fee1988333080e0fec6fe849d1bed1b761dd806d008e1c1428e89e10dba27621ddc06d0776011a382c06d008e1aee299874a877714cc367851b00861c121b5c331066e146c1dd836a808f011c036449783160222036c3a300da125c35d875f14351aee28d86ba86fb19cc1be46bb874601b424b86bb13761d2c29889fc8d771aec50889c28d771d2c2988a111401125e24b8a0b0d76266a280c3150029125e3b0849713661a9c42588b323320b4c28085311329125e3b086bb092e14c44fc47619442285c29d89a305fa067c4af86d50ec24eb411c8975127a092c39c841914251d8650b881f0f8a11069b7875280db0e8c036844110fa266a220c87d0496281c94f8239127101b61d1806d146a28844e184970a622802159c463020603c4780406d80da0cc419b91d9240a1b0c5088a2113d6146c31f847b1456212443089d114410a8628e8331066e0cd415083ef0c221604361847b21b21522150c83b056501b603691d9240a18443618a1107c21d841988337066a2884515847b08820a84426406d87c20cc419b833523b248140aa861100861d84361847b109a20f41f787ab140a01b451047ab885a10f421789ef00da275c272921680db19cc03647a986660cd421b84208f1b14c421147618a3614844ef442b8856284a24bc51f05fa125a36ec4370db9132628f84c9104d1d2e2a2886b104a0cdc19a874b220e0b6c169832c8e970b7416a832c8e0b0cc419b83351c1a382c88344bb8d863e7a24bc337066a005416d82dd220d0fd633b940687470fd41d18047808e286c0cf89a308ea257a023c331033e268c4af831905f203bc196881d10921204361920480870c442958043090e011c93a83550b26160224ac7690f2d10ae38289f287470fd429b848506620ccc28d842b074637f46fb84e7075a125c69f43a387ea10ac28d8537090a0ccc1d184e71c26125424b8d4487470fd4215851b0a6e0ccc1d184978a8a0cc419b833310be21844288849092e044423e43a38746384c1dc8d4287470e841d18d44892b018c9a284ba8857146c29b877d066e0cd488343f587ea10ac24a8a210a5e148c19b83330e961d841cc89670dfe217c43088511092125c35380f701fe28c44c08323057e451a3bfc43913291d8619b83331a323f1c1cc44958a461d2c3bd8337066a12543b0895912be0bf4297836b220e21ac16d92e08ec3067c297836b066e0ccc19a885f10d621443ed8825092e0b6c16980f701fe0cb4296896e892b1d84297849506d51d864d186bb142d1256291877b066e0cd442f886110d61f6c424882505b60b4c353832d136510ae19b8333066a286c51a852f06d6217c7e78851092e125407b86ff2152)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x76418c88c7119e10e42218cd70d362fc2467c1d9064e14cc29e92ff0a8e196442f8fd9280e3df409882c726621bfc1f58463072e12f427783a51e51231e1868bb68e570764193853d0f0214ac90288c70062459412f801908c61be43958516919b091455548cb990e4634612414d814a0532463c30d03b20c843df920523b2191c37c48c1a38a322226ac6050a8a135466a48b986ae12f245bcc030d36341a459cc251f222dea237c51b170a2d4c2378b78915731f48e28bdc86bb0be41ae48a38aba1cfa43bc51b10ee13849038c45189a170c5b948a1884a0094437489d97ce48245e543af858e2f9c32b83ae911b329428d9207185d1a4628d888d09ae1a42446c23917911a469df82fd04721a445d648898a360c6429984d709ba18a48dd886110d616a47bf882504722d845aa82fd0f1e1e442cc86db0d9618544958468910f146c17c83190a66221626b8014910307640ff460798e6181c5bc416d8a6605b243fc439088631ca43ccc0116c2170c5fb4877978a1d84681486f8872110c66a486796be1d845ff446fa38a3f142374857a662231441f846f03022a6a42ac67721b91ece540883914a11d9e5ee8b530f662f7a1d7c3af10aa2faa1d7c5330ece308c5e58c2f08860eba3b3c53310aa46343b38bdc90ab1b6479a429f918205dc14f484d9dd20444747484b834a0892422c013000e03d241ec1111dbd20c60ec841501b200c2417c3f7089d20a680493048fd70b249af81db00611f3626b84db1a151abe0d286ae8f631c1c30c474d8db21d5a3a5c0e900091bd6233887881bb0374111465f8cbe323437a812120b208fc599464d861e190436388c30dca193232fc1210cbe1b3c37a465f90521f3432f81210f621d343a5882e8e9b0c6429993a70a36151c4358825047e1d323a5c31910be21ac7be882526621bfc3a5823f048a1fac52193e30642104c572482f8c0a15242708cdc8f9b20a432f812114221f3232fc6f502421b3c4148b0b0cbe32540908c7501461814430883b190220ae4e691b490531bd482c812090330694a03414d815200820a5c14b029a1fca3f1c0ef08fd1bd637a87e2902b03bc08d47cb83be243400747b78db203bc89f46f58dea32341258d088deb1edc3e5865f1032092c68a831903b204841c186f519b6147430292ff10be21ac32c8f7d104a501c99893e3102a301c3768e6d02b23e6c1618393261a06fa40ccc8f0cbe325490d87b70f9604841c18c750c0a217c7be8fcf18ea2064613810f19012066a008c80902f191c31a80888f5f0af40ac82550f5e3dea402c2c10dda4b0a401c2bd02b2095474687af835229d49e281db01e2008238ec6d901de201232fca110241106e29880bb0cbe106a194d2af0cee0ca42f9927b0f5e1c740d948018642478a3f1c8010fc51d2e3a58802902b34546888c508f971f2c5418249191d201e2be87b890072b4411c8b0a900308fc1218c8e8fc71f8c58547b790021edc5be4801847208ec647476788861d9a3fbc55721d91ee63dc906e8fe700142d947f18a3e151c7e291d68fd72cdc3858af88fd317cc3b747e384962cd236ec88d0db91f3611f8b3a8f97092c1228aae8f7f1e147fe471b861a02bc21d82f72096081a234c71b10ae11a23dcc8850db91ede1258bae81a707148b74047808e034a2a8c0470aa10d3e023834e8c33011c30c47a9808e1efa36ec047102916ce02388548ad7011c4374469808e205a233c0470f6d0016023800488b7076c15c40ad864e190c18381d912e644ac99088bf015a06949a683ea87e311a41f8434186821202170c0cd1d3504860908d0d191a067c2a08c0482430b84090845b08ce10e4221856b199e006c11f8b268ad710e411c8ba288cf08fc17e8467048a15ac59385d510d6209494f9433167515ae193851f061a1eb40ec929f0b6621844358f7f104a08742cc856b0c220c647d088bf1566315405482f722f2096c12945b383021ea22b5c51f0b324f8c6058bd114ca51d497f44678ad6119c11c8ba3176a162c2ea456b84722b42233c51f047209145d18a550baa21844358f7f104a143410e85990d8618445b584f925aa1b7222dc121047e0b84090851f08b6092c67a8b350baa21844358f7f104a08742cc86110256119c68a831927c6301c45f8f9088cf166409581d90b664714603445b849608e45d7412182420b821f7c0470d6a1b6c369881710aa215c002871b08b64e82090cc810a6210e43dc832702422c2c18681d90baa217c4308f7d0ffe20ec7bf87cb191e1f3464a878305ee093c1f78be106023f54872861118ea02bc21d87c1040d0fbe298851f0ef6119c63a861b21ca0f443c583ef05a611a43ed4467864e1e0c9a681d9061a4c842d982f70a7e02bc21d85292426412c2338253040e0f6c1ec90a90c920bbc035856a8f9b076418685312372500416782d7184e3f54872861118ea02bc21d820701ca05240008f9104ce2f823e5c1211616175443287d510c23dfc3ff885f1f9e3df40ec830d064e082c21c85311332147c344801b18ea0f443d68be106021e443c786110c2a18847d08201117e026c0a482f7049e1f2c94f85af19291f2e02386cd0602154442a87fb049a011c03c80d104ce02dc05c80eb01ce00122d7c6670f4216bc21047ad83b20c341938973264239b40d2822907d603c49a682570a26) (ReplayFast.packedGroup 6 0x235c202800b04c222bc46ec461096d101629e8327027602fc05e81d9061a00842318397096a1ca404392711fce03640978405079a4fec0ff81b91f65235e0ec830d03f207fa35ac02507ee1ad446048c7861a21ce7d08691284248c41d788728d6b042c084813302621a440df81d90d6923065f58ca900b703bc02d469b889210e468043f78d360fdc295830d20b21254272844f0fea3ca21fbc52b004a1a5422784d707ee110c7ac41159eb23bdc08a8e8a886b14ac3c0830d0062081c130863508c246021fbcc7f0717092c6764025804a10ec057830d25120fdc1c58435026e0ebc0ec84af0d830364267c02905ed12be0ec88c0886b195c057853d02760bac17683130a36133c37f86c1095e12fc27791bb0cb210d44608463097a0e941b083a111ae1032460c43b061a1052257d421072e0b1c21d80af01ea00e499f438b87ee009421d80af0a5214f418684af09ca00f4460838b026e0ebc0ec82f701b20dd21c5c4e5097e14f409d8313064e146c73b91bb0dfe0e2c25e48c18a22118c7fc937b0816190c228438b908a42ec7f38fed0aa6456c9458451071600fa257c3f7004a10ec94480af0a7a230409b83af03b20dd421d8845015e14f4186846301b248c417b84af0002081a1d7c84528ca0eba460c43b108a14f4a10813b05da4b64257c6490c6e10ac25b84b908c21bec46343f7804a10ec057810b020604c407a8039118214f40129289021604c421d810301ea3fe402283f709ca12bc46dc77f08a112be21d80f5007202bc20143f78876011401c80af118202bc294830d07ee1bfc25884af0e3e1ca41ca886701121924a2d8207079607647dd88d98a36133e26b8e7687ef02bc29483f7096642c455b937b0816190c324863708a2133c04443f78876211429484ad10ce231c1fb8fe70abe154c37d43f7815e14a41b083f708221ae446bc64901110fde057820307ee100a463c7710eda50f416248c1858e4cfa433d22908691e86084813102d204f4844472b86c20222372c4470872110c6554469889a0ffa012c51b004906fe0848103027a193a0b9c0a902d100960b980250e921214234832703b206fc08581090262193c35ac5a927c1193e081830d02d203d4052812f0a0e02620dfc485004a1d240b98469064e0f3c42f8f7d0a7a04ec0df800b01520dd60ec830d082a3e840ff812f03f214141ba872d115d0dd625e8375096d16a60ec88c688d30f3c4308f7f10be3df4299846f110e0c64998886710f21e9c2d4829705fa1e4428682390afa180c35a892708d106fe09b853304a606fc0ec84d50dfe1cb439493ff0f411356231853d072e12f41bac4e506e906fe09b830d03b2094ca268463017e02cc29e800d037e113c26a887f1dee38cc17b80d91dce193c1ba84e502263d62327c4bd096a13943b1808507fd1356231853d069a4cc41ba86ff11810f3e29984dc86eb3f848b68fb2869b12f446b84b4837f076429985f3254206cc2d681a501121ab4307842d089a0f3c2a384e510be12dc25a8f7d1f9e1bfc1ab93310f4a108c18e8c2482e74164227837511b60dd429e830d02760bb40b9800b015210542434173869a160432386350a7a0dd409d82eb004a10ac360808920b206fc1769421058a113c2958781061a05cc0ff81250126145c231838d06ca12e4272808b0fea0ffa1a6c02520b206fc29e837502760c9c176844f008614ac3c0830d0dca1bac9fc834d0c6a02a4049842b0112145c231838d06ca12e425f84e50eca022c32784d486eb00949028131026e0c341ba8009000e02a40608831090d0dd682c852b0f0247641ba86350e52160c3419465071a01a403384b90eca17222c1c53d017a1cac12941bf804a236482c844f037e236c43f816d10be3df482c85330a7a04ec18983270f4a1a0c37f852b0f0247641ba8ed30c6a178c2bd858311a60e322c1c0a9111a160c75748d9837e416422788d911b7040c084838d0152223420148d9a0b2113c021852b0a7a04ec193868306ea1ca42f1857b0c9e22341c68085118313941cb488d81521d9e01c84868c9f0c641c5864f06c21fd401f92fe8c9f12e41e484bf007e46ea2bdc365031a17221c6c0f50042029424341bf826e06fca3291d9071a101e42283afa1c603d21c6c6350a561e0429e8487014a193c93f81f70182145c018806700ba118413082c1039106fe09b852b0f0214f418681d91062231c243825308c6101a012c0250d360e341d794210646042c0b6885f1efa135c299830d10fe13540ec80bf0f7e22348018767024a02a42bd81be911b0b34a0682b68ecf07640c881ff1f42445c0d9844f28a10ebe0b688611efe217c7be838d06465084085853310fe2364237438d89ae0ebc1c6888c88df11bc3b387611181236618681d9118e094ca2688890dfe1e8432c94071d723eca444c4630a7a0e5c25e84ef074a0eb47198e8b1dee0bdc08880d91dcd13560b688630fc2217c7e786070ece1ecc0779304804b135434d802490cf221c44484e1240e3d1c5eb46c188c21b02012c88710f2009443348d7897e1bfc31448d58c82056a34dd20522ae14ac3c0853d0d36234e00c872b88c6460234dd2050a5614f48ec86470c6a1be435c83df0126002407a848682b702a40ad820289ab14cc395869b119e208c41f818109a9233e18c8245065a0be417e8a6a8d37)) (q (ReplayFast.packedGroup 6 0x152443088490a360bc417a81dd03b604f41ef80670a2e115424f82bb079a1a446538ca906ab1b4c23f415786aa055c2a985550d0e3d7a156c3cd0559055e1b88355076e0e841dc85731eb63d3474581570b4240c492340cd826e04a4066843f095f1a54227443f80ba515a089c53d0096009415980f30d16007c186942102760bb408983cd0d2207fc6538c8b19522e1c14486d301763b5a20fc44907fb10e42218cd2839f14f40258025056603cc00f830d07fa04dc0e7840507ee113c226841f087e12d428984610266114e178813d00ba0f2c2ee85e9067d10fe079830d00d20d8409e9321010e06cc103441f889e0d548ac863d0405101621c844310fe05ec26b8f4719ad073e3c08043240a033413c87ef0dd21bc4141806900ba019c19f84b90b6e0f2c0e78e71230a11343728f2487fb14f40258025056603cc345801f2842044c107c3cd07f9044e29e804b02760bb401282b3061a48143f781fe803f009400f811309ca083c138c44d0dca3b9c22686e51e7e3ca43b484791ec100fe341803f1ebd083e1869215041d044e186801f025e1424282802500964e9c29e9231096a12dc37f827101660d5c1ee820b0f5a113c202817b1eb23b9c0898ef6880b0f3c46c885f06320c747be88b31f4e30aa1eec51b06f21a440bd8c7f191606041e888410f190de60e088d8855b05ec79442718a7a0c340978505096e1bfc28382b302760bac1768313013209c446c817284e30c340b293c50eba0a4a00fc02500960acc29e812901e6007c272803d0f760ab409b844d0dca3bdc79f827103ba076c09e83df00d2017403385171e9a3a2c78c849f06f23d8c03c887084e309c479442ad883e007e29e804b004a0acc079868b274e146c1ac801f026e0ab4034805d00ce12e425a90b50dfe1ca428983dd05e20cfc0b3937328b64ec4161869710ae1a421eec025003e04dc1868132855b009415980f3003e04dc186822d827a04ce0ff808780024f2a00fc02501e6012c29e813b05da0c3415980c302660ce41aa8313274e0d6400f81730a660f3c46c885f0dfe3df425c87a706ca0d8c0318659209e021c0d9860e82e714f434588730459007e29e813b0626144400f84b506c6018c043401f8a7a144490884b50dfe0ab41b1844d11b221cc63f84d7003d04ce04c921107ba10aa061c2ed02ce07fa025c02505660c340858109026604c402b80c308a613bc066843f025e141c0b9816500960ec40b2830d03b21eb42d480d9040d0ec61e6869102f6322c5c380bb1da5012e1df83b100950f3629983cf080a217c1e68f7d0f4e232c3358465970646345b24463a706218a229c0c300ae04c420fc4e5089a1b941d4ced3042b031475740d9a0fe0b2c14840c3861a015c229812f004a0acc08481330262033406c810b042a0ff429983cf080a217c43f84d7079a3df475a8ed51eb21e9c465841f018611347a783a91d1d114e012843f85660424099813100ae0c34079813d02e614549af82f6880b228443b41c186320f3206cc30d004a015c1598109026604c406680d9025e141c0b9810b0a7a08540e083fd8d2208b66458b8709ae02ec76a42158566015c283817302ca1414085853d061a07643d685a9040e16947d8822c83830f3c42f8f7d0a66085443f83cd0f4a1bfc0e0844d07ef135c7ac43cd863e4f1a0e0c30d025e14140e084b2842b0f3c42f8f7d0a660c3409785050632471c3d386ff09663f440e0844d0dca3b4c78c8f59084a08542698b9083830d641b081c10dde02240ee8e6c83830594186829305e239b20b9c10902d204f404c40d986b20acc084805702160c3407982c9027a026428a83dd04e20bdc93b80d90856516c3bb40d9a1621dcc0378fec819b121c0799205027a09e40184057814a05ca012c02500ae4a24460843b015e070419384af01b203320e0c3af284207049df8823116e20fc1fe4375888e10e465941c1a77e4f8c11c8b62810f114c3fa858e80df17842f6808880af009429e830d07ee015c25f806f11821ad40bd854910c23dfc11c81c103b20dd419385a902761a2c05e8463289a2224043812d024a18bc07183df04b6228a043c08704b603321bac17b119a09142988a6d0b722b120e0cbc7251a2f220bdc43908863362066c1d9061a133a043c4ef058e3aa406580cd0ea23a0a037c057097e0fdc012853d09ca230422686e50a9221943ea86b51dee01bc04d81251dce0c1404383270d2101be27286e5089a3bdc03780871dce211485d9456810f04447458f290582022a037c4e50dca14f434883271e5204ec3b184d506e9015e1fb802503ca01bc26b88c10cae1ad47208ef91ed6021c14b9421079a3ba40888e8f1e5e0b340e081a103763c3411c8f1d087e015c436817a879b0c8c18683af03b20bdc12d8414810f0b1c797406f87ee009429e88c10d6a021c1e688c7025a049405280a910e6004c231862f096a404403785f10d550f3631e82ad096e11840d986fb0bb61db2043c6b5004a0fdc460853d061a113c202812d024a029405488730026118c1cb84650c5e48c425a809307be01bc3488555010e0d5437d83cd0eee42b40e092b090e714f4010868b0d22508403490b48d170c9c3454405804a0fdc460830d10e6113c18684050e5a48c41cb8505025e03d401c9456880b113c35a802507ee230429e8691064e) (ReplayFast.packedGroup 6 0x18a45628ac306d229ea016c05d000614f40578529005a1e1423085170406190c4179456805b14f40018025242602bc15987a1003e013402e806700960dc400881370d1614a413181e5090a01bc0d0865d018612e439f859f09ae3d3c7868eb506be00b4818814e8187030c39f85b72649030e25e8511268e190c32486370d06413c2f285c880df02bc03784b9096a030c28981f50c920d2c9bd406f80ce10ec0578529061a01bc24f886701861cec88a904f050619241a592cb019b0ef420640c3861a1804165811280df12f428893470c921bcc9af92510519012e21d80af0a5213bc02584b4803f14f400180af004a0acc90987a1087614a41868359003e04ec17680c321120b24037836306ca0d4c827863707b21042037c00308760094057801f0a7a0acc90987a102760bb484482c9061a1a2c06194210a5207fc144815904fe01bc27284b9096a065c215851100e218dc20783b5082101be045807123e206642dd876e803f00940018359056604dc015801e807f1bb47cf402ba42610ec0578529061a01a4164813d07b6021c10386430c9218dc044836108a200aa00fc0250566000c90981370a7a02bc3d0801f087602bc186816704ea07e49ba842b097212f4272937c803f00941598003242604dc1ac853d015e1e8406684b9096a1ca42888513007e007c1869375067e01bc3779356807f10ec0578529007d0336272802500060c34066875b0ec6044e00f828c819b14f400180af004a0acc90987a1087614a425e804b8a2200fe46d802b881646fc207401f887602bc9af4003803e05cca1080030872110c437817b09ae0632001c01f005614f402580250566000c054868b02e6073c902813b062650840528021024a033401f81590ae2044c1b1806308d1044e25c86ff09ae152442f815702f24f5201fd2050dd2010c186803f06ca205c8ec403f8a7a04ec17586e905da5084089844d1ef219041c3803e819b007c015853d00960094159800301521a2c0b981cf240a1ba4021813b05da0baca1080a50042049404d830d022e083c0ac80cc822f0d8c031844d1d7639a408b8ecc841f013425c81131d721cfc7d5844d0b6e3b2c7678ec11da2499c76641738056007c01282b30006029405480210a7a012c34580b3026e01a402e8067097212d4289846102e6010c90286f103ea1cfc2db83cb089a1b94092820f0d3a0ffa107c73f0b6e026c0e680cc83eb095439d833e82e714f4025802b004a0acc00180a50152008403484b508c2144c25c806700ba04dc059801f0d16026c20283f7089e11340fa873f02e6177499241f585660294054802100d20c347bd873b03ba07dc229868707661aaa0b9c405019b135c0b9402b803e00941598003014a02a4010853d00961a2c092830d09de0d8c015942102760bac17680cd240a1ba4089815924b647620c6d209187905e61098179048a06320bcc51b16ca481c5c141738a9221943ea885f1f9e03440b98179048a08e40c6c51b24e6481c52741798a36181c03c87b282e705cc03c8a8c82af055c0b9c2450472297a0abcc8b01762e1a089c28b059601fc038818d102e3de2066c53d02760c4ca1084bf0a3610141d083cd0a921154348811310c2329c6458ca91efe14c41e886d30f1e0b4c1c0402b8056000c05984bf024a04b404d804b095e0334224843908861a5466940cd8a9221943ea944f01a100ae01282b300060294054802100ce017409b80b3003e13bc25f853d00961a2c092809b061a10142a4885f10ca20243ea80d1019a000434e815903e6496c2a7802b05ee05e47dc83cd077a1bfc3488519194d033625f944f077a4c949d886970472297c7a38a5c803f000c092801f09ca4574138401f861a00940258003025a049415980a50152008400f851b0a7a1a2c0668069097212d485a86ff08aa0de44398c7f191632a426b853107a21dec71f9106819b0c34012804b000604b409282b3014a02a4010801f0a7a1a2ca10813b05d603340ac816724b6055c1b184b90dfe0de40b941578a7a1a2ca10819702760c4c176851b06b20084372808b00e20d94827815706f2226c37f86592422183a0abc53d0d1621cc5c380d9846a1a5a066c29305161d7425c8363089a1b941fb401f86b21bb499b86470c6a205c0fd842b06ca0a4424a84b88007012c01282b30a7a007c0668003061a04bc28484870f5a1a2c2d48f9102ca03641014003803e03342438405061a04bc284850500960094159853d090a083c25f84ef0a92217c43188090f8a0e8409b89f50006113c1d283bf077a12f437f815702b205e40ee81f528de1aaa0bccf7b05ee0f34348824f18622e1c0bc869682af1bfc4fa830d025e1424243851b03fe0bc409e829300ce1b0c30093b10ea61ebc34b88571585000e2438405061a04bc2848ee7080a3abc25f854910c23dfc42f84ef04c60c340f280031e0e00ac09e805d28a100ae7bd81430559000e0158e311c5e0dc428d81571e7e161c27887ed105a0d2423c800308d60f9481987db0a660ec62988d068743101425f854910c61f14277853d28420ec41e683a50d2212f46538ca90dfe4cd2107c53d096a12dc1ab86ff039e02cc03483dd0182076c7bd41cfa842083a089cc7f19e23e7467940cd803e073c29e804b004a0acc079868b025203941868113026e033409984bf080a))) (q (q (ReplayFast.packedGroup 6 0x5e666c8f3319a9055e29883d1085e108a05ac659287101c629d833080d3232c27a846480cf15d4924405785fa08e48cc91c516bd007e3c181d90b35000e00f887d0005012e2248447207d009605a80b716f5007e26b80030656009400f807120b214ac29d87830096107c469806703b201a485494210c9e015c0048487008a10d2034c0bf00d2055a038c63522ae1602034c32b061a20c2033c54910c61f84012800300ce42a407b80571f16121a033c003004a416400f804b089e010c195853b061a0ebc4fa813128ca121c1c681cf2612019c03482c7059a4ea439c82bb244a0bc41e481c321320802025d059015e10ec1c18f9f075e48648ab90a928421a040df82c725e222342558ce2803f000c012804b09ae007a025c2b30a76012c05480570d15012e186832b03b24c843c189770a56121c02580710d4e4bc200fc003004a416400f844f032e05e4125905907fa41640fa812b06560acc295853b0f06152442f886b047220949d68ba717360b541698531039e146c1e887db033a3e1a0bcc1970006009482c801f089e0cac243817902121faa0bcc24b03ea416409583fd21520c34295832b090e012c0fa888f02f23c5c7ab829b1de9065e001802520b2007c2278196839f015c092814d26120ffa0bcc04302f213ba0cbd0590186152443187e110ca1f540fa888f00860cac131853b03ca065c79e8f251e2e0b2c0d081591e0e13c43f38685039e026c02b81251dea0c1477241cf8a560c3424380e50096046c1088f56832f41640618043056607d4195852b0a761e0c277819700ae04940a6930906c60ffc1e482cb066a17940ce851708c20cfc40b9290833b029404983df03ba09ca0cbc54910c61f84243817901ca417c8544179861a14ac195848700964bc429d8783012e127428b846102f20f2419a90990b6a01c419f4179890e0cac98487ea812f183404b404b8e5e1cd440b833d00e24dd200fc2b3065614ac29d830d015e10ec3258f9f24261e8402586f12152077400f838f032d009626b8024809f092c11c8bbe805b05ec7b5402580064074001916f0006013c163802d049605e40ce802510de09140e7420796e216645e241cfa53e3cbc794888f24e613bc1df83bd03a1067632b8c151a4a1b7c0ce417980064074016804f02f2000c163916f04961bfc01281cf0a92218c3e287530eaa15dc11c929f1e5e223c27784a71e2a0dc48918f22804b1cd4397832b0f0602bc21d801b004a0ebc0ed90a9066e12ac01c8ce282f3000c80e82c702f2113c0e78f2882f345bc39a872f203a0cac3c1817903b200920fac32b0a760c349d487392842200c085818da00600aa027c02d0496013c0c641cf8872110c66b83691879013e001804f0f5a0acc29d8783203e45bc80e866f071e073c98c9011025a053428b9309093e3cbc16585eb0f85073e001916f203e19bc1c781670efd0636001832b0f06407c8b7901d0e5e1cd42ec82f1004a0ff40c64025804a1c6a016c003005a05ec32b819da03a0b1c79a417b82f62f9c36f8ca482f71b643698be8818711242218c78805b05ec43f854910be3f3c001818d005a013c3d682b30a7631ec5c18c870a6202eca1c865927524bc4447823515124e5c27c814d07564c24992402d82f621fc0c687ad0a92218c3e287e110ca1f54430884910be3f3c28d82b300060cac016809b014a02a402b814d066e4c240338069024a02cc068807901861a8453f8a81266a14c437f92f32871030e02780c325921f0c1d59224805b00b4027c32b0c6218f4027402d865614ec3c1830d272e0674283812922de4e5c37f87390e5e1d4c16586c31d4a00b4178838f0cde183a0cec30d025e0394038930505ee4dd454581db0da606661ef8f8708fd0636001832b0a761e0c186844f203e45bc80e8f591e521cd424f82cb0bb248040ac92eb1102426a0bdc2b300060cac29d830d0a5202bc21d921301ca1e84854868b003e05e43218071272e4dd40bd851b0319065e25e84b9244a14449a3417b90c61f840bd811f00f22a220c6c53b0a920604216844718ce103c206851106960e3c25e417b90c2218c42487e108624c1453e8a8b08961b4c1a0840c82f30cac3c1901f22de4074397873524b200940ee871a82e709842af819c82af0534243414f8b164aaa08bc2bf0e41044e18682f726ea076434340cd857a451a061c5f5264901c617892be805b059c9a7936c8057095415d40258c9218dc044401f887603c4909830d0055000e186853d004a0acc00180af0876484c3d0802d02760bb484482c9003e018c0ff827f267d012e3258f9f0fde081a00fc00308760094057802d0a7a0acc90987a102760bb484482c92842007c345830d0096056406184ef0116065c03840c3800610ec012830d015e0acc90987a1005a012c13f84d7267e3b2402683bf00df031475a404d81920852025c53d02760bb40ff402d804a000c90982b3061a04dc016802b80d200ac09e9320805b00941598003242604dc057843b061a08b4001928900ce017401282b30006484c09b801f0a7a02bc3d0868b087614a4186802d051205640b3827504fe07e49ba9115009613bc251937b0969012e026904f00de12e437f85b71432135c025406f897e4d1c28884bd0dfe16dc50c804a809b11841d184b50dfe12fc0258a19076e0332025c51b0d2e) (ReplayFast.packedGroup 6 0x4fc1e682c90c72195224fcc1b23ae2baa21ec2bf226501f621e807d0b9a127a2bac0b3050915ce8c1882689fb094427e9280878311241e080548ae30c0c25440f58a3a03d22afc6f50ba5153e5e291d715ad02d605d80b48a77341460191ef1a0d0e8e1d18e828a3317049b545138bba1ac2284c53108c9141e17d82fd16450d0e26c834284eb0c3413a4099827a0262282c30d0f5d13ee183880288d314742e14145858605121c8c5950721119628e888287bb0f74234438784721192142c42f070d021e1428086873313041cc44f98a62162227ac4db0e9d13c63c48120865f131c19741ad8b7a06b226ad3a50c99134e001865e80bb017485644cf83b245e2209c3210825069e19081a6803b130400e42a58996423a0fdc1fb05490bd617a8fdc87d70c9c1f544b9861e19043cd44b7862e0c545b344a58a3e129225ac51f0965129e26b851b094d0e3e171838e89670bf400a438f861611ec09f85050f2a18e40a9838f2695129617e849d89c20052034c4a500061274034823f163501a621c8068895f0c5c18c8ba0894f0be400a44a5888601a224ec87f00d111ee185813f0f2d0e6e07b847b0902115408884bd06ae0e6a202c61b04390d1e17c93ea868b10dc5ab434386861d3a119c347068a1fca116cc2f23ae2bc207ac7f123ae189c27d917e8183443411884a480d301a406080f5093a08cc5d08b9f045a0c6429982fd0a8e12b44358b9d104a4f8c2cc8b55022e2d9a119c317080a336466b85330a3e0bf4119822f0a8e12b454d8b1b10c221ac66a8f7f104a08749d593e30c221b0c9478bf0880b14c400184050a8e147c253449d81ea01a4060849d173e08b45ca85310a8e21844358f7f104a16645b3928d00b62e7408b8b54893b03d403480c100060c5c25382fd095a1272253c22f16451276117887d164103d603480c1000603d411c849d159e2eb45d585330fe1127628e8531110621ac412849d05fa1fc4a198ada893b2f2456c84b106324f8c17d8b61095a045c5e240f580060304034849d094e1474298888310be21ac7e7882501ea12c43f884ae89632b645b982fb275912be2cc8ac8895b1384a0844ab8b3204aa034c0c1000601a411c823f159901a600180c1093a01a4253c23f159d01a624e851d000628440608531110621ac41284a706324f8c034823f274e2b1a034c0c11422000c24e84a70a3a14c4441886b104a0c649f1806905f60cb2034c003062228443c08ac700d20acca108f7b2042025432e44a78a3a14c4441886110762b6c051882a893b08e4060440590be08bc7be91a316490ff617d9432819b0c8c08580cc81830ff400180c108690ff643e80c107fa31cc33f8c890a9221847bf91d700062c221fec0c1221a14c41fe8c7d18f6151c4308f7f000622c458343fd81820ff4001843487fb0304001840507f911ce29888830fe22184588847315b910162028531221a135c2a188630f8a1fc4588936f266910161188b1281eb14f49d494210cb21272060c0c101ea2de20ccc4d70fc503d60018231160d0306001852b0f0214f425380c102aa4e9c8ec92050aba184436188d3080a135c298851d0a561e042a18861107621248da809b090e039407a8009033103062538003142201a4191942113ea1d1424380c1062603d2060c32306221e047bd809525fa0304316911505061602253c00308d1129658788e91629128618586f10f29127e1a1839c85630ac48d1449d81660e1a23fc4e10a6623420b6cc23274e481428d816d17ba1b0c43080ef04a20bfc42743e7a74e47649028adf0c221b0c1f3446988ca2e041218aca88cb08ec1188b0e88a72b2c0518b78887f31cc0518b08886b0fdc202876107f910ae63c8243160d10162068b7a87fb0ff45c2406988560fdc0348405118a08c441f860516f110ae9df823f04722b5c56d8acd15921c2c28e92968847321c6458c250cfe481a1fecb7b15960ff45bc440d84622c22202cb090ec22b2a1fec5310fe10fde9998b8687cb08fc59843c78a5642a420183f707ca010c1e343e589560f9425043f78a7a12b4258851707cb404497843dd849608e411f8ad4879b0b24243417582ea01140208486806f00dc3b343cb98de016c5ed43c98dfa00521b4c1d906d10ece4cf93e086f314ec9d4873906f10eae0ae920104050ab60ac92b50756072c030800f014a0ab21d5c039035223920d1cf1d03463c321b0c3610bc20eaa1d7c7df0fc2212443191d10a850eae39485c8875306d40d78f0e84eb10ec0578274874720f477943a18e7e50a498943878a6246ca170d455019e0324735404d809a0b841d44381824a465a1b4c18f06d20bda19fc191067d035e0ec81850b5a0534a2680d686f3088415b436984ba064435d43658a0612921b1c2f101c604f21afc53b27510d2e76280c71cf90d062a487d701a10cfe39d82b686632fe402d8cf2862700640059465066d0ab60ac934f1f350a6e02e914084ff09fc73580cb1d350a2674780c71da909fe06380c51cc909d60ff879f04e308142ca81fe821b063c08690b6813300840a68098845b147c28e8b9e842b17aca3542138a6231ec28e88752871084607784d71052150a107c4d701de150c13387c910d507d61ab815683cb138465341cf9f6e30820e1c439089232120dfc53b23e5067637785e70eed065e30883071a41)) (q (ReplayFast.packedGroup 6 0x21ac41288630fc221943ea885f1f9e147483e86ff25fe1964299877d000614f4a1982d305fa1bf4597824507a2292c3ed84d70be6115411280cb018a04740ab80f711710a662f082fd160211fc5a542778a3a082ca1080b304ee0f94298818110be21847e78f7f2872055c2d5823f169e247c10e93ab0c42185493c888b0ad61b143668b4d022e2bba13bc51d0c0a21ac412823f039f510c18c8533284202f40e7811704e6091451d41cf848a09dc27084a50792073c525427795d629240e7c2b30cb9048e22a833d0a2d008e011841f004614740e780a30246328c30f8277008e151a13bc861107646d464541238046048c0e780a30c0a218441d824310563212139c10b1349073e0018b0f162a181442f8f7d1f9e073c119c5b715e1073ea10857516110666596847f15ed048e01180598006194c02c80a301ea328430f88e080b3000c3298b0f20b62c4a011c4430a3a01a40118059024605548ec9205274e184436181cf033221842a385310a6616220ccc51d1076212405191b507e613fc0cc8bde839f000c58a8add0a66135c10880ef147e0ebc9db922d1609048e09182df0a3a14cc2a387f110ca218c61780a30faa1f841f1823d0cb22a2c2f981cf044b0acc16183430166094c068815f273d073e26b853d064e14745f480ef02364edc07b83cb0276139405983e90b0d048e0018b1315e22c54001851d0a66151c42f886110ca218c7e787d5106e1f841f1831d252e016c56e830906b2135c37f88ff064e048c039807900f628fc58285f30586139491692f503a637a43b982770419048e26b87130e2e1bfc424853d064e1474242811d023e03dc07c80fb05320c14076813b087e027c3d480b30cc20fbc119883502ae0e6c43440598046000c29e8069064e14742ee80591862329c4df81e50146152411e885f10c2218c5468fcf0ffe20ec3f087c50c4a03a45f582b3039e046c21880f718e204ec34585f50166108c079815f050a055c8da81eb0b56048a0e7cca7186207942a488630f8a18943f088650faa218441d80a3047a26fc29e83270a3a0c147958423236a216423c87570ea61c3430c40e985fe0944a1540598a3a000c011806900b2177411282b301d209cc28e85330a8e08f423f8a6f044a135c43187e10a7a116408d811f086203dc03981cf0d1617d40af81d284e714742998547047a11fc53782250566135c05188630fc2218441d853d064e116408d811f086203dc03981cf02761a2c2fa842302be46d40e68611042e09ca22cc51d08fe25ac26b85330a8e21943ea823d0146218c3e287e110c220ec42f8fcf1efa14f419383051e56108c1e885af236a216423c87570ea61c0430c40e980d2008c28e80030bba089426b80e886870c9c114922305e24e2419b40e9985a147418e92970e261c5c1f189af056614cc2a388650faa08f405188630fc2218441d885f0a7a0c9c0748a89135e028c28e811b276e03dc636868b0bea108c079815f236a07ac091c6191db503a6299877d0a3a0c14074811d00ea108c1e888590cc211ac11981230fb5089626b851d0a66151c11e80a310c61f143f08861109220ec3ff82c7113a0bfc112847f12d61edc1a186d909fe11643ab87530f620fca112cc2d151203bc128811f04ce4edc0398149239a31b202cc00300b2089416fcca9014603d2112c0030a3a14cc2a387f110c23dfc116847f1949016658a851d0a66151c4308f7f045a11fc58840238d12000c28e806904161214a10810b016602fc02385470046217c43088651f9e20ec3ea807d022a01641128c8b014603441e882850f1a46d403d85ab248e224493c4115862214ac0aa872d1132481433a833f03224ed43b48361089a0452112c77d00d2000c03e851d0a8e21943ea886110761ffc42f8fcf0a561e04a1080bd0166042c14b853d064e121402c82250342060c19e938b0a2e1a2c22a80370146034403d82df17be2f6c1e8878d0bea1f4c82281cd0082357a16fc8490f6e0bfc41d87ff0a3a321c1e891b501de1f4c0f582df04cd0cf604b859f07bd0896051823d15122a0453091b501de1b6417f920c80fb0c44a1080bf017a042c29e83270566095419e83cd059200ac345909300821cec09f829280b35084059851d0a8e217c7e7806900062c2414286591622138443187c502160c9c02c8183044a0bc415d86ff0e761ccc3a981530e4901660018add042228fa023c5310a66322a011c10b0006008c08b872d1132011c3f885ba808f2c4c02d8adc804714742a388630f8a1f8443288370faa218441d885f1f9e508405980230fe2028c11e8c8901a246d4545828500f6184432c943f18dd008ea1080bd0166042c29e851d162223fc5848b1309c20f44239878d05661a2c32e8023147e1b4c03e8079260a1d4c1a0811d013e016402345b7a8022c22232c53108ca3e342db449d8a660c6424e45e18bc22d3458183150959178629983190a8e12b44358b4b114e2bfa2eecb15162211fc57845cd8cea4fb22e1cb0915ee2cac9f18247113210f451d45758cb615d22ddc23d151516e619090488b6f318c3f88b028a2719d428945a58326089a2cfc1e10449023629591d9011a11ea2cdcc8519121eac5ef458f8fe22c3c3d58adc8b1700041b4458990aa322a2c3c05b19110cf63c083110642095417b81df212614ac0c8818f067a) (q (ReplayFast.packedGroup 6 0x1b0c15081150ea630b2150c6c30c82005c186865f06460a840ec85970f7e4fe40ae88188543181443187c50996510414cc4cb04272e0c03e8c86820b005c32f921b020a1d0408a8fb4820b005c32f84cb08860a64302885f1efa0a84082821310b61964a038a8b09922982109c1d91512501c8bc86590166084a150c0170cbe0a84158cbe727a22d4a150c0170cbe0a849e884c917090a8600b865f09962e0c03e81048533068403c82cd0e090a5e19182bf04aa4dcc183937502fa451c080810701ee3fec0d08079023203948e0828b05d205940a08f7a84ef03fc95d42738e32461a112c7090039088615f86ed26e64fd40be82b9228d07860b58c24837f05ac5bd416f80fa32120b5c77d07a2196c7d391b90842123416d87d2822b47fc3848c2c820b132c6438c8917be1c242c2407d8a3a10bc158406d964e475c67b40699912475c584402385fa0c647a389cb0e0620747be8f7f00da4cc200bc06900fa47ec00b802300fa000c082816b274e00d408a416b802e000c0118507020a0456086816b03e9043618c8315188d0416001807d0046005c0348105022a043418c838a821b04341c5411580d201f40828003037e14ac188920502aa1bac33a85db03225084085827302de42dc1b080bf022a4ed424a84d71ce506fe00b8023000601a403e8105006a0cc40d3c31902d70cb4411883f079d043629980350a362212082c72d06420c2415f81a704aa0d6421e810d21260224082827b267205ac010828d02f3077c043407d837e28440bc84e1002e008c03e800303ea078417d920915e9078618c9433095a206c7be918d087230f20dfc0170006008c03e823f044105e600b8225004501f60018023002e01a4a1081e1037e07d4112817905f600d403e824b163d0896001816c82f30c64a1984ad104620fc21c817883c3000c0118017203a141c0b681e103eb08fc59241e189c20c647a38199095905b611f8b20806b0bec17c8ae08047005c0348035004647ec63f81e1000605b45834023802e000c0fa887f002e01a401a81e11846215463f8533221a31f40018b070a8e0f8c43088630cb23dfc3f093950d8622ac26b82b3004602f405f8253059208f453f82c3270d008e19392a501ee4aec0118a7e83c3000c583827300e308f453f4035802e000c2158003002e31ec2708069006a308c0388a1118fe4634462883f10fe1522038c01718f601a400180350a7a2c1c63e910d0606078463f84190dfe462201ac689160e1384038887f18e631fc023854910be21844318f7d1f9e1ffc4248f7f0fc21f149918c7d00fa2f7417f851b042203bc3db86d909ea4edc13684ff0eae00d42d78f8e84432c8458d8b2315ea14c418a84a483eb31f45838c7909f231ca0f0cc7b11c6308a0ccc43919ad048e40a8bea818b48b422686b080470b0c1a14017802e008c062841e8047005c03491fb0045016628e8b13161e2c2430d8f7310be21847e7883b07860a12011c059047e008c03480170246000c02c853d0a3a078405980bd017e06fc0cc84e10a92092c42f886110c621ac57e8b2b1f9e20ec3e288250a620f44142889f275a196457482d505a6401c1e687db0dfe026c1f88752837f04c4188852b0f060c9c1af83790cf2086c11085831d1a1efc01b82cd054e0cd40df41e1889e000c3c190a901ee0664270854910c61f8408e86bd00e60f1c58c419984962d12011c0170246000c02c901d004613842a4824b047e21ac41281988047147411f802280b3005c508812300b1073e30f8ca0837f058c0e64123802e03160df806880472cb45a582a115fd005e2218023018a005c11f800304962d2200bc0230a3a14cc2a3886b104a0ff400b80230a3a14cc2a3886b104a510c97f8659018a000c0348123039e09141258a47265a2ba416186ed06864aa405e83cc839f092c0ccc12b0b322d1a091c24b025611fc5a24017818a008c28e806902460bec00b412382160a5c28e85330a8e21ac412944310be3df483e86ff0632000c0e78123022e170c98f8ae882470c443c094210166042c29e8225011a07847bd40c5804608fc0918199018a008c0018b0303ea4e9c26b835d15dd07d60118123000606645818315018a0c44295878100d22d3427084ad048a152416a82d305f2293442f886110c62bbc41d87e11f9e2d34270853d0a3a2cc429883d10fb6115428b81f501ee046c08e846b019621620fac2b30a7a0c9c09d868b03ea02f419e815f01e617141d041238332031429587810046000c29e8069064e5084085807d017a02fc08a823f0a3a2cc45778b4d0a620f440c082f9048a217c2568a4d05b60b740c181230fb506660628023000601a4302886110d620ec4248825288608fc13b8199274e05541f384d709ca48b41628f2e833309dc28e8023047e1814435882510be41f437f92ff0cb20314295878128660b4c7e785330efa000c29e8069064e14740cc83d10fb6115428b81f5026208a491181e107bd07d629e813b097a02cc0fa4277804608fc302886b104a510c42f80c5000614f40349421021601f405980bf022a08967e785330efa14745718aeb07a2055c24e835705a60d3422a87da818b1a24011800300d209dc062829905f6089214cc0c500d2000c011868904ee2d3c17e822588ca0f92062c023047e008c28e806900061a2413b82990c0a) (ReplayFast.packedGroup 6 0x481412486c3151a13442828c30813f005c32f921b004e01ac03e8ca30a3a132c221854310c61f8404f80eb01ce0342075cc3101fe048a073c51d0cbe132c90d84430a86218c3f080e7170e0d341a18a8c81cf147426584430a86217c7e7841b1915027e013851d002e197c265921b0886150c035807d1946218c3e2885f1f9e329c1249205151a1b0c2688c31013e03461218b14813f322c20d810f170d01f6651851d0996110c2a188630fc221847bf885f10a232a442e91e90c362c545f5878b0d86505c6538079186203fc13b8a8d02b20b0c14880e502323e5403d86ff18e217dc3b7407984aa0afc14b9127151901ae28e80170cbe132c90d80270886150c43187c50fc2217c42888090d1201ac03c8b15047a2a3403e93a7194e027c10580d1186203fc38784d10d7a04741518d1d0aee0f52068c255057a104c83086ff01ee3e5204fc02700f20fda03ec02700f22c545f584430a3a005c32f84cb2436150c430806b109220ec05181f1191501e682c806b8a3a005c32f84cb2436009c221854310c61f844308f7f1952217458a806b00f2027c03e8c30813f03fc13b8a8d058617cc95a82ad00e61b0c08c878b01ca065a03ec30d04aa0afc191829726ea4dcc546850526ba1e1424b40798cbe110c6549417194d01ae654832f17d5009e00b865f0996486c28e806b004e01f403c84430c0a217c4308f7d1f9e464c04f81bf0dda1604185878101833dec15f860b1f024d3a04fc30b0f02197c274808d23b215942ae860b0e7a3dec08a8f6c80f301f4013806b002e197c90d84430c0a217c4308f7d1efe464c1168255064601e415f83090182034404c40798c0a217c7be919310c23dfc11684cb0886005c03c407d804e01ac00b865f243601f404f80170cbe18140518861109220ec28e824317ca07c4642409f8c0a217c7be8fcf10c2110c28e8b0f02d62c2203ec51d088618142c7885f10c232847be8fcf1efe05ac034402780d6005c32f851d004e027c3c093a700fa039c08a842308860072073c30908863dec0ef80e7047a03d4544870901d503d612a82bd27120ae483040eb803a2a02073cb110e120074584407d804e027c9d380170cbe132c90d860510be3df4221807d170608945bd407d80fa4f44643409f804e0c2400b865f0c0a217c7be919310c23dfc035822d0646095404f82bf01ea0346849890d04f64fd4147828d02f2003a04fc0270886005c32f84cb00d6486c302885f1efa464c4308f7f045a01e612a8309020a13a49e88e4101323dec0ef80790146217411e8eb5151602c415e938880f3505c5894027802e197c3028861109220ec035921b0a3a009c03c920523b21b0c308947d15ba028c8ea8bde80f3181442f8f7d232621847bf8443099608b40f080f5001a01e442e85ba80f3110c302885f1efa21847bf8fcf00d20f442d78078801b0b040c1819b001a45e41fd941a80f3082c30288611efe218c3f088650faa110c34484cb0a3a23fc589830100be1e3c30a85510ff6093403c9305023a03ac07380fd0f52027c05b80d081eb110c21a40998886114c5c280f51595009e00b865f0c0a217c7be919300d61df4265921b0a3a05bc3c0852b004e0c9c04c8bcb15ba2f9c11e885b236e298432c82db0306482c05e833d02722f7c28b83d108aa441a04cc60510c2212441d851d04260c44295860510c61f14265809884272c440518c8703e3475430885810d8651f2013c60510be3df4158860510c61f143f0886110761fe442f8f7d0886132c28e82990e124f4442d91b708a62b2c49682d9059e1d4c68e823d0d861b5c36485a10b0218440f883f304ca0f4c218811f08ce009a0b7c60510be3df443187c510c23dfc41d84430996486c082870910b619640b781e195ba21745f4416f8a3a132468e8b130b96028c355861123aa01a2082cb1110ba329204cc709192e1d4a035c51d002e197c90d81050132110c302885f10c23df47e7919302de06fc18682bf04aa4f149b9832326ea05f47fd914700d604040a6813d1ef600c4000848882df005c32f921b0a3a041404c860510be3df48c988611f9e110c0b781bf83c230aa0b7c0170cbe486c265851d020a026430288630fc2217c7e78f7d10c2110c0b781bf06860c14109834d86460764018825b260a0dac0ec832301520534129818f04450c16082801724360c121a1c5a9001a133a182c0170132197c26584430efa005c32f851d089e166c71783d1221506fe302886110be3f3c7be84430a3a06fc5c0416f8996147447e816e8133005c32f84cb0c0a217c7be9193060a02643d6834281330c1418682bf04aa4f149b9832326ea05f48848107020204f47bd851502620262182c0170cbe181442f8f7d232641641828c2f065e2f2a1a1cb6500fa3092182c30d06460c14198c1d905be1efc31e81b3034a4c1a182c60510c23dfc82c846e85bf0764191830d1f4222fc052836905ee088c05f8566820b005c32f84cb0886041416ac4e9112d0a867c884e91c81084e543816b1501041630288630f8a21943ea8443002e197c265851d020a1eb415082130f02481428286c328822e0c544831f00f20a9444d839f0ebd084e90d8212854304540e08e768427181442f8f7d0f5a110c32f84cb04264f44a0b8b84820b005c32f860510be3df48c988630f8a132c90d8105240a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bdc9434059804e147400b8443027a197c29784cb0a86217c4308fcf10763dfc50884430a3a01a41e8809900b2028c8eb81cf07e50166969805881334a7c80f80b50131050640690a8827f002400380a9079904f609e8a11004d04f601384d30a5e132c28e84430a86217c7e7880910a2218c3f0813d027e0cac3c1830d25aa05040ec801f02ca30bc13b8a8b203e051c9a6822b05864a447cd85ef03f50596013851d09a6132c221852f0a86217c7e7880910a2218c3f0813d027e4b540a0901f0cb2051c11586ef02ca50e405990a901ee0fb20b2c51d09a6132c221852f0a86218c3f0886511263214612861b04ee1a7c54085cb05860ab20a3c659061a007c0ec84d30a5e0cac00b859b287202cc06ec0dd2151050628e84cb0a5e05045bd8b81170a0f44872877b05a6442a0a0c51d0886150c42f8fcf25a61f3c11d8c84827f14fc1958783253e07bc80f85530aaa18f432c907123ca1bfc447813f16ca03fc13b849914a211541d5413f846a1f3c5408c2526ba03fc18d8f8517bd04f626984cb004e04f4221801705a904f694f851d09a6132c221852f0a86217c7e7813d027e32240a08b84827f4a7c344851d09a6132c221852f0a86218c3e287e110be2144404813f17062d9407f827709a21c3c1518d1d09363cac3689118827f147426984cb088614bc2a1885f1f9e505c0a08c86827b4a7c2698783027a14143508443027e08d4a0b8b82827f505c544413da53e1a2428e84d30996110c297854310c61f1442f8fcf027a26dc6448ca5170a2fa43e780bb0cb2199433481c725e21bfc3a98d1d0d921b5c11a855e827b134c297851d0996110c2a1885f1f9e04f494f813f02834b4c3e7413f970613245a9413d990e13245ef412381ee123c85480b302ad043e0d78f0c820f0c1c3c186ed2526230c31a837a809f095419282bd009d027e0ac8783060e3dec0ed832504aa4dd40b38165038a0ae4978818d2151013e893813f0e6e062c7fd40318db251f2013c017004e013c221865f2536217c4358809104a00c404f80eb047e2c0c18a8599275a2d3c16893a723222d32075c0eb275a08fc581409f8062009c00b8245009e027c08383090642092c11f8a4d169203d4209800d017a077c91185bd06b5041e013804f002e197c221929b10d6209401880eb013e091443087ff04960cb411f82d7149a2bbc5a4800d0e3a2d3204fc031004e013c98e4031804e005c32f8443253621ac41282450a5e013c04f810700621eb404d830d03b20c9c99087ad04962b0469485a902b21e047bc934d0c8e094c0db403183b2110c94d886b104a21843ff885f1012092c193810f0062093c0918bd918320c548c884d51839048e29582f9113e04ac2cb94250971043e0878bd90b32307a087c89f0a82318a083c65f0a3a4efc265852f0496005411c82fd020e2f0a04fc027002e197c221929b048a21847bf885f1f9e132c027810f013e04560a382a0813f147408a824b013d04560ec8321068616a426794070166094c32c825b050a00c429d409f95820b7c04f8611043a2b12087c30d004e005c32f84432536091443088490a3a013c087823901ce297a087c027009e092c11c8b6317861504083d05917910416265801481d70bec17c8aee81cf095415e815905164d9c893409f8c820b7a014c30703b200a44bb406b84aa0c8c01881db060e4dd4110404f804e147400b806b0886197c83e823f0e121c64027809f15fe039c221842481cf4e9c580409f802e009c035804f0c0a21ac41282450cbe1474221907d0e121bfc11f823901ce4e9c04f8ad681cf0954184851d20fa1c2437f80e7057e0c8c8848ffb0202041c075842515b1013e30282450a3a110c97f86590cbe41f438c8709009e08e408287810a56474ca428a79064e16a47ec934d04a5041643588250a661474082810f0256026c21b8c4c821f21847bf87ad149e2dcc16185f30a1a1b0c156410598c252143d6809a809f0c24122865f0a3a110c83e870904aa08e402787810a5603f415f88050dda4cdc9e2828d06460e4207ecf910a0a296a027c65f0a3a110c26582450472095483e87090dfe013c15f814726e609549e28309064644249ba8ffb0202041c09e87bf029e02240c58a5c809f197c26580fd0542013a07ec7ad14b613a4720850481d7104c849827b051a47049fa8141010d030637680c1266d039e4e58b4a813f104c524409b85fa4394255407d88b64422035c0270a3a181411f886b104a510c035807d15d210dc571407d80d6009c302886b104a510c28e8443002e197c83e871900fa2f5421b8bce80fb181443588252886147422192ff0cb201f4a03824b048a29a203ec51d0c0a21ac412944300fa0d145ae407d8c0a21ac41294430a3a11a447e8bfc80f3501c535406b804e181443588252886218441d80170cbe1474221823f00d6416490291d90d86184415280e5090e026c8ea8ae280d7009c28e80170cbe132c18c85330792009c302886b104a510c28e844325fe196400b865f20fa1c6403582fd17ae01e45b09407119d01e6302886b104a510c28e820b10f101ae0d38027802e197c90d802700d6328c03e809f01a214ac185851d0cbe132c90d84430a86218c3f080e70dda4cdc03c8c3104ee2a340ac82c3261a4d3c99088170bc60ab2073c7811946218c3e2865f194e) (ReplayFast.packedGroup 6 0x1e0c4bb804f16f208dc53f408785c6407c8b786730e6207140a984a080ab31e402a8b0680d71c9c97884910b82095419287830bb1008e035800518fe008c1c5406b804601ac00280170cbe00d4038cc410496308a01ac4cb0a660c7438c803509e639da035c02300e21e042958311010e023403580c0811b008c002809b010e02341258bf52886208c41f841f2535023628d800518f2048c42f8f7d120a2de463c842b04920d0c53f4087813601c40028023062214ac3c091d9240a1b0c19180871ef6182c046847b027e07dc17a8e91090e1fac0ca827c810f021c1258ce90b9e2fd2043c4cb18f61c2406188a480e3001401180710a3e33ac125910c80e3001401180170242132c091885f10c23df47bf9193010e04ac62280711845021e002812310d6209442f8f7d0996021c482810d18fa2e7c314824728861bfc551841317ed0436002812310be3df426588611efe021c482801700aa01c45838b79022a001445540878a6631e46758319096501c618c821d0d1e46ea011c51b004500d68c980ff04e5008e00b8005006a3384011812310be21ac404882518fe01c45fc93a719e2028c6238245047e08e45528b25275e2e82038d3e3095e0504086403580460c440028071006a4e9c04d84cb024618a443086ff0e121c644248c43048a2a8420980e7173a08bc590403580e20c64299800520b200d4082809a80e314cc3be8005002e01c49d3865f0996048c42f8f7d10a231ec38491b710b60b6c22b91071a3210746394071802e197c09188611092005c002865f240a1b0ca3e8bdc8047001400b807100463384679812305fa21844358f7f104a14349d686c3188e0c8c9468cf1028e0c2415f8255003e47049fa828d164a021c11787cb1741051e0028cf305fa4eb46238bf927c612bc0a0c02703e9008e0388005002e008c0a083090cbe132c091862910c21c64424814f188a0914551800d01ce2c8c1178b9e82830c64002809b024621ac412944321f62fda04dc0170cbd008e18c85330046132c3148709096633ba011ccdf00463372038c00518fe01c41848005002e026c32f84cb0246217c43088631efa21247bf87e12326262c63e8c2304aa0afc1918141160e0c0c9ca805f0d8615f4365861723820a34072808727ea04643e58b788233132c22b812310c2212423e88630fc2217c4288f7d27be468c37f8715228e16cc07b883305e6488408c4141852e039c53f409b80e2001400b865f0246217c4308f7d1efe31f463d932327a22c1c3d68b7880e3001400b865f0136048c42f8f7d2326308c091885f1efa051c5838141001a01c20a0c12310be3df40a04147804e05065bc91a318e5026e0028bdd000a005c32f807d98f6132463e4059a74a0162036d01f0cde4a7c8b7832b0f061adc35f86c705ee078c97e814080b30c2c3769293057e095431c862d264e05f43f440318dbe51f2013c323061a0cc200fc30706460afc12a91c127ea0a349ba9373010e05f403e40058a3a005c00f8017004e0164018800500da197c508809b018f092c11f8b46813714bc96a809a80db147450880c7103a208c7bf883f0a12048c03640c7a5aa4a7c508851d018e048c4308f7f028e08e425841478b32475c11c8ac8818f031c2cc8af9045e2daa063cb39045e2eca002c51d002e001400fc823107e048c32f4005802e009c02c8031018e284429f830d0a3a197c29784cb0a8a217c4308fcf1efe00140ec801f02ae051c05a80b302de4b4c142416f849633fa0a3c30d003e076429f832b0e4e1efc12d92f1028e09c41534157861a147404d821d04b618447d081478152029409ec2b90d1500165088239000a092c5e040058a3a14bc265854510c61f844308f7f107621ac42f809b080a001206ec7830e4e141429684910a324bc2063ca110a3a4a7c80f81ef0cb2179c8b792d50dfe197c29784cb0a8a217c431886b1f9e20243f08825018e08e406e8b72818f223c2cc80c716d20a1412280b3149e42a40ae80f722fa0732091c52f074d015e122824b14b214145ae4031804e284401840058f06209411c8fcf099614bc28e8ba712820f441228a590a0a2d749f182d905b60b7400287da8063016411f805700b2009c28e8017277a0484297854510be21ac4048825024600c403a4123824605ac0518b0082472d2c2cc8afe806308e428e852f0a8a21847bf884910be3f3c091813d15b219dc1228a4b241602f407a803115d904f628e852f0a8a217c7e788611efe08e40b281238d121e7428e854f1696244c5968677043a14343108615048a292490580b3017a0a140ab80f50b56127c33686cd0db9031e17e889480af005c09e84cb00ae01d620f82d480af147409e84cb00b214bc2a2886b104a217c4048027253e08e402b8207028e028c5b940578a3a009c02c813d04724a7c265852f0a8a21ac41288630fc2218441d885f1f9e015c0a3894917560f441228a5d09f62d849f182d905b60b743e9800588ba117c091811d00ee031c0658075050a055c3e891b510b2180c2d580050afe16ca0b5c52f02cb0bf425441478a3a132c02c852f0a8a21847bf86d30a19015e28e84cb0a5e15144308f7f0f062f1412280fd00ad04f600b812081bb0c5407f8fa52759013e187804e816b0cac06e40a3862a1c8c9d6404f84aa4dd40274099862e4f8a034c6770652)) (q (ReplayFast.packedGroup 6 0x29e05383dc81fb011c05380fd10fa048208cca3f150e171c54540a7a5aa223c06680a681b308d453740cd83de179c16181610395029e0f786ef2042059c31e838126e1011e01f8047009e029c06c80cd07b9036618593110c7e322c21c8235151a0fdc9778fb9028e134a053c04f008e184c26b80a701b2197a053c0030ec21032023c04702d605e4053851b022e000c18f8761191226446128b0909ae0c0c9ef91bb00be1c5c38986630c4615ac43d86890e9208d454085d1058617cc79840a782421d8464480350ec2132c027852924260c2428f812327be218437f88491322309419182bf22120ae408c80a71216480a08cc31f0996147c8dd866327be1c4436186db2382039408c4179808e1d8428d88fd190905ae0b580030ec232242998c8702db15c4584416b824233ec06cc7610a364f7c3848c86808f013c023816b07ee190c057939701b105ae6548ca302d6000c58a84d7078105ae65184491952147c090921b0996048c2e38863162a1f8421d80e5054a1b0c00f93591861011e654804f194e07940b58003008e05b20b5cca902d6328c90d82350d2e05bc0b6c571162905ae28f8449282a0f044308b15109210ec26980e50119059686c808c820f145498b40fd86160cac37681070f2a407c3cc83ba80d706f403540cd8a4e192c7e6403f8472033401f823f158e41641258b5c807f08e40668b61007e2d7c11f8ac702d6134a066c239007e03f40b68179019a01ac1ee40cd847e2b6c5678319087213842a48a3910be3df48db9331231a197c37f80cd159103f611c803f01fa0634269852f02ca013c122824b015e29749c88bc0831b063417e823f159e14c4254418d847e2b6207ecbc517521754435882502f2134c4e58bc70f06041412280fd16e105e611f8ad6829f03940928457029d05d621c8bfc82db4a240274157887231320a3c159060e0a2c89380e50d860a9209fc0e5087504063f08f8a807f092c09f81570202013c0a392d5007e2d740bc8c18807f00fc1ee4147827e055c0b68101809e1b3c96a8101028e2d82080c04f25aa0c8c15f8255022e048411c8bc90732217c7be9331048a1bfc52e914714ea040411f8ad901564e420abc13f02ae05d460b8b5d02f2284460c41798ec22ff20bac16d0c26013a0b6c2391781055e11c804f02da2d84944815682db013c309816d10d62094258824514ba05be0ac877e82db013c30983cf179221f45d5812108724a6a0a3cc1f0ec2300209fc239027e4b5402783e105fa147c0a3892716c60c640b681230996218402f8e7723763dfc11f87150e22180c403850c82db134c0abc23f158d051e02783e10a3e1e2415f8255022e048409184cb10c221247bf80990a1a091430886c30afa007c0a3831914be29d418492130a520e4c00791c101560f6c22b80e5029f239c20841478a3e4c7411f8e77237623cc38a87110c061ee209fc13f070a04fc082814189a60f7209fc13f0282051c0f7887d0dde179c027863b0472091452782c302c21ddc96584e6828f4efc09f82fd0a3e0cb4411883f079e0604627413f8f1204fc2cc8823107e0f3c2cc8823107e013c18a91dd0c22135c2a4901b06e905060a0823916a105060a082fd275a206c4118f7d107e147c09184d3028e06045ab4147845e2bbc8d18ae282831e2409fc87d02420416297831505fa147c082413d8cc2199c2b540c18c123cd2043c4c70f9901f617c807d065901ae043830b203e0304339806a822b136c3a6410da15e0aea061c3110a56477c0ba40c186fa0e3a051c3251ff6451c28c87b4811b115c1aa406d80da0d9a03ecf9904d901d6a2683ea80db0db42df8fe1044d01ae8b7806d0e8501562a1926310bd013e0118a1100ae013c0118005002e0484265806b00aa31f41258ceb19ae10e42a4885f10c621ac40487e1104a028c13b93ad19de2a8c03e850680ab0014011804f00ae005c09084cb00d603fc28f812310c23dfc43187e110d620942cc827714fe01d402a8c7a80fb4a7c447935c80ab0b0c08e811b1e5601cc0728c6501c217dc0f792b500a901d628f812310c61f14038c6d309a101ae611823916ce4a7c038405780ae28440114057802e197c265852f009e008c0028057179a2fdc5ee851f05fa140202bc65f099614bc03580ff00ae0be418a889f002a206c279885126de1262035cc451846147c180824b002a310494f84b680af31d463e832f17b9013e011853f064a1e0c002807d061209547bd806b010e013c02b840112ee424c0ef85810ca2165414980f301e204f202bc2630f060f7411c8056809f021c027842a80d7008c03e83090f063dec04680750e4e124403592f104320f7203ac08d002e197c26580748137107c44b408d813601f428d80170046197c09188611efe0c243c18f7b000a4b54061808d004e077c07a8245047e2902046c0c10119030e11c809a81834a345cf409b80fa146c00b80230cbe048c4308f7f000a31f404d8c7900aa13ec1248a7e81374b5463d9323160e1eb427d8b79046a29fa03ec0231422008c96a807c8133147c10e407d800a005c32f84cb00ea01f404c807d004e05b404d823f1645026e264823f15c10266265852f0132208c41f8549088a066204cc08d01362fdc04c8b9e813714bc26484a5062e2d52046c239173901f603e8bdc809f021c63c8255064a) (q (ReplayFast.packedGroup 6 0x5c309806b0dce1bbc294806509ce02540e581d3030e0efc1dc86e2812b098c00e806509ce12fc19380170c2601ac37386ef061200047f2820d01b201cc1df83b906ca04ec07b851b0cbe14bc04a403384c600741938309006607640578133087500ce909852904c600740328309002e184c193809b0066027c3b780df01ba08a204fc04726920bc412c939b045100ce131801d0136197c00b80330eca044204dc309017a02fc164809e8067098c00e80170dde05c404d86e70d86197c1848327020e04ec28780330202064c1068279074500ce131801d0446175c0d4803301ca0a9204dc65f04c6007419380f702624f9404d81a881bf0bc4173920f269103762da855b0bf643e433e8771077a0edc2a54033889200ca04dc0e50996146c231812280df02f405f800f06a20b0c0b8402b9fca083200bc04f0612026c131801d0f5a005c24283272426037412a84e909ae39042dc81df01ea0ae477c802b01be0aa403780bf25f20b24426406f86121eb494f83271daa04ec1138675035a43042ab81710526049403740df81ea0954184890d01bd00ae242802b1fa6039a06ec017090a098c00e809b253e1d0406e813101ce433c036844b0a25037600b8263003a026c94f84cb090a1d04274811724263b5406e8289019206ec7ac8227089610a481580e681bb037400b411785960372088c4cb1e5d043e0878e8e80e3112c289815100e21aba084c6750b49041e9f082f103be0aac19c410180c2445c9f090b30351037e16493f08097012c7b6810709c62bcc61b8e871871037624284e909ae3cba04dc263003a037c00b848501360c2406e409b84c6007404d80df017e02f400b8485020203d43a084e909ae039c7b68fd3082e43c42718f651ed21a4c09541018262037e131801d0136040406f410786e2111ca254101a59e03d206fc04f04c6007400b8101026a0c2406f8017090a13a426b8ed501923d6206fc48509ae13a472082890a523fd49dc812f01be0fe2073c48509d2135c073409b813604c4131801d002e121418480dd09d2135c0838ef881bb0c9c06e901e820f02f405f82c91dd20c2401181110a524ed4747409b802e098c00e809b02030c9c24290a9011a04ec281830909d2135c77c8f4f09263db43a0901904aa488c113909303220aa40c7847b05923b1a046cfd3011a089a04dc017090a098c00e84d709d2026c909930305720b2c79740e79df23d3c2498f6c81bb45bc10d867b06b502d61788255016903660c385e503a1033619386b10d66086c9908150811f02fc05e832703a6023c0e840958a8a4cbc431408f842e057c177408d84463ebc7d685bf00a101ae0478a14802f098c00e865f002e019619382b32426094c9818336808f155c2a98746800b0f84002403f8122008200fc43916f5007600e8047007e2d4c00f865f0a5e2e04224806b00ca2e0ca0a88611092023494483dc80d700145bc406580ca21f432f84cb170211242a488630fc2197c265852f14222e142e38acb08760374072935916c901965c3806517062e04224941510be3df48c68b650492294443088490612146c00f865f01ce0f72032cb810892007c32f84cb0a92218c3f08861109200d45b283090a360f7414b80e714a1007e00183dc803b0074023803f16a601ac5c2851f16f614c4027818110c2218c42487e1003e2e0c032865f011b13845c2851f0952023409f8cd080cb2e140018cd10951007e43e92d50cbe223c5b284cb019a09dc528401d808e00fc5a98b870046007c5c180650cbe1c245bd8439003901965c38b8300062b2c18482b300ca2e143c0851b11c62d94a108f7b012a08f432e8a5080cb14cc2b8401f8c262e1428f80d90242132c01a812316ca2184431832304aa0afc4248f7f0fc20404183801f26e64dd414b86e7011205f4528818b00c9040615f825506462e1428f8acb19a222a402f86c30c220c2429491c1020e053a06cc61300062b2c6688b7b022e07043098b850a3e10e40c0889b252e218443186590dfe3dfc3f088a90f221b0c308810101660362080c4d7087208f452882c30be61dcc2728b7700f603f60f6834081b31b0c26b921306121bfc1ac80d9254a0bac1769149047a294416185f3261a0a3c0b08125011242242bd833881b30acc294921301ee04240b492bb01560f6c5289089081e1044161844b09464d3a051c00517e9015e0028bdc808f0364023803f0146000c32f805701fa2f9c21d80e5099628445ef8be90baa147c0b240fd8006197c265852f14222fa428f854510be132c80f92d517be19648b78bcb017610e437f85fe81b300fc023823115b9029e22481748147011c01f8bdf0ec22faa04fc33b27e101c6225933a808f011c01f80a3061201c404f80030656407c8b792590b7a07741ad409f87ba01c603580a701b201c404f816f009d027e265809e81b314bc6438c8901b205b2053c4d709a6103404fc06b0a3614c42a288630f8a08c45888b130da61102038c06b014e408406c843900e2027c3bf804e80e3132c2a488630f8a01ac11a86a1151201c453740d9899614bc6438c89009e147c21d854501ca0592053c4d32041028e02380a3014e037444781590586072c80f90990289028e023853f014600fc07e80d881470afc39380a281fb011c07e80a70a5e146c02784cb01fe151421d810110c5) (ReplayFast.packedGroup 6 0x129a019c01d00b62e1200fc01f00664a7c00e4047861a05347d040338002011c00f805500ae134c297801f00aa013c60b851f008e00cc053854710c23dfc04c80a30c224b5a027c033009e011c00f838300aa015e11f8ae880ab092c023c01f17ca015c5f48033008e2f7c27c805515b9015e00f8be50066011c00f804d8706090c56e4047803e015a019c01f003900c628d839908ae13041c4401f8062284400f8033008e4a7c0f7887d25aa197c297809f09960414045823f1591011e02d8033003e2844063403389a6011c0188a11003e00cc94f809f03dd00ce0188a1109ae134c297801f05f2092c28d8cff002a10e418b831500c62f040958343157d007e00f887d0061007e32f8031142214fc019804d253e407c8f2916f0cb21bfc00f40339422098c027803300aa011c03bc243162501561958783061a10ec0ec8feb082900ce023823b170900c6508805b00623294027824b1a4a00cc5e2801b047e2d2a019c239194900c602a803105f2000c80e803302ae094444f881d0ffe1c72019c4ad062a00ca02ac0850cbd00c62708055203a30bc6448003087200c45894055810a324a018c54910c21ffc07440258f7e054a00fc121011e147c265801f184a13ac43088490061007e265852f01fe026c18d8b7b003e13ac02a885f10c6009440488510fc20a8c24c849b04ee047422f80770c55026e07f82510135023e2978b85191230bc05d831b0872132c07f808e813f013c11f82450472297456c815d0efd026e7e0926c812b0b949c9408f811e3e12018c031185d01562978054811f203c40887c710a64902046c36f22dd022e18b84b4805b195c274802c810b14bc26e851b0db24364a3e408383822e1c18d8c30807b148c01e4071a63a0fda037c2f928b100c6291803080db00745ad406b8a36083a033c2f10765019610f80d680c7146c10840618f0a0dfa029c05303da3a82029c4091e1501360238ca08097092c574404789da0e6201ec6df238a40ec2414033847e2c02015c59123ee0adc15a900303220b9413480890dd64e1200bcb0f04662c52007d399090d000602780170066184c131801d064e011c2f982c3000200f4032921309ce003c04280bf021206140e5816100561dda007d21305860c9c96881d303a2061c0c2800f00571b9c143802a8003098c00e8033008e005c161800100fe020400786e700e1003e1c981e7001d000616185f3064e507496880d903a60614000815f0612023c981833b001e1b9c1064047802e098c00e8033015a011c04585f1089601c480d87850dce09647f1830900c60a4c092804c808f012c131801d006602b400b929f00ca484c32f805309ce018402391290996043a023c2bf00ce0a040b880470ed90186131801d00ca00cc029806d09ce197c9098309002e012c15f80ad253e01840378395017a02fc88d921506a1014e9098263003a01941848017006602b42f8844b2036144c06691eb00ce01ba025c263003a00cc05680170612020c045806b04c6007400b8033015a0c24909809b0096184c090832700de014c170408380e2406c3738259264d014e22584e700a606742ed87a304124ca402886e7269101be04182890fb20b82035c26300ca0072031d213061202b403780630c761ab2030ca71006a2a62029c4e7099639fa019c017006645bc131801d064e403c80f82a728b61bbc43e853f00a60b0c0b080e10eee03cc07884e70d164d4445d40538066098c00e901f002e1e0c30983092426018c00b916f04c60074193900f203e0a9ca2d86ff10fa4b543c180b500c225dc0294063864e02f405f821b05dd01868b790a9261e0abc73d4053824214bc28d80830232151442f885124da03fc51e824114ed00ce00b8263003a00cc025c255064e0c2426f909304f500ce131801d00ca197c909801700660b0c3098061099601ac025876b2252068c029810e8097005c30980330586098c00e80650cbe01840359213064e012c97c80671cf6085c0a1406183b209d2025c0330096098c00e930300ca197c90980170586184c265808d06a2027c0358067212e018c75f8061012a1d8c0d140958362025204fc06b00ce447403081aa811b005c309803304c60074032865f0096484c18482c3064e09bc88d817123d6424c2ab8553008e1db4273809f06ca04ec04690df0bf1027e1df83a50cfa089c8b0806b012a06d474b8e89092639ba04acf6f1ea2124c77d406b8a5e0464125823f148d012e131801d00ca197c00b82c30c260c9c3b48283050210ec265806b0095019e1d48e7480973d947b38f0d03d61a640d88a468067098c00e8033009607640578f9a809700cc00b861304c6007418480652426012c03385f70bc617bc27383530ee21d1c12c87f7116a0a3a033c03304c60074909804b0726094c981800f030a005c032877727e6139a025c0170c26098c00e803300ca197c265852f0a520c2419386ef0dce019c2fb85e30eb21d9401e8089041a0f6412b8279117a04bc05581850095019e00b86e70dde184c131801d0066019432f84cb242614a41848327012a02f405f81390262094c164833b01c60ce4174909305ee1444106808f142a086c10b90ab06e2027c3ba85b11eca3d9c7a78f6900ce3c7204fc75b075a172204ac0170dce098c00e8065012a1dd43a3939b27d90256131801d064e)))) (q (q (ReplayFast.packedGroup 6 0x149419941358e1204ce18c937e82570cbc06c40f381be01e407994130199048e09883a2823b043c082946300d9006e00f80d9251203ac21d801b0232046e19784f082330c8ca108313080d045e41c80a6822b16342c986b2800300043044113800217f2088c00114ad043e0008bba8213000468f410780023392082c00116d904060008bd281ff000461f40fd800230d207dc001185103e60008c5881eb000462d40f380022cca078c001196903b60008c8c81d7000464d40e9800231da073c00118d5038e0008c9881c300044ae40df80022b9a06ec00117e503660008be281af000460740d580023042068c001182503360008afa819300045a040c780022ca2060c001163902e60008b0c816f000459f40b580022912059c001157102be0008aba815b000467e40ab80023122053c001190502860008aa6813f00045cc409d80022e9204dc00116fd02660008bb8812700045fd40918002330a047c0011939022e0008ce681130004691408580022ef203cc001168501de0008cc480e30004657406b8002330202dc00117dd015e0008b8c8067501c0198057061a016a02bc033280e0c841fa92a100be069402b825d0225017e31e946c8067133c048830d002e017c2d6803280c7195c777405f8c7a00ca02dc1d928d23e82028c1a500a208a202bc7850f0e022202ac1e903d607b474f404f80022c347c48c9a809b0004995404b8002326436c8be2806b000432b80c080630004569402d8002177a015c001150900a61a580c9019e399a011c00118d608e45c6401d8a5648148ec92190126007200fc001033d007635c8152802f0004050401584a6088a002c07f0399000e0ec83070052168c0ff400189ae005400b83190a66007c011801d0006006c0028001005a12d411f8aec802f135c00a8533003e008c00e800300360014000802d0062197c4aa8add17be2fa47ff851b09ba12a421c805f10c2218c5f386230c2e3dfc3f093950d9600ac5e5831d07c639dc33380170b662f6c03d804f023e02e405b80ed0e9500ae002801f004600740018001003600ac56e4031802a00d40168533003e008c00e8003003600140008add17d23ffc5e584a917ce00ae006802a805b007c01186cf000500ae11e8a60802b007c011801d0006006c002800115de08fc5f54003802a0014000823f0056000c025402b805614cc00a831909ba217c7be87a70cb208fc12288611efe0014000865f006a00b4574931f15c500b60028001003e008c00e830d03b20e0c057802d234a0262016c07917ad00ae00a801f000a00041258c18802b135c0008005003a00542998be5089200ac5f48e8715ba134c0018035005a2f2c1a1824914c100ae000800517ca007400f804d0045005600f8bea800b00ac00e801f0046005400d8005110e016c00f823f169d00ae00f80230d9e00560028887000a005400f824b00b634a200ac015000a0074001801f00460004015805500d6208c41f88c8802b001417c801f0cbe135c297851b00b603bc26e808500620054430886310d61b0c16b87ff0fc2209403182670236047c07b81af00e2015c00f8023003a0e0c2c0806b0c6619140be889880e3092c560406b8002007c0754063803e092c693404f80f610e407e40178d120dc4031400580b6007400f8023002e006c344804f0a66001404589b7185e146c5898035063a094447184d701de137417f8c93237639dc652886110c61ffc3f08c8904d64edc21c86610dc231bc031c34f089613942f88f52800b007400f8023002e006c344804f0a66000400280631626135c07784dd05fe218443187ff10921f843e293051516060c006817b194a195c78f8481022a10c42d3877904d9018e00f80230d9e005e031807109a6197c26b801f009e14cc26e885f1efa005c12182ff0a66137443187e110ca070c00e8327134e30ac642831d04a2205428d91bb1cee01ac07b80fb01f2199c3308713254a052c05983d703ae02743de407180c6013c00f8023003a504c617812b0706090c57840638002007c011801d00c6134c32f802b00ee3282015d421017e042c1908529062201c4396802b092a48c485a83972422118405584871ff24dec20586450c661cac228407186220c84294920523b2455c90c864501aa1be412e87930f7d018e02785330002007424284cb00e23284016844900c62a2c1a1807680e348143618030809f016c00f804f00461b3c654404f803e008c00e8ca319520e0c068403383b20c843df81a503b20c843df8fb30322162c0d98200803b01c40198533003a510c30e88228067023c027803280e3026c00f84d300e1026e265809b011e027a051c13d0ac1023e045808e813f013c00e80330a360be423b409b811e007c011804f003a2e1c5d682f908724a6c430886b0ffe20949f182d700e21dfc3e0843a811f05041ee808f003e008c027801d073200c443586c3104a3e7ca218032811f007c0278bc304962e1a027c4d7009e14cc00e809b0a36023c2a2409b8116007402785330ec2137442f886b1efa209448294431909023e42f886b1efa20948d194430b0d013e00e805b009d015600f869a809f007400f805501160ec4027408b803e1b3c011403181de00c202ac01f00aa32a402bc24b1a51015600e805509a60e1a02ac0ef003e008c01884bb070d013e00f8ca9062e) (ReplayFast.packedGroup 6 0x41d402081cc8017007c01380b3004a013c2a0814e800700b43c4801f002608e408e8013005a007c225800301ba0154026810700d211d404540038026002c00185f5005a002429282fd0d561844972400b802600b42a0800a8027007c0168789028d0026351844b085a002432c80130cee027c80e865f003e476409f8015014e018407583d10a6a109c29288431efe4b540414015847201bc08740138cb2004c04f8145002a08e400f806d013a11b40424013803e476432c801301aa03ac17c814a80271e2400c802105fa004a010c04f0066001a009c23f048a1334009401980f600cc0144013814200cc06340098cb200b400f80130602002405580fb0472041433b84cd01e9002600f800900230b1c016878900690026225801f002610b401680090062027c18080030cb200440358015047202742668084802b029c03091a7011d004635286a322de19cc44781ef10fa057410a906b039a0ed42ce4009864e19dc010844b005a007c00982510f12000c3518659002200240ad805500520c7482b81210a7a00540bb8377254a03dc01b40158d46000c040801f0d4a00ec0e682c70082058c272817f00b204c413f4011864e19dc338825100061964008865f20ae00a445f81d9061a0bdc7d085ad00ca014400a4011864e19dc128802d00560cdc95280110032077c07b8089044601540148177063a00de14e880b107607f405392e9017100ae29e8789012e04c412991ed0c5e0b94076812d1f4211d40144021889600b400f801304a21e2400186a50d46196401086710cee049409481271f4200a482b8121005600dc2c1804908ea02e201bc3270fca0cda015c009007201140e6837704fd00a605d808e804300b404f803101ca004c12883010ef619641868125040608140a481d504ce1ff43ff8fcf103a00840538061013613f4a1c402186024eb2009c02d0cb204fc06c80930cee0bf426680d08017007c0804007805604440018027002d000e056801f000e044401581d9000604dc05f830d0026002c054804703fe10540fc843b02e6113c3518fb2802700ac1868007022202f405f813703b2008400981250d81004e00392f90245001e088802b03b2000c00f832701220c349f082290a1e14fc17b8013000e019c13082010d463eba001c1110056076401480ad000601740578131024a0ffa001c02b0222000c97c80ad006d000e0ec8009000e000c88b8562815f033c74140ad803e0b12048c32727ca04ea001c03700060b12014c3272566007c16280288107209c071407b811e0914057404d81fe007c18a82fd0ef61d2406e86d504a20cb42a6804d1036207427b814910263dfc18681d5280a054203cc3710ba501de1b8834880470e7401140718986008a035d3bf0105019e175806680cb0c34032405b89b2008a02cc71f11b9015e03d8022806f00dc730405581d208fc06040538d1a510a028c2f104be212a01bc0cf01963a8a012c0530c720c443c4802d06461e0401280570ad2014417b855903be100c01b82b8804b0c443c4802d064604c402a821703220092029c789005a014c085805100a9014e00f80c3253e003c32f84e900b2021c029405981be02dc03c85cf0171015602b80bd017e1e240168323001e007c3c0852b0d9e030c243833d0272145c06d8021006e481435c92190df2054c19a93b1039a02d4166805480af1e2401683230276140c1888051021a0dcc1134051830600aa021c6cf0085008e073802300ee0c6408982f927c6206c7be805b00d6173c02c80f100e201448d185390216508402b87a5067e0a5437f922480b7008c00f8017001e050a011c017253e008a02cc749003e016c16682c705f2016403b85cf288603c440d8f7d0646042c0388539099a468c099865900ae1bfc0c1908680b3007c508805b0a820242007c789005a4764320802b00b24764320800f02aa030c160818b015902ee11f807880eb14dc09a406f8a82026a028c07100ee01ac07392b701f901360378f99113d00b603a801720b20134018801f016600ac028823f005a031c508807901e614e409993eb0e16196405b81550d9e17cc062405184a2007c06180a71422023ca0985390cbe014405f80bb01c6055436785f30cea031205dc31d0e921c2c16387a5053e02b2059c0d9047e037a030c0a70176026a026c0fb047e0332015c04d0055003e3678845001d014629e8781064e17349528103003e14ac188815501860b1c0308337006e074c19a80510aca118428b938107bd0186188852b0f02077c17b806104c102b60e481cb006e1f7203ac01701f2056403a815e811307647ec814d061a4f94023822311021a8c0dc840280eb03ac00f80d505f202b40448539021201d411f80c880eb0c9c07581d9048a02cc95081610cb201d49bc4109811203ac238810882c303ac05680890a72007c1a380d482bf055c075415981d64a7c0abc239021d03b6294801701d6007c06c8147065e471407688ad1efa029c02780270136468c80e808e82a30c0481387910daa1494083410d864204320a7c0eb003e035417c8017047e091406480b3280e052e32c8677011213340564075864e0c342d480750365051e06c80eb28c603ea0a2c14501360c7c047414586320c5c042414380b6039c03b84750121050600091ca827f01b411c80d8813f03a411c809e827b)) (q (ReplayFast.packedGroup 4 0x9c0124011800e03bc2a082f90026007c0008239047e00ac0198035004e060c01480c3016e004418c84db00a6518435440358026150411c8007005600cc07782f90646007c00081450062021404c88d500ea1b6426d865f00fa014ca1083130292172c956838c8067053c087402b801e00340874021800e007c04384e9023e050403980570086000c7e14013800200b4009802128c600b2010c47501e9006611c806c802302dc36c80de8003000480e800114220044075814f02ad004632f853f0002479400f80110236035c7ce84c5062e1bfc20c806c8023007c095865e8003007c01687890022000400381ef253e223c32f8019042a00c200cd16f03de516c046929f0916008402b807100323a3a010c003022a0f1200cc29b277615b48544001858e13a404380011e59004600f887d0021005617c830101d5002e36a85728013024c21980dc800b01b404980dd0ade0342001c0030012112c00f80070bea002c09f8031013e001402f86ab085a1844318864101a6051400a80a7013615bc0474015847204f4087400580620c3400385f500060c8c0548125014a0ae40028015029a096c9e440158006001c2fa8009031201fc0e6927f0d55001619181f703e600540c48004802b417428583628017001c01388010306482c0ef800b0162) (q (ReplayFast.packedGroup 3 0x34007c0d91f3a035a006c01f00160364003800d0031002e00f801306460044005800f01da001c160800d002a197c08594210e5a42dc189811913ea02540c4803f025d005600880130016003c0758007001a026c00086df0a4603bc0479203108e3f3c00a811701d10056003800d003600c2005c011003e012c077800b00c61b3c24380e90a42008429e801c8017001c0d0801101c6136c00f804b01de00040478689024a00941f086cf002a03ac32b81410a4600f48c4800b1d6e13bc2bc802f00ee1c1c7de8078804b04940088013003e03a429080210232009c012804e8043004400f804b01de197c99e8020804b) (ReplayFast.packedGroup 2 0x5c000801f0016034407080d90632001c0d08005005a040417e8523001e3e74196854d0be62074410881f0db61b2c7bf88370fc2024c10e84cd0c22028c32c86ad085a000c02b805b023e11e40114005803e002c000800d01aa1b3c0048005004e02ca006c01f0016036400080d10632)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34441 : (runProg 6 (evenMask 217) (s34441,get4 s34441 0) p34441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h28 h42 h64 h72 h76 h78 h79 h80 h103 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s34441 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1143 u88 88),(R Z4647 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1964,(R Z5630 u103 103),Z1964,Z1964⟩,⟨Z2680,Z6548,Z2680,Z2680⟩⟩,⟨⟨Z183,Z3808,Z183,Z183⟩,⟨Z1348,(R (R Z5365 u96 96) u103 103),Z1348,Z1348⟩,⟨(R u42 Z2160 42),(R (R Z5726 u96 96) u103 103),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R Z2836 u103 103),(R Z6833 u28 28),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4326 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1507 29),Z5452,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2312 45),(R Z5834 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3000,(R Z7516 u28 28),Z3000,Z3000⟩⟩,⟨⟨Z962,Z4511,Z962,Z962⟩,⟨Z1826,(R Z5538 u96 96),Z1826,Z1826⟩,⟨(R u49 Z2529 49),(R Z6128 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,(R Z4707 u112 112),Z1193,Z1193⟩,⟨Z1998,(R Z5653 u96 96),Z1998,Z1998⟩,⟨Z2751,Z6601,Z2751,Z2751⟩⟩,⟨⟨(R u8 Z259 8),Z3860,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R Z1383 u28 28),Z5387,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2219,(R Z5748 u96 96),Z2219,Z2219⟩,⟨Z2867,Z6952,Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4366,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1590 93),Z5478,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u42 Z2334 42) 45),(R Z5867 u112 112),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3029,(R (R (R Z7696 u28 28) u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨Z989,(R (R Z4534 u96 96) u112 112),Z989,Z989⟩,⟨Z1846,Z5558,Z1846,Z1846⟩,⟨(R u49 Z2576 49),Z6204,(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3680,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1216 24),Z5318,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2044,Z5676,Z2044,Z2044⟩,⟨Z2775,(R (R Z6652 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3883,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1448,Z5414,Z1448,Z1448⟩,⟨(R u42 Z2243 42),(R Z5780 u112 112),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z2942,Z7099,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4405,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,(R Z5501 u112 112),Z1712,Z1712⟩,⟨(R Z2456 u64 64),Z5992,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3048,Z7748,Z3048,Z3048⟩⟩,⟨⟨Z1029,(R Z4550 u96 96),Z1029,Z1029⟩,⟨Z1863,Z5582,Z1863,Z1863⟩,⟨(R u113 Z2614 113),Z6276,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1304,(R Z5341 u96 96),Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z5705,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2801,(R Z6720 u28 28),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z452 65),Z4280,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1483 29),Z5434,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2261 12),Z5806,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u42 Z2966 42),(R (R Z7256 u64 64) u128 128),(R u42 Z2966 42),(R u42 Z2966 42)⟩⟩,⟨⟨Z924,(R Z4452 u112 112),Z924,Z924⟩,⟨Z1799,Z5519,Z1799,Z1799⟩,⟨(R u113 Z2513 113),Z6052,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3087,(R (R Z7816 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u93 Z1083 93),Z4607,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,(R Z5602 u96 96),Z1924,Z1924⟩,⟨Z2662,Z6444,Z2662,Z2662⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1147 u88 88),Z4680,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1971,Z5641,Z1971,Z1971⟩,⟨(R u113 Z2713 113),Z6564,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3818,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1353,(R Z5370 u96 96),Z1353,Z1353⟩,⟨Z2198,(R (R Z5730 u96 96) u103 103),Z2198,Z2198⟩,⟨Z2840,(R (R Z6855 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u79 Z556 79),(R Z4340 u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5456 u96 96) u103 103),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2316 109),(R Z5853 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3005,Z7546,Z3005,Z3005⟩⟩,⟨⟨Z970,(R Z4516 u96 96),Z970,Z970⟩,⟨Z1830,Z5542,Z1830,Z1830⟩,⟨(R u113 Z2549 113),Z6144,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1198 u88 88),Z4716,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2002,(R (R Z5658 u96 96) u112 112),Z2002,Z2002⟩,⟨Z2755,Z6616,Z2755,Z2755⟩⟩,⟨⟨(R u78 Z290 78),Z3866,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1395,(R Z5393 u103 103),Z1395,Z1395⟩,⟨Z2224,(R Z5752 u96 96),Z2224,Z2224⟩,⟨(R Z2887 u128 128),(R (R (R Z6991 u28 28) u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4372,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u93 Z1594 93),(R (R Z5483 u103 103) u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5871,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3033,(R (R (R Z7711 u28 28) u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨(R u24 Z995 24),(R Z4538 u96 96),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1851,(R Z5563 u103 103),Z1851,Z1851⟩,⟨(R u49 Z2586 49),Z6216,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5324,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u8 Z2050 8),(R (R Z5682 u103 103) u112 112),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2779,Z6668,Z2779,Z2779⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z3930 u96 96),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R Z1463 u76 76),Z5419,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2248,Z5785,Z2248,Z2248⟩,⟨Z2950,(R (R (R Z7127 u28 28) u64 64) u128 128),Z2950,Z2950⟩⟩,⟨⟨Z883,Z4413,Z883,Z883⟩,⟨Z1735,Z5505,Z1735,Z1735⟩,⟨(R (R Z2460 u16 16) u64 64),Z6008,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3052,(R (R Z7758 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z1036 u88 88),(R Z4571 u112 112),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1867,Z5586,Z1867,Z1867⟩,⟨Z2626,(R (R Z6292 u64 64) u128 128),Z2626,Z2626⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1329 u28 28),Z5348,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u42 Z2144 42),(R Z5711 u96 96),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z2806,Z6740,Z2806,Z2806⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z4297,(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨(R u93 Z1488 93),Z5439,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5811,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z2979,(R (R Z7277 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z928,Z4468,Z928,Z928⟩,⟨(R Z1813 u103 103),(R Z5524 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2517 113),Z6068,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3094,(R (R Z7829 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u24 Z1107 24),Z4616,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1937,(R Z5606 u96 96),Z1937,Z1937⟩,⟨Z2666,(R Z6508 u28 28),Z2666,Z2666⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1155 24),(R Z4694 u112 112),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1975,(R Z5645 u112 112),Z1975,Z1975⟩,⟨Z2734,Z6572,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z221 65),Z3824,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1357,Z5376,Z1357,Z1357⟩,⟨Z2206,(R Z5740 u96 96),Z2206,Z2206⟩,⟨Z2846,(R (R Z6873 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u12 Z567 12),Z4356,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5461 u96 96),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2322 109),Z5857,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3011,(R (R Z7565 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨Z980,(R (R Z4521 u96 96) u103 103),Z980,Z980⟩,⟨Z1834,Z5549,Z1834,Z1834⟩,⟨(R u113 Z2553 113),Z6160,(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4727,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2033,(R Z5662 u96 96),Z2033,Z2033⟩,⟨Z2764,(R (R Z6627 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R Z296 u72 72),Z3875,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1407,Z5405,Z1407,Z1407⟩,⟨Z2235,(R Z5764 u103 103),Z2235,Z2235⟩,⟨(R (R Z2891 u88 88) u128 128),Z7017,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4380 u96 96),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5487 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2384 45),Z5942,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3038,(R (R (R Z7722 u28 28) u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u24 Z1002 24),(R Z4542 u96 96),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1855,Z5574,Z1855,Z1855⟩,⟨(R u49 Z2590 49),(R (R Z6229 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1255 29),(R Z5329 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z5694,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2783,(R (R Z6688 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4260,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 Z1469 29),Z5425,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2252 12),(R (R Z5791 u103 103) u112 112),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2957,Z7148,Z2957,Z2957⟩⟩,⟨⟨Z905,Z4420,Z905,Z905⟩,⟨Z1761,Z5509,Z1761,Z1761⟩,⟨(R u49 Z2505 49),Z6024,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3066,(R (R Z7786 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R Z1040 u88 88),Z4580,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 Z1873 45),Z5592,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2650,(R (R Z6400 u64 64) u128 128),Z2650,Z2650⟩,Z3368⟩⟩,⟨⟨⟨Z139,Z3769,Z139,Z139⟩,⟨Z1336,Z5353,Z1336,Z1336⟩,⟨(R u42 Z2150 42),(R Z5716 u96 96),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2817,(R Z6795 u28 28),Z2817,Z2817⟩⟩,⟨⟨(R u78 Z491 78),Z4312,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1493 93),(R Z5443 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),Z5815,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2990,(R Z7345 u28 28),Z2990,Z2990⟩⟩,⟨⟨Z932,(R Z4472 u96 96),Z932,Z932⟩,⟨Z1818,Z5529,Z1818,Z1818⟩,⟨(R u113 Z2521 113),Z6080,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3101 u128 128),(R (R Z7848 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1120,(R Z4628 u103 103),Z1120,Z1120⟩,⟨Z1946,(R Z5617 u103 103),Z1946,Z1946⟩,⟨Z2671,(R Z6524 u28 28),Z2671,Z2671⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1187,(R Z4702 u112 112),Z1187,Z1187⟩,⟨Z1984,Z5649,Z1984,Z1984⟩,⟨Z2744,Z6588,Z2744,Z2744⟩⟩,⟨⟨(R Z244 u77 77),Z3850,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1376,Z5381,Z1376,Z1376⟩,⟨Z2212,(R (R Z5744 u96 96) u112 112),Z2212,Z2212⟩,⟨(R u24 Z2853 24),Z6893,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4362,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1557 29),Z5469,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2329,(R Z5863 u112 112),Z2329,Z2329⟩,⟨Z3018,(R (R Z7611 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨Z984,(R Z4529 u96 96),Z984,Z984⟩,⟨Z1838,(R Z5554 u112 112),Z1838,Z1838⟩,⟨(R u113 Z2557 113),Z6184,(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5313,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u8 Z2039 8),Z5670,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2771,Z6640,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z307 8),Z3879,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1411,(R Z5410 u112 112),Z1411,Z1411⟩,⟨Z2239,Z5776,Z2239,Z2239⟩,⟨(R u113 Z2927 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z4399,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5497,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2396 45),Z5968,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3044,Z7734,Z3044,Z3044⟩⟩,⟨⟨Z1018,(R Z4546 u96 96),Z1018,Z1018⟩,⟨Z1859,(R Z5578 u112 112),Z1859,Z1859⟩,⟨(R u113 Z2604 113),Z6256,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),Z5336,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 (R u42 Z2089 42) 45),(R Z5700 u112 112),(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,⟨Z2787,Z6704,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),(R Z4272 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1474 29),Z5429,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u42 (R u12 Z2257 12) 42),(R Z5795 u103 103),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨(R u42 Z2962 42),(R (R Z7172 u64 64) u128 128),(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨Z920,(R Z4427 u96 96),Z920,Z920⟩,⟨Z1770,Z5515,Z1770,Z1770⟩,⟨(R u113 Z2509 113),Z6036,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3080,(R (R Z7802 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4591 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),Z5597,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2654,Z6428,Z2654,Z2654⟩,Z3401⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3793,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1343,Z5360,Z1343,Z1343⟩,⟨(R u42 Z2156 42),(R Z5721 u96 96),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2828,Z6811,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z515 12),Z4320,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1501 29),Z5448,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2302 45),(R Z5827 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2996 u106 106),(R (R Z7382 u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z941,Z4498,Z941,Z941⟩,⟨Z1822,(R Z5533 u96 96),Z1822,Z1822⟩,⟨(R u49 Z2525 49),Z6096,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3105⟩,⟨⟨Z1139,(R Z4639 u103 103),Z1139,Z1139⟩,⟨Z1954,Z5624,Z1954,Z1954⟩,⟨Z2676,Z6536,Z2676,Z2676⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3568,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1144 u88 88),(R Z4648 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1966,(R Z5631 u103 103),Z1966,Z1966⟩,⟨(R u49 Z2682 49),Z6552,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3811,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1349,(R Z5367 u96 96),Z1349,Z1349⟩,⟨(R u42 Z2162 42),(R (R (R Z5727 u96 96) u103 103) u112 112),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R Z2837 u103 103),(R (R (R Z6838 u28 28) u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4328 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1509 29),Z5453,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2313 109),(R Z5835 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3002,(R Z7517 u28 28),Z3002,Z3002⟩⟩,⟨⟨Z967,Z4512,Z967,Z967⟩,⟨Z1827,(R Z5539 u96 96),Z1827,Z1827⟩,⟨(R u49 Z2530 49),Z6132,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨Z35,Z3618,Z35,Z35⟩,⟨(R Z1195 u88 88),(R Z4708 u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1999,(R Z5654 u96 96),Z1999,Z1999⟩,⟨Z2752,Z6604,Z2752,Z2752⟩⟩,⟨⟨(R u8 Z263 8),Z3861,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1384 u28 28),Z5388,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2220,(R Z5749 u96 96),Z2220,Z2220⟩,⟨Z2869,(R Z6984 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4367,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5479,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 (R u42 Z2335 42) 45),(R Z5868 u112 112),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨Z3030,(R (R (R Z7704 u28 28) u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z4535 u96 96) u112 112),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1848,(R Z5560 u103 103),Z1848,Z1848⟩,⟨(R u49 Z2577 49),Z6205,(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3682,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5321,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u8 Z2045 8),Z5677,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2776,Z6656,Z2776,Z2776⟩⟩,⟨⟨(R u8 Z354 8),Z3884,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1454,Z5416,Z1454,Z1454⟩,⟨(R u42 Z2244 42),(R Z5781 u112 112),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z2946,(R (R Z7106 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4406,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u42 Z1723 42),(R Z5502 u112 112),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R Z2457 u16 16),Z5993,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3049,Z7749,Z3049,Z3049⟩⟩,⟨⟨Z1030,(R Z4551 u96 96),Z1030,Z1030⟩,⟨Z1864,Z5583,Z1864,Z1864⟩,⟨(R u113 Z2615 113),Z6280,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1307,Z5342,Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z5707,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2802,Z6723,Z2802,Z2802⟩⟩,⟨⟨(R Z455 u77 77),Z4292,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1484 93),(R Z5435 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2262 12),(R Z5807 u112 112),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2968,(R (R Z7264 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨Z925,Z4460,Z925,Z925⟩,⟨Z1800,Z5520,Z1800,Z1800⟩,⟨(R u113 Z2514 113),(R Z6060 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3088,(R (R Z7817 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z1091,Z4608,Z1091,Z1091⟩,⟨Z1930,(R (R Z5603 u96 96) u112 112),Z1930,Z1930⟩,⟨Z2663,(R (R Z6448 u64 64) u128 128),Z2663,Z2663⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,Z4683,Z1148,Z1148⟩,⟨Z1972,Z5642,Z1972,Z1972⟩,⟨(R u113 Z2714 113),(R (R Z6565 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3820,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1354,(R Z5371 u96 96),Z1354,Z1354⟩,⟨Z2199,(R (R Z5731 u96 96) u103 103),Z2199,Z2199⟩,⟨Z2841,(R (R Z6862 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u79 Z557 79),(R Z4350 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1533 93),(R Z5458 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2318 109),(R Z5854 u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3006,Z7547,Z3006,Z3006⟩⟩,⟨⟨Z971,(R Z4517 u96 96),Z971,Z971⟩,⟨Z1831,(R Z5543 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2550 113),Z6148,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1199 u88 88),Z4719,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2003,(R Z5659 u96 96),Z2003,Z2003⟩,⟨Z2757,Z6620,Z2757,Z2757⟩⟩,⟨⟨(R u78 Z291 78),Z3868,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1396,(R Z5396 u103 103),Z1396,Z1396⟩,⟨Z2225,(R Z5753 u103 103),Z2225,Z2225⟩,⟨(R (R Z2888 u88 88) u128 128),Z6994,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4373,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5484 u103 103),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5886,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3034,(R Z7712 u28 28),Z3034,Z3034⟩⟩,⟨⟨(R u24 Z996 24),(R Z4539 u96 96),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1852,(R Z5564 u103 103),Z1852,Z1852⟩,⟨(R u49 Z2587 49),Z6220,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3254⟩⟩,⟨⟨⟨Z87,Z3710,Z87,Z87⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5325,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2068,(R Z5683 u103 103),Z2068,Z2068⟩,⟨Z2780,(R (R Z6672 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3958,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z5420 u96 96),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u12 Z2249 12),Z5787,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u42 Z2952 42),Z7129,(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨Z900,Z4414,Z900,Z900⟩,⟨Z1750,Z5506,Z1750,Z1750⟩,⟨(R (R Z2461 u16 16) u64 64),Z6012,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3054,(R (R Z7762 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R Z1037 u88 88),Z4573,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1868,(R Z5587 u96 96),Z1868,Z1868⟩,⟨Z2628,Z6352,Z2628,Z2628⟩,Z3361⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1330 u28 28),Z5350,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u42 Z2145 42),(R (R Z5712 u96 96) u112 112),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2807,(R (R Z6747 u64 64) u128 128),Z2807,Z2807⟩⟩,⟨⟨(R u12 Z473 12),Z4300,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1489 93),Z5440,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5812,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2983,(R (R Z7282 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z929,(R Z4469 u96 96),Z929,Z929⟩,⟨(R Z1814 u103 103),Z5526,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2518 113),Z6072,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3098,(R (R Z7831 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u24 Z1108 24),Z4619,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1940,(R Z5607 u96 96),Z1940,Z1940⟩,⟨Z2667,(R Z6512 u28 28),Z2667,Z2667⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1158 24),(R Z4695 u112 112),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1976,(R Z5646 u112 112),Z1976,Z1976⟩,⟨Z2736,Z6573,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1358,Z5378,Z1358,Z1358⟩,⟨Z2209,(R Z5741 u96 96),Z2209,Z2209⟩,⟨(R u24 Z2847 24),(R (R Z6880 u64 64) u128 128),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u12 Z569 12),Z4357,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1553,(R Z5462 u96 96),Z1553,Z1553⟩,⟨(R u109 Z2323 109),Z5858,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3012,(R Z7582 u28 28),Z3012,Z3012⟩⟩,⟨⟨Z981,(R (R Z4522 u96 96) u103 103),Z981,Z981⟩,⟨Z1835,Z5550,Z1835,Z1835⟩,⟨(R u113 Z2554 113),Z6164,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1206 24),Z4728,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u8 Z2034 8),Z5666,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2768,(R (R Z6628 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨Z1408,Z5407,Z1408,Z1408⟩,⟨Z2236,(R Z5767 u103 103),Z2236,Z2236⟩,⟨(R (R Z2892 u88 88) u128 128),Z7019,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4382,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5494 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2385 45),Z5956,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3041,(R (R (R Z7726 u28 28) u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨Z1005,(R Z4543 u96 96),Z1005,Z1005⟩,⟨Z1856,Z5575,Z1856,Z1856⟩,⟨(R u49 Z2591 49),(R (R Z6231 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1267 29),Z5330,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2082 u72 72) u112 112),Z5695,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2784,Z6692,Z2784,Z2784⟩⟩,⟨⟨(R u1 Z408 1),Z4264,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1471 29),(R Z5426 u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u42 Z2253 42),(R Z5792 u103 103),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u42 Z2958 42),(R (R Z7151 u64 64) u128 128),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨Z906,Z4424,Z906,Z906⟩,⟨(R Z1762 u106 106),(R Z5510 u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2506 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7797,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R Z1041 u88 88),Z4584,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1879 45),(R Z5593 u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2651,(R Z6408 u28 28),Z2651,Z2651⟩,Z3370⟩⟩,⟨⟨⟨Z141,Z3771,Z141,Z141⟩,⟨Z1337,Z5357,Z1337,Z1337⟩,⟨(R u42 Z2151 42),(R (R Z5717 u96 96) u103 103),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2818,Z6799,Z2818,Z2818⟩⟩,⟨⟨(R u78 Z502 78),Z4313,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1495 93),Z5444,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2298 45),Z5816,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2993 u106 106),(R (R (R Z7352 u28 28) u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z933,(R Z4494 u112 112),Z933,Z933⟩,⟨Z1819,Z5530,Z1819,Z1819⟩,⟨Z2522,Z6084,Z2522,Z2522⟩,Z3102⟩,⟨⟨Z1127,(R (R Z4631 u103 103) u112 112),Z1127,Z1127⟩,⟨Z1948,(R Z5620 u112 112),Z1948,Z1948⟩,⟨Z2672,(R Z6528 u28 28),Z2672,Z2672⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1190,(R Z4703 u112 112),Z1190,Z1190⟩,⟨Z1987,Z5650,Z1987,Z1987⟩,⟨Z2748,Z6592,Z2748,Z2748⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1380,(R Z5382 u103 103),Z1380,Z1380⟩,⟨Z2214,(R (R Z5745 u96 96) u112 112),Z2214,Z2214⟩,⟨(R u24 Z2856 24),(R (R Z6900 u64 64) u128 128),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4363,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1564 29),(R Z5473 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u42 Z2330 42) 45),(R Z5864 u112 112),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3023,Z7612,Z3023,Z3023⟩⟩,⟨⟨Z985,(R Z4531 u96 96),Z985,Z985⟩,⟨Z1840,Z5555,Z1840,Z1840⟩,⟨(R u113 Z2558 113),(R Z6192 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5314,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R u8 Z2040 8),Z5671,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2772,Z6644,Z2772,Z2772⟩⟩,⟨⟨(R u8 Z310 8),Z3880,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1412,(R Z5411 u112 112),Z1412,Z1412⟩,⟨Z2240,Z5777,Z2240,Z2240⟩,⟨(R u113 Z2928 113),Z7045,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4400,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5498,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2420 109),Z5980,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3045,(R (R Z7740 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨Z1023,(R Z4547 u96 96),Z1023,Z1023⟩,⟨Z1860,(R Z5579 u112 112),Z1860,Z1860⟩,⟨(R u113 Z2605 113),Z6260,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),Z5337,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 (R u42 Z2090 42) 45),(R Z5701 u112 112),(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨Z2795,(R (R Z6708 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z441 65),Z4274,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1475 29),Z5430,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u42 (R u12 Z2258 12) 42),Z5803,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨(R u42 Z2963 42),Z7209,(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨Z921,(R Z4428 u96 96),Z921,Z921⟩,⟨Z1786,(R Z5516 u112 112),Z1786,Z1786⟩,⟨(R u113 Z2510 113),Z6040,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3081,(R (R Z7807 u64 64) u128 128),Z3081,Z3081⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4592 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),(R Z5598 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2659,Z6432,Z2659,Z2659⟩,Z3403⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3794,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1344,Z5362,Z1344,Z1344⟩,⟨(R u42 Z2157 42),(R Z5722 u96 96),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z2831,(R (R Z6817 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z520 12),Z4322,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1502 29),(R Z5449 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2303 45),(R (R Z5828 u103 103) u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2997 u106 106),(R (R Z7387 u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z957,Z4500,Z957,Z957⟩,⟨Z1823,(R (R Z5534 u96 96) u103 103),Z1823,Z1823⟩,⟨(R u49 Z2526 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z1140,(R Z4640 u103 103),Z1140,Z1140⟩,⟨Z1960,(R (R Z5627 u103 103) u112 112),Z1960,Z1960⟩,⟨Z2677,Z6540,Z2677,Z2677⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3569,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1145 u88 88),(R Z4675 u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1967,(R Z5638 u112 112),Z1967,Z1967⟩,⟨Z2705,Z6556,Z2705,Z2705⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3813,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1350,(R (R Z5368 u96 96) u112 112),Z1350,Z1350⟩,⟨Z2189,(R (R Z5728 u96 96) u103 103),Z2189,Z2189⟩,⟨(R Z2838 u103 103),Z6840,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z554,Z4336,Z554,Z554⟩,⟨(R Z1526 u14 14),(R Z5454 u96 96),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u109 Z2314 109),(R Z5836 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3003,(R (R (R Z7521 u28 28) u64 64) u128 128),Z3003,Z3003⟩⟩,⟨⟨Z968,(R Z4514 u96 96),Z968,Z968⟩,⟨Z1828,(R Z5540 u96 96),Z1828,Z1828⟩,⟨(R u49 Z2531 49),Z6136,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1196 u88 88),Z4709,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2000,(R (R Z5655 u96 96) u103 103),Z2000,Z2000⟩,⟨Z2753,Z6608,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z281 78),Z3863,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1385 u28 28),Z5389,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2222,(R Z5750 u96 96),Z2222,Z2222⟩,⟨Z2872,(R Z6985 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4368,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1592 93),Z5480,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2337 45),Z5869,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3031,(R Z7705 u28 28),Z3031,Z3031⟩⟩,⟨⟨Z992,(R (R Z4536 u96 96) u112 112),Z992,Z992⟩,⟨Z1849,(R (R Z5561 u103 103) u112 112),Z1849,Z1849⟩,⟨(R u49 Z2578 49),Z6208,(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z5322 u112 112),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u8 Z2046 8),Z5678,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2777,Z6660,Z2777,Z2777⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3885,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R (R Z1460 u76 76) u96 96),Z5417,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u42 Z2245 42),(R Z5782 u112 112),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z2947,(R Z7120 u28 28),Z2947,Z2947⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4408,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u42 Z1729 42),Z5503,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6001,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3050,Z7751,Z3050,Z3050⟩⟩,⟨⟨Z1031,(R Z4552 u96 96),Z1031,Z1031⟩,⟨Z1865,Z5584,Z1865,Z1865⟩,⟨(R u113 Z2616 113),Z6284,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1327,Z5346,Z1327,Z1327⟩,⟨(R u109 Z2128 109),(R Z5708 u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2803,(R (R Z6730 u64 64) u128 128),Z2803,Z2803⟩⟩,⟨⟨Z459,(R Z4294 u112 112),Z459,Z459⟩,⟨(R u93 Z1485 93),Z5437,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2276,(R Z5808 u112 112),Z2276,Z2276⟩,⟨Z2973,Z7265,Z2973,Z2973⟩⟩,⟨⟨Z926,Z4464,Z926,Z926⟩,⟨Z1811,(R Z5521 u96 96),Z1811,Z1811⟩,⟨(R u113 Z2515 113),Z6061,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3092,(R (R Z7822 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z1095,Z4612,Z1095,Z1095⟩,⟨Z1931,(R Z5604 u96 96),Z1931,Z1931⟩,⟨Z2664,(R Z6496 u28 28),Z2664,Z2664⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1149 24),Z4687,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1973,(R Z5643 u112 112),Z1973,Z1973⟩,⟨(R u113 Z2719 113),(R (R Z6567 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3821,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1355,(R Z5372 u96 96),Z1355,Z1355⟩,⟨Z2203,(R (R Z5738 u96 96) u112 112),Z2203,Z2203⟩,⟨Z2843,Z6863,Z2843,Z2843⟩⟩,⟨⟨Z558,(R Z4352 u112 112),Z558,Z558⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5459 u96 96) u112 112),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2319 109),(R Z5855 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3008,(R (R Z7551 u64 64) u128 128),Z3008,Z3008⟩⟩,⟨⟨Z972,(R Z4518 u96 96),Z972,Z972⟩,⟨Z1832,(R Z5546 u112 112),Z1832,Z1832⟩,⟨(R u113 Z2551 113),Z6152,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1200,Z4720,Z1200,Z1200⟩,⟨Z2030,(R Z5660 u96 96),Z2030,Z2030⟩,⟨Z2762,Z6624,Z2762,Z2762⟩⟩,⟨⟨Z292,Z3873,Z292,Z292⟩,⟨Z1402,(R Z5403 u112 112),Z1402,Z1402⟩,⟨Z2230,Z5757,Z2230,Z2230⟩,⟨(R Z2889 u88 88),Z7009,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4377 u96 96),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5485 u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2382,Z5902,Z2382,Z2382⟩,⟨Z3035,(R Z7715 u28 28),Z3035,Z3035⟩⟩,⟨⟨Z999,(R Z4540 u96 96),Z999,Z999⟩,⟨Z1853,(R Z5565 u103 103),Z1853,Z1853⟩,⟨(R u49 Z2588 49),Z6224,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z88,Z3712,Z88,Z88⟩,⟨(R u24 Z1223 24),Z5326,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z5685 u103 103),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2781,Z6676,Z2781,Z2781⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4254,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R (R Z1465 u76 76) u96 96),Z5422,(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨Z2250,Z5788,Z2250,Z2250⟩,⟨Z2953,Z7145,Z2953,Z2953⟩⟩,⟨⟨Z901,Z4416,Z901,Z901⟩,⟨(R Z1759 u106 106),Z5507,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2490 49),Z6016,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3055,(R (R Z7775 u64 64) u128 128),Z3055,Z3055⟩⟩,⟨⟨(R Z1038 u88 88),Z4576,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1870,Z5589,Z1870,Z1870⟩,⟨Z2648,Z6380,Z2648,Z2648⟩,Z3363⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1333 u28 28),Z5351,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u42 Z2147 42),(R Z5714 u96 96),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2809,Z6777,Z2809,Z2809⟩⟩,⟨⟨(R u42 (R u12 Z474 12) 42),Z4304,(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,⟨(R u93 Z1490 93),Z5441,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2293 u76 76) u112 112),Z5813,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z2985,(R (R Z7286 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z930,(R Z4470 u96 96),Z930,Z930⟩,⟨Z1815,(R Z5527 u112 112),Z1815,Z1815⟩,⟨(R u113 Z2519 113),Z6073,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3099 u128 128),(R (R Z7832 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u24 Z1111 24),Z4620,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1943,Z5611,Z1943,Z1943⟩,⟨Z2668,(R Z6516 u28 28),Z2668,Z2668⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1167,(R Z4696 u112 112),Z1167,Z1167⟩,⟨Z1978,Z5647,Z1978,Z1978⟩,⟨Z2742,Z6576,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1359,Z5379,Z1359,Z1359⟩,⟨Z2210,(R Z5742 u96 96),Z2210,Z2210⟩,⟨(R u24 Z2850 24),(R (R Z6882 u64 64) u128 128),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u12 Z574 12),Z4358,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1554 29),(R Z5463 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2325 109),Z5859,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3016,(R (R (R Z7587 u28 28) u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨Z982,(R (R Z4523 u96 96) u103 103),Z982,Z982⟩,⟨Z1836,(R Z5551 u103 103),Z1836,Z1836⟩,⟨(R u113 Z2555 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4731,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u8 Z2037 8),(R Z5667 u112 112),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2769,Z6632,Z2769,Z2769⟩⟩,⟨⟨(R u8 Z303 8),Z3877,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1409,(R Z5408 u112 112),Z1409,Z1409⟩,⟨Z2237,(R Z5774 u112 112),Z2237,Z2237⟩,⟨(R u49 Z2895 49),(R (R Z7021 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z4386,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5495,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2393 45),Z5960,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3042,(R (R (R Z7731 u28 28) u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4544 u96 96),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1857,Z5576,Z1857,Z1857⟩,⟨(R u113 Z2602 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1281 93),Z5334,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,Z5697,Z2083,Z2083⟩,⟨Z2785,Z6696,Z2785,Z2785⟩⟩,⟨⟨Z429,Z4268,Z429,Z429⟩,⟨(R u29 Z1472 29),Z5427,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u42 Z2254 42),(R Z5793 u103 103),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z2959,(R (R Z7157 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z907,(R Z4425 u96 96),Z907,Z907⟩,⟨(R Z1763 u106 106),Z5512,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2507 113),Z6032,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7798,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z1042,Z4586,Z1042,Z1042⟩,⟨(R u45 Z1880 45),Z5594,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2652,Z6412,Z2652,Z2652⟩,Z3395⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3773,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1341,(R Z5358 u112 112),Z1341,Z1341⟩,⟨(R u42 Z2152 42),(R Z5719 u96 96),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z2820,(R (R Z6805 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4314,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1497 93),Z5445,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2299 45),(R Z5824 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2994,Z7370,Z2994,Z2994⟩⟩,⟨⟨Z934,(R Z4495 u112 112),Z934,Z934⟩,⟨Z1820,Z5531,Z1820,Z1820⟩,⟨(R u49 Z2523 49),Z6088,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3103 u128 128)⟩,⟨⟨Z1128,(R (R Z4632 u103 103) u112 112),Z1128,Z1128⟩,⟨Z1949,Z5621,Z1949,Z1949⟩,⟨Z2673,(R (R (R Z6532 u28 28) u64 64) u128 128),Z2673,Z2673⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3615,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1191,(R Z4704 u112 112),Z1191,Z1191⟩,⟨Z1989,Z5651,Z1989,Z1989⟩,⟨Z2749,Z6596,Z2749,Z2749⟩⟩,⟨⟨(R u8 Z250 8),Z3855,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R Z1381 u28 28),(R Z5385 u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2217,(R (R Z5746 u96 96) u112 112),Z2217,Z2217⟩,⟨(R u24 Z2859 24),Z6910,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4364,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1566 29),(R Z5476 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2331 45),(R Z5865 u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3026,(R (R Z7617 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨Z986,(R Z4532 u96 96),Z986,Z986⟩,⟨Z1844,Z5556,Z1844,Z1844⟩,⟨Z2574,Z6196,Z2574,Z2574⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5315,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2041,(R Z5672 u103 103),Z2041,Z2041⟩,⟨Z2773,Z6648,Z2773,Z2773⟩⟩,⟨⟨(R u79 Z340 79),Z3881,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1441,Z5412,Z1441,Z1441⟩,⟨Z2241,Z5778,Z2241,Z2241⟩,⟨(R u113 Z2933 113),Z7059,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4403 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5499 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z5988 u28 28),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3046,Z7741,Z3046,Z3046⟩⟩,⟨⟨Z1024,(R Z4548 u96 96),Z1024,Z1024⟩,⟨Z1861,(R Z5580 u112 112),Z1861,Z1861⟩,⟨(R u113 Z2612 113),Z6268,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),Z5338,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2095 45),Z5703,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2796,(R (R Z6712 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z446 65),Z4276,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1476 29),(R Z5432 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2259,Z5804,Z2259,Z2259⟩,⟨Z2964,(R Z7240 u28 28),Z2964,Z2964⟩⟩,⟨⟨Z922,(R Z4449 u112 112),Z922,Z922⟩,⟨Z1788,Z5517,Z1788,Z1788⟩,⟨(R u113 Z2511 113),Z6048,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3082,(R (R Z7811 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R u93 Z1077 93),Z4599,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1917 109),(R Z5599 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2660,Z6436,Z2660,Z2660⟩,Z3432⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3797,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1345,(R Z5363 u96 96),Z1345,Z1345⟩,⟨(R u42 Z2158 42),(R Z5723 u96 96),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R Z2834 u103 103),(R Z6831 u28 28),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z521 12),Z4324,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1504 29),Z5450,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2305 45),(R (R Z5830 u103 103) u112 112),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z2998 u106 106),(R Z7490 u28 28),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z959,Z4504,Z959,Z959⟩,⟨Z1824,(R Z5536 u96 96),Z1824,Z1824⟩,⟨(R u49 Z2527 49),Z6108,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z1141,(R Z4643 u103 103),Z1141,Z1141⟩,⟨Z1962,(R Z5628 u103 103),Z1962,Z1962⟩,⟨Z2678,Z6541,Z2678,Z2678⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3570,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1146,Z4679,Z1146,Z1146⟩,⟨Z1969,Z5639,Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z6560,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3816,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1351,(R Z5369 u96 96),Z1351,Z1351⟩,⟨Z2197,(R (R Z5729 u96 96) u103 103),Z2197,Z2197⟩,⟨(R Z2839 u103 103),(R (R Z6847 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4338 u103 103),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1531 93),(R Z5455 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2315 109),(R Z5837 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3004,(R (R Z7545 u64 64) u128 128),Z3004,Z3004⟩⟩,⟨⟨Z969,(R Z4515 u96 96),Z969,Z969⟩,⟨Z1829,(R Z5541 u96 96),Z1829,Z1829⟩,⟨(R u49 Z2532 49),Z6140,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1197 u88 88),Z4712,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2001,(R Z5657 u96 96),Z2001,Z2001⟩,⟨Z2754,Z6612,Z2754,Z2754⟩⟩,⟨⟨(R u78 Z282 78),Z3864,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1394,(R (R Z5392 u103 103) u112 112),Z1394,Z1394⟩,⟨Z2223,(R Z5751 u96 96),Z2223,Z2223⟩,⟨Z2878,(R Z6987 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4369,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5482 u103 103),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2363 109),Z5870,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3032,(R Z7710 u28 28),Z3032,Z3032⟩⟩,⟨⟨Z993,(R Z4537 u96 96),Z993,Z993⟩,⟨Z1850,(R Z5562 u103 103),Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z6212,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1219 24),Z5323,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u8 Z2048 8),Z5679,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2778,Z6664,Z2778,Z2778⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3886,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R (R Z1462 u76 76) u96 96),Z5418,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u42 (R u12 Z2246 12) 42),Z5784,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R u42 Z2949 42),(R Z7121 u28 28),(R u42 Z2949 42),(R u42 Z2949 42)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4412,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u42 Z1730 42),Z5504,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6004,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3051,(R (R Z7753 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z1035,Z4566,Z1035,Z1035⟩,⟨Z1866,Z5585,Z1866,Z1866⟩,⟨(R u113 Z2617 113),Z6288,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1328 u28 28),(R Z5347 u112 112),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2133 u106 106),(R (R Z5709 u96 96) u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2804,(R Z6737 u28 28),Z2804,Z2804⟩⟩,⟨⟨(R u12 Z462 12),(R Z4296 u112 112),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1486 93),(R Z5438 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5810 u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z2976,(R (R Z7271 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z927,Z4467,Z927,Z927⟩,⟨(R Z1812 u103 103),Z5523,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2516 113),Z6064,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3093,(R (R Z7826 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u24 Z1099 24),Z4615,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1936,(R Z5605 u96 96),Z1936,Z1936⟩,⟨Z2665,(R Z6504 u28 28),Z2665,Z2665⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3577,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1154 24),Z4688,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1974,(R Z5644 u112 112),Z1974,Z1974⟩,⟨Z2731,(R (R Z6568 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z218,Z3823,Z218,Z218⟩,⟨Z1356,Z5373,Z1356,Z1356⟩,⟨Z2204,(R Z5739 u96 96),Z2204,Z2204⟩,⟨(R u24 Z2844 24),(R (R Z6868 u64 64) u128 128),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z562 u76 76),Z4354,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1535 93),(R Z5460 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2320 109),(R Z5856 u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3009,(R (R Z7556 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨Z979,(R Z4520 u96 96),Z979,Z979⟩,⟨Z1833,Z5547,Z1833,Z1833⟩,⟨(R u113 Z2552 113),Z6156,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1203 24),Z4724,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2032,(R Z5661 u96 96),Z2032,Z2032⟩,⟨Z2763,(R (R Z6625 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u78 Z293 78),Z3874,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1406,Z5404,Z1406,Z1406⟩,⟨Z2231,(R (R Z5763 u103 103) u112 112),Z2231,Z2231⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7015 u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4378 u96 96),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1659,(R Z5486 u103 103),Z1659,Z1659⟩,⟨(R u45 Z2383 45),Z5938,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3037,(R (R (R Z7717 u28 28) u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4541 u96 96),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1854,Z5573,Z1854,Z1854⟩,⟨(R u49 Z2589 49),Z6228,(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,Z5328,Z1254,Z1254⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R Z5686 u103 103),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2782,Z6680,Z2782,Z2782⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4256,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u29 Z1468 29),(R Z5423 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2251 12),(R Z5790 u103 103),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u42 Z2956 42),Z7146,(R u42 Z2956 42),(R u42 Z2956 42)⟩⟩,⟨⟨Z904,Z4418,Z904,Z904⟩,⟨(R Z1760 u106 106),Z5508,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2499 49),Z6020,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3060,(R (R Z7781 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨Z1039,Z4578,Z1039,Z1039⟩,⟨Z1871,(R Z5590 u103 103),Z1871,Z1871⟩,⟨Z2649,Z6384,Z2649,Z2649⟩,Z3366⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1335,(R Z5352 u96 96),Z1335,Z1335⟩,⟨(R u42 Z2149 42),(R Z5715 u96 96),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z2815,(R (R Z6778 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z4308,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R u93 Z1492 93),Z5442,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z5814,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z2987,(R (R Z7291 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z931,(R Z4471 u96 96),Z931,Z931⟩,⟨(R Z1817 u103 103),Z5528,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2520 113),Z6076,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3100 u128 128),(R (R Z7842 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1114,(R Z4627 u103 103),Z1114,Z1114⟩,⟨Z1945,(R Z5612 u112 112),Z1945,Z1945⟩,⟨Z2669,(R Z6520 u28 28),Z2669,Z2669⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3602,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1186,(R Z4699 u112 112),Z1186,Z1186⟩,⟨Z1983,Z5648,Z1983,Z1983⟩,⟨Z2743,Z6584,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z233 65),Z3843,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1360,Z5380,Z1360,Z1360⟩,⟨Z2211,(R (R Z5743 u96 96) u112 112),Z2211,Z2211⟩,⟨Z2852,(R (R Z6883 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u12 Z580 12),Z4360,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1555 29),Z5464,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5862,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3017,Z7605,Z3017,Z3017⟩⟩,⟨⟨Z983,(R (R Z4524 u96 96) u103 103),Z983,Z983⟩,⟨Z1837,Z5553,Z1837,Z1837⟩,⟨(R u113 Z2556 113),Z6172,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1208 24),Z4732,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2038,Z5668,Z2038,Z2038⟩,⟨Z2770,Z6636,Z2770,Z2770⟩⟩,⟨⟨(R u8 Z304 8),Z3878,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1410,(R Z5409 u112 112),Z1410,Z1410⟩,⟨Z2238,Z5775,Z2238,Z2238⟩,⟨(R u113 Z2921 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4392 u103 103),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5496,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2394 45),Z5964,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3043,(R (R (R Z7732 u28 28) u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨Z1017,(R Z4545 u96 96),Z1017,Z1017⟩,⟨Z1858,(R Z5577 u112 112),Z1858,Z1858⟩,⟨(R u113 Z2603 113),(R Z6252 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),(R Z5335 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z5698 u112 112),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2786,(R (R Z6700 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z434 65),(R Z4270 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1473 29),Z5428,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u42 (R u12 Z2255 12) 42),(R Z5794 u103 103),(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨Z2961,(R (R Z7171 u64 64) u128 128),Z2961,Z2961⟩⟩,⟨⟨Z908,(R Z4426 u96 96),Z908,Z908⟩,⟨Z1765,(R Z5513 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2508 113),Z6033,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7801,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u29 Z1050 29),Z4587,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u45 Z1886 45),Z5596,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2653,Z6424,Z2653,Z2653⟩,Z3399⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3774,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1342,Z5359,Z1342,Z1342⟩,⟨(R u42 Z2153 42),(R (R Z5720 u96 96) u112 112),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z2822,(R Z6807 u28 28),Z2822,Z2822⟩⟩,⟨⟨Z512,Z4318,Z512,Z512⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5446 u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2301 45),(R Z5826 u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2995 u106 106),(R (R Z7376 u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z936,(R Z4496 u112 112),Z936,Z936⟩,⟨Z1821,(R Z5532 u96 96),Z1821,Z1821⟩,⟨(R u49 Z2524 49),Z6092,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3104 u128 128)⟩,⟨⟨Z1131,(R Z4636 u103 103),Z1131,Z1131⟩,⟨Z1953,Z5623,Z1953,Z1953⟩,⟨Z2674,Z6533,Z2674,Z2674⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1192,(R Z4706 u112 112),Z1192,Z1192⟩,⟨Z1996,Z5652,Z1996,Z1996⟩,⟨Z2750,(R (R Z6600 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R u8 Z251 8),Z3856,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R Z1382 u28 28),Z5386,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2218,(R Z5747 u96 96),Z2218,Z2218⟩,⟨(R Z2861 u64 64),(R Z6948 u28 28),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4365,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1568 29),Z5477,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2332 45),(R Z5866 u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3028,(R (R Z7631 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨Z988,(R (R Z4533 u96 96) u112 112),Z988,Z988⟩,⟨Z1845,Z5557,Z1845,Z1845⟩,⟨Z2575,Z6200,Z2575,Z2575⟩,Z3228⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5316 u96 96),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u8 Z2043 8),(R Z5675 u112 112),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2774,(R (R Z6649 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u79 Z343 79),Z3882,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1443,Z5413,Z1443,Z1443⟩,⟨Z2242,(R Z5779 u112 112),Z2242,Z2242⟩,⟨(R u113 Z2934 113),(R (R Z7094 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4404 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5500 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5989,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3047,(R (R Z7747 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z1025,(R Z4549 u96 96),Z1025,Z1025⟩,⟨Z1862,Z5581,Z1862,Z1862⟩,⟨(R u113 Z2613 113),Z6272,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1299 93),Z5339,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2096 45),Z5704,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2797,Z6713,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z447 65),Z4277,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1478 29),Z5433,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u12 Z2260 12),Z5805,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u42 Z2965 42),(R (R (R Z7247 u28 28) u64 64) u128 128),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨Z923,(R Z4451 u112 112),Z923,Z923⟩,⟨Z1789,Z5518,Z1789,Z1789⟩,⟨(R u113 Z2512 113),Z6049,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3086,(R (R Z7814 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4603 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),(R (R Z5600 u96 96) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2661,Z6440,Z2661,Z2661⟩,Z3433⟩⟩,⟨⟨⟨Z177,Z3799,Z177,Z177⟩,⟨Z1347,(R Z5364 u96 96),Z1347,Z1347⟩,⟨(R u42 Z2159 42),(R Z5724 u96 96),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z2835,(R Z6832 u28 28),Z2835,Z2835⟩⟩,⟨⟨(R u12 Z522 12),(R Z4325 u96 96),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1505 29),Z5451,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2306 45),(R Z5833 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2999,Z7494,Z2999,Z2999⟩⟩,⟨⟨Z960,Z4508,Z960,Z960⟩,⟨Z1825,(R (R Z5537 u96 96) u112 112),Z1825,Z1825⟩,⟨(R u49 Z2528 49),Z6120,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R Z1142 u88 88),(R Z4644 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1963,(R Z5629 u103 103),Z1963,Z1963⟩,⟨Z2679,Z6544,Z2679,Z2679⟩,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34441 ok34441)
