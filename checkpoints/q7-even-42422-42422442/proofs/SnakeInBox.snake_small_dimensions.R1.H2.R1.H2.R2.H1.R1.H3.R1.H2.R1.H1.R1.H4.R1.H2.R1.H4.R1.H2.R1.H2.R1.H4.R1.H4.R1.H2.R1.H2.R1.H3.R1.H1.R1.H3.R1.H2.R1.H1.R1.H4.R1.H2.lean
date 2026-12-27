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
private def s25674 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864785690750451747) (lf 134154915053656) (lf 57349)) (node (lf 368681) (lf 9371954888128416448552) (lf 368681) (lf 368681)) (node (lf 135804116066455) (lf 9150593976835685220424) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727597867123) (lf 9076689873965052117004) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 109960357789828) (lf 1135017070347386952) (lf 109960357789828) (lf 109960357789828)) (node (lf 1482925) (lf 131952938975276) (lf 1482925) (lf 1482925)) (node (lf 17114603743) (lf 9372026971011221946454) (lf 17114603743) (lf 17114603743)) (node (lf 1121531563521933528) (lf 7305793440084505690132) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5838921751) (lf 7895981168451274506268) (lf 5838921751) (lf 5838921751)) (node (lf 57730333745221) (lf 9150666020136072118318) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 9002749773083725561864) (lf 1892455) (lf 1892455)) (node (lf 3473719) (lf 891813892295540772) (lf 3473719) (lf 3473719))) (node (node (lf 100616656707719) (lf 9150548916650155622428) (lf 100616656707719) (lf 100616656707719)) (node (lf 8707854107422429315212) (lf 9150503894947532996662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792429645) (lf 6124958620587021942796) (lf 68726792429645) (lf 68726792429645)) (node (lf 3482023) (lf 14497022040) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 1135001675037114412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1387172460461588500) (lf 98967589650476) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8120967257) (lf 136353133035596) (lf 8120967257) (lf 8120967257)) (node (lf 2023543) (lf 828743704826249230) (lf 2023543) (lf 2023543))) (node (node (lf 42334217805837) (lf 138551552344142) (lf 42334217805837) (lf 42334217805837)) (node (lf 565315) (lf 9372062976718496792620) (lf 565315) (lf 565315)) (node (lf 123709890961617) (lf 828739306377019400) (lf 123709890961617) (lf 123709890961617)) (node (lf 14093884496544902398014) (lf 9002983966861419020308) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 153937533632520) (lf 810733700068573212) (lf 153937533632520) (lf 153937533632520)) (node (lf 119310502125705) (lf 7527172400960118521908) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 1044936277747367944) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 118758262374436) (lf 3260741) (lf 3260741))) (node (node (lf 7046766601) (lf 7379472340983537303592) (lf 7046766601) (lf 7046766601)) (node (lf 5436465225) (lf 9371954895824997842998) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007368016167084) (lf 8559955859918876213260) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3506557) (lf 8781587035567761784900) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11074117765) (lf 1135014320561684532) (lf 11074117765) (lf 11074117765)) (node (lf 11437512784544503480342) (lf 864785691690139692) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 778315) (lf 15033172046) (lf 778315) (lf 778315)) (node (lf 136905775440087) (lf 12349194254) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 11745222795) (lf 17046986878) (lf 11745222795) (lf 11745222795)) (node (lf 1026932878649893058) (lf 7896071250339426730030) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990887) (lf 8707502788712033533960) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 891813891356016662) (lf 3514795) (lf 3514795))) (node (node (lf 15033958556) (lf 105563585773596) (lf 15033958556) (lf 15033958556)) (node (lf 8560262142083443769480) (lf 1008905279020580916) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404873) (lf 8560181037701221892104) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178833) (lf 108862791794726) (lf 3178833) (lf 3178833))) (node (node (lf 3154485291) (lf 8264952085320225423400) (lf 3154485291) (lf 3154485291)) (node (lf 123159329734856) (lf 1008911876090347584) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507192058031) (lf 828752500785184780) (lf 132507192058031) (lf 132507192058031)) (node (lf 878301993364799516) (lf 9002947965552190685254) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 11208302727) (lf 12886237248) (lf 11208302727) (lf 11208302727)) (node (lf 136902151184565) (lf 112161729380396) (lf 136902151184565) (lf 136902151184565)) (node (lf 6241755165) (lf 136353804124246) (lf 6241755165) (lf 6241755165)) (node (lf 66528440393833) (lf 129751902421006) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161207443) (lf 1144052856904466556) (lf 14161207443) (lf 14161207443)) (node (lf 8486466154191170060422) (lf 1008901980485697582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 81372987424776) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 7969930271034297679894) (lf 3260709) (lf 3260709))) (node (node (lf 99517145063557) (lf 9371864809538799108124) (lf 99517145063557) (lf 99517145063557)) (node (lf 130306155323595) (lf 9371954894725486215220) (lf 130306155323595) (lf 130306155323595)) (node (lf 9150634525732254580904) (lf 9076770936559321677832) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3514795) (lf 13154844740) (lf 3514795) (lf 3514795))) (node (node (lf 3154436111) (lf 112161460944936) (lf 3154436111) (lf 3154436111)) (node (lf 65426780905495) (lf 9150593972437638709312) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 972878683977744396) (lf 132507192107241) (lf 132507192107241)) (node (lf 1135014318951071772) (lf 9076770976141740277840) (lf 1135014318951071772) (lf 1135014318951071772))))) (node (node (node (node (lf 1204357) (lf 918841537910636588) (lf 130857453863016) (lf 1204357)) (node (lf 532521) (lf 7527055302971760164908) (lf 532521) (lf 532521)) (node (lf 9076770979996205891734) (lf 9298276015816687157320) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13724936103172250681444) (lf 9076734909961325903884) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 109962438189188) (lf 1080976068271767619) (lf 109962438189188) (lf 109962438189188)) (node (lf 2072749) (lf 8265105209906579554348) (lf 2072749) (lf 2072749)) (node (lf 2089183) (lf 9298240000213807661152) (lf 2089183) (lf 2089183)) (node (lf 1121530463204868280) (lf 9076680871163843870740) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12282159239) (lf 9297933718055750565916) (lf 12282159239) (lf 12282159239)) (node (lf 48933703852041) (lf 9372080992216517935150) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274535) (lf 7231871349203642138632) (lf 7047274535) (lf 7047274535)) (node (lf 3440955) (lf 7305793448880598712356) (lf 3440955) (lf 3440955))) (node (node (lf 8486322021408760414342) (lf 9150593952646429409308) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 61028197523471) (lf 1008906378532208694) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091627) (lf 7674485122781442850828) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342711) (lf 15973417070) (lf 3342711) (lf 3342711)))) (node (node (node (lf 4630585349) (lf 13087653934) (lf 4630585349) (lf 4630585349)) (node (lf 101716973625493) (lf 9150395803058917769260) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930391) (lf 9150548943038434689100) (lf 136904298930391) (lf 136904298930391)) (node (lf 69826975260759) (lf 7969669057857863204878) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 112711552835717) (lf 14362894422) (lf 112711552835717) (lf 112711552835717)) (node (lf 1614019) (lf 7896017207143898185774) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 7969624018563054534664) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 17114775774) (lf 9076843000750429503508) (lf 17114775774) (lf 17114775774))) (node (node (lf 10478164980977407000588) (lf 8855247889082935050268) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 114912455598217) (lf 9150485879449511854132) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 12349145096) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 882806693175001126) (lf 3211591) (lf 3211591))) (node (node (lf 101716168335497) (lf 7895981175048344272936) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436448841) (lf 109964048269376) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007367613317292) (lf 9076464693983683182604) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3408255) (lf 8560262135479863541828) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221798021) (lf 13087719478) (lf 13221798021) (lf 13221798021)) (node (lf 135801968320663) (lf 8855301941074556616748) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827037) (lf 17046683726) (lf 1827037) (lf 1827037)) (node (lf 140204310421687) (lf 107761669537806) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 122893) (lf 1080981571400237142) (lf 122893) (lf 122893)) (node (lf 1026932878448541828) (lf 9298023799943902789678) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925315) (lf 6051198663690790535176) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 1062950677196406806) (lf 3408153) (lf 3408153))) (node (node (lf 417827) (lf 7527172387765978988572) (lf 417827) (lf 417827)) (node (lf 15772262603) (lf 117659824472116) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388489) (lf 108860778528776) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211609) (lf 9076770953051996094502) (lf 3211609) (lf 3211609))) (node (node (lf 59926403964965) (lf 9371765736944066543656) (lf 59926403964965) (lf 59926403964965)) (node (lf 5839151123) (lf 1144019866924728384) (lf 5839151123) (lf 5839151123)) (node (lf 1144046262788374758) (lf 8707601870102859120652) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 107212853329948) (lf 9002983994349209714758) (lf 107212853329948) (lf 107212853329948)))) (node (node (node (lf 11208417415) (lf 963877535526600768) (lf 11208417415) (lf 11208417415)) (node (lf 1116998273120780468) (lf 9150503889449974857772) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101304989) (lf 138553498501216) (lf 15101304989) (lf 15101304989)) (node (lf 1693419988264583256) (lf 82473304375316) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3557007381) (lf 7895963154052764991516) (lf 3557007381) (lf 3557007381)) (node (lf 48933166964805) (lf 1144009971320078382) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778560549) (lf 7969669054559328321544) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 9076770944255903072278) (lf 3211559) (lf 3211559))) (node (node (lf 8412490009117514285188) (lf 1080949679992717340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130305886871693) (lf 7527136373262611120182) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 9076842994153359736840) (lf 16040960235) (lf 16040960235)) (node (lf 3260771) (lf 1062958376059502662) (lf 3260771) (lf 3260771))) (node (node (lf 91277957943849737030778894) (lf 1080956277062484008) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103367511432038939215052822) (lf 9298239982621621616704) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1085498367919587536) (lf 12349177868) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 878297596123529256) (lf 9076843033735778336848) (lf 878297596123529256) (lf 878297596123529256))))) (node (node (node (node (lf 1204359) (lf 13087637548) (lf 135255768875116) (lf 1204359)) (node (lf 11216124835161132335144) (lf 8264925065921484406828) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 53332287348809) (lf 1008918473160114252) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104933028069) (lf 9076770938758344933388) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624270987) (lf 1144026468625399884) (lf 13624270987) (lf 13624270987)) (node (lf 4362592303) (lf 9371909854331165917228) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 9298276037806919712880) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347548) (lf 8560181044298291658772) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1543675913) (lf 7527055294175667142684) (lf 1543675913) (lf 1543675913)) (node (lf 99135754527527676485861384) (lf 7527136372163099492404) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7986798663) (lf 8707610875103090622472) (lf 7986798663) (lf 7986798663)) (node (lf 3408193) (lf 8707755005684329529380) (lf 3408193) (lf 3408193))) (node (node (lf 22542605918217) (lf 9298239962830412316700) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465358) (lf 136351656640566) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091621) (lf 5534689831825006821388) (lf 139104396091621) (lf 139104396091621)) (node (lf 3539321) (lf 7969885260326791331908) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483200005) (lf 1144021519413788718) (lf 2483200005) (lf 2483200005)) (node (lf 1098979476296204436) (lf 7527091331768779194412) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136354476007638) (lf 9298167931624653324364) (lf 136354476007638) (lf 136354476007638)) (node (lf 69826975031351) (lf 828753600431046670) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 918828891447050372) (lf 16107724912) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1613893) (lf 7896026214343152943150) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 76974940848136) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 828752501456273430) (lf 3195139) (lf 3195139))) (node (node (lf 1286293) (lf 100066027552796) (lf 1286293) (lf 1286293)) (node (lf 128107668971721) (lf 112162266251316) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642313) (lf 8560172030501967134728) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457353) (lf 12349390886) (lf 3457353) (lf 3457353))) (node (node (lf 128105521160357) (lf 7084333443002902364200) (lf 128105521160357) (lf 128105521160357)) (node (lf 6510223433) (lf 918839882334961728) (lf 6510223433) (lf 6510223433)) (node (lf 69826438324303) (lf 7231799293808627335180) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539327) (lf 9076843027138708570180) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4764803079) (lf 1135014320695902262) (lf 4764803079) (lf 4764803079)) (node (lf 1107986675685179542) (lf 7527172396562072010796) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1827019) (lf 1117015860944044110) (lf 1827019) (lf 1827019)) (node (lf 140204310192311) (lf 9076689875064563744782) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 663567) (lf 1080987068958376032) (lf 663567) (lf 663567)) (node (lf 98531217821732469624815622) (lf 9150485876150976970798) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1597603) (lf 7305577260705321746440) (lf 1597603) (lf 1597603)) (node (lf 3391773) (lf 7305793441184017317910) (lf 3391773) (lf 3391773))) (node (node (lf 29140078370853) (lf 9371846795140289593372) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 139650057355316) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 8781587002582412951560) (lf 128108474212521) (lf 128108474212521)) (node (lf 3490139) (lf 130853024677926) (lf 3490139) (lf 3490139))) (node (node (lf 59926403915789) (lf 105564391079976) (lf 59926403915789) (lf 59926403915789)) (node (lf 1089988771729391762) (lf 136352327729216) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129856946281) (lf 7674593209172499939340) (lf 62129856946281) (lf 62129856946281)) (node (lf 963856087935901724) (lf 9076843028238220197958) (lf 963856087935901724) (lf 963856087935901724)))) (node (node (node (lf 1122313) (lf 1135014321366990912) (lf 1122313) (lf 1122313)) (node (lf 516147) (lf 963864884029276204) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 139654083887216) (lf 1826911) (lf 1826911)) (node (lf 136905775554745) (lf 8560036929110215540756) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 98966516703378) (lf 6420241642551826022428) (lf 98966516703378) (lf 98966516703378)) (node (lf 57729796874311) (lf 8265105211006091182126) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 82472499068936) (lf 15638241445) (lf 15638241445)) (node (lf 3457325) (lf 127553416003606) (lf 3457325) (lf 3457325))) (node (node (lf 30239724216359) (lf 117658213859356) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306960629957) (lf 9150449851752004452406) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 9003083039456151584776) (lf 1941613) (lf 1941613)) (node (lf 3211625) (lf 1044949475108126800) (lf 3211625) (lf 3211625))) (node (node (lf 15973343374) (lf 138549740404776) (lf 15973343374) (lf 15973343374)) (node (lf 122610110881943) (lf 112163608428616) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507124957392) (lf 8560172032700990390284) (lf 132507124957392) (lf 132507124957392)) (node (lf 1008898686447255592) (lf 134154378182736) (lf 1008898686447255592) (lf 1008898686447255592))))) (node (node (node (node (lf 1335435) (lf 1080971124496269356) (lf 1335435) (lf 1335435)) (node (lf 64324987297813) (lf 9371729710346070769708) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401673) (lf 1144026463994495052) (lf 5973401673) (lf 5973401673)) (node (lf 1135043461982863540) (lf 127552744914956) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5167489035) (lf 117653516173379) (lf 5167489035) (lf 5167489035)) (node (lf 8523341871) (lf 9371954890327439704108) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401323098192) (lf 936857579513495579) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 16980549869) (lf 8560226080294565445652) (lf 16980549869) (lf 16980549869))) (node (node (lf 153933104447496) (lf 8855220867485170778140) (lf 153933104447496) (lf 153933104447496)) (node (lf 110514274869385) (lf 8265006135112823734324) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 882806691161735176) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 8560262117887677497380) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241161) (lf 9372080982320913285148) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750412365) (lf 9371909859828724056118) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091565) (lf 7231790286609372577804) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391869) (lf 108864805060676) (lf 3391869) (lf 3391869)))) (node (node (node (lf 10000343173) (lf 12080930868) (lf 10000343173) (lf 10000343173)) (node (lf 11437260579116744491030) (lf 9297978762848117375020) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 778333) (lf 9372026965513663807564) (lf 778333) (lf 778333)) (node (lf 136905775538359) (lf 936849887092932622) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (node (lf 11953940561512599404548) (lf 7379562416274619760686) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990885) (lf 7305550239107557474312) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 7305658333195195957270) (lf 3350935) (lf 3350935))) (node (node (lf 14899396750) (lf 9297978754052024352796) (lf 14899396750) (lf 14899396750)) (node (lf 8560262142083443769540) (lf 9298077846437966217268) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751456828358694338600) (lf 9076680864566774104072) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3539277) (lf 8560172046994641551398) (lf 3539277) (lf 3539277))) (node (node (lf 1044936279962468516) (lf 8855220874082240544808) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 123709085556937) (lf 9150503900445091135552) (lf 123709085556937) (lf 123709085556937)) (node (lf 110620845065368920025317422) (lf 8559964867118130970636) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 774704902311346204) (lf 7969930297422576746566) (lf 774704902311346204) (lf 774704902311346204)))) (node (node (node (lf 4764917767) (lf 918841539252813888) (lf 4764917767) (lf 4764917767)) (node (lf 136901614297269) (lf 8855337969871575646252) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510321741) (lf 1135043453861691470) (lf 6510321741) (lf 6510321741)) (node (lf 9150697582724241866934) (lf 114358739402766) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 663561) (lf 1144046259834699888) (lf 663561) (lf 663561)) (node (lf 127008023044231) (lf 9298077843139431333934) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852597349) (lf 8707529810309797806088) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 107762206408726) (lf 3522845) (lf 3522845))) (node (node (lf 88255274414894044026257412) (lf 8265060165114212745244) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 59928551661581) (lf 9371909858729212428340) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835670185) (lf 8560262102494514708488) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408225) (lf 972885284000301124) (lf 3408225) (lf 3408225))) (node (node (lf 130303739076749) (lf 9298023796645367906344) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106488855) (lf 9150548936441364922432) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129722695761) (lf 91268860657676) (lf 62129722695761) (lf 62129722695761)) (node (lf 1080971123422527516) (lf 134153707094086) (lf 1080971123422527516) (lf 1080971123422527516)))) (node (node (node (lf 4899282953) (lf 13422362691) (lf 4899282953) (lf 4899282953)) (node (lf 1581237) (lf 1135001672419491884) (lf 1581237) (lf 1581237)) (node (lf 6376054863) (lf 9298167937122211463254) (lf 6376054863) (lf 6376054863)) (node (lf 136905641238745) (lf 936849887495585812) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3691175955) (lf 7379472334386467536924) (lf 3691175955) (lf 3691175955)) (node (lf 57729259986953) (lf 8855446057362144362542) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 7305649318299359805448) (lf 16443547845) (lf 16443547845)) (node (lf 3424565) (lf 828753601907441700) (lf 3424565) (lf 3424565))) (node (node (lf 88859811120682653817520134) (lf 138548935098396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898132676) (lf 918834384776822838) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930661) (lf 135249057988616) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309933) (lf 1044953873154637912) (lf 3309933) (lf 3309933))) (node (node (lf 7583686701) (lf 9371909852132142661672) (lf 7583686701) (lf 7583686701)) (node (lf 135804116164807) (lf 136352864600136) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662547) (lf 7674737324360576057356) (lf 16443662547) (lf 16443662547)) (node (lf 1144021519011135528) (lf 127557845188696) (lf 1144021519011135528) (lf 1144021519011135528)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878307491996762156) (lf 135254426697816) (lf 77978150488493595035746308)) (node (lf 532525) (lf 9372062974519473537064) (lf 532525) (lf 532525)) (node (lf 9076798002144061571270) (lf 9298167929425630068808) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329415221) (lf 108861046964236) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 900812293645844612) (lf 112163272900684) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1482909) (lf 136350985551916) (lf 1482909) (lf 1482909)) (node (lf 1843423) (lf 9372062999808240975958) (lf 1843423) (lf 1843423)) (node (lf 1121531563521933496) (lf 7674728321559367811092) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12282159251) (lf 8264916049926136627228) (lf 12282159251) (lf 12282159251)) (node (lf 48933166948361) (lf 9298239972726016966702) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449944167) (lf 9076536749378697986056) (lf 7449944167) (lf 7449944167)) (node (lf 3506487) (lf 972878685588357156) (lf 3506487) (lf 3506487))) (node (node (lf 127004935774343) (lf 9298122869240100470812) (lf 127004935774343) (lf 127004935774343)) (node (lf 8707854109071898083468) (lf 9298077847537477845046) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792233005) (lf 828740406157099020) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277173) (lf 1108013064030961768) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1089541) (lf 1135014320024813612) (lf 1089541) (lf 1089541)) (node (lf 12416622757) (lf 7896017206044386557996) (lf 12416622757) (lf 12416622757)) (node (lf 8120901705) (lf 138552156323916) (lf 8120901705) (lf 8120901705)) (node (lf 69827109511255) (lf 9002677718788222386190) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 112710479093899) (lf 139646433083459) (lf 112710479093899) (lf 112710479093899)) (node (lf 581699) (lf 9372080991117006307372) (lf 581699) (lf 581699)) (node (lf 15101305049) (lf 7231754255613330292744) (lf 15101305049) (lf 15101305049)) (node (lf 14093884496544365527102) (lf 9076770943156391444500) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 237595) (lf 98966515908636) (lf 237595) (lf 237595)) (node (lf 128106595147913) (lf 900818886755680308) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 1062950676256882696) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 8707908128071660404772) (lf 3293509) (lf 3293509))) (node (node (lf 101716168335525) (lf 7527046293573482151976) (lf 101716168335525) (lf 101716168335525)) (node (lf 62128917192783) (lf 9372026953419035902006) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855504637150434525356) (lf 8707529812508821061644) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3539325) (lf 9002947964452679057476) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13221601413) (lf 1144021519816441908) (lf 13221601413) (lf 13221601413)) (node (lf 101717107859607) (lf 105564659515436) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007711) (lf 16107044942) (lf 1007711) (lf 1007711)) (node (lf 136905775440055) (lf 7305793436785970806798) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11745222791) (lf 17046683715) (lf 11745222791) (lf 11745222791)) (node (lf 918844288368394372) (lf 8265006131814288850990) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892547) (lf 9076437670186895654920) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 936849887629803542) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 7896071240443822080028) (lf 303139) (lf 303139)) (node (lf 8560262142083443753096) (lf 1080962874132250676) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404841) (lf 8707754990291166740488) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211601) (lf 8560226090190170095654) (lf 3211601) (lf 3211601))) (node (node (lf 1417261) (lf 8264961092519480180776) (lf 1417261) (lf 1417261)) (node (lf 131955422757064) (lf 1080969471202017344) (lf 131955422757064) (lf 131955422757064)) (node (lf 140203907735727) (lf 7305649320498383061004) (lf 140203907735727) (lf 140203907735727)) (node (lf 878307490923020316) (lf 9076734941847163109446) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 13355786375) (lf 12885450816) (lf 13355786375) (lf 13355786375)) (node (lf 136901614280873) (lf 7896125292435443646508) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389369885) (lf 138552827412566) (lf 8389369885) (lf 8389369885)) (node (lf 66528440393817) (lf 135249460641806) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 115458788458643) (lf 6346436651858344083484) (lf 115458788458643) (lf 115458788458643)) (node (lf 1035945575395639430) (lf 1080959575597367342) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 828744803935240200) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 8560226081394077073430) (lf 3309861) (lf 3309861))) (node (node (lf 125905424130181) (lf 10469621788) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912724082829) (lf 9298239976024551850036) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579047833768) (lf 118756383326216) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3539297) (lf 936857586492899398) (lf 3539297) (lf 3539297))) (node (node (lf 7449468967) (lf 8265060171711282511912) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 9298167925027583557696) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107217) (lf 1044936278015803404) (lf 132507192107217) (lf 132507192107217)) (node (lf 1144021518205829148) (lf 118761215164496) (lf 1144021518205829148) (lf 1144021518205829148))))) (node (node (node (node (lf 1335429) (lf 94568939372588) (lf 134155988795496) (lf 1335429)) (node (lf 7583834153) (lf 783720898397323308) (lf 7583834153) (lf 7583834153)) (node (lf 9076798002144061472918) (lf 9372062992111659581512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724918087124272316468) (lf 114358605185036) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1006739467) (lf 1080976073842098252) (lf 1006739467) (lf 1006739467)) (node (lf 2072733) (lf 8855401020266358947884) (lf 2072733) (lf 2072733)) (node (lf 1843297) (lf 9372026976508780085344) (lf 1843297) (lf 1843297)) (node (lf 1024123) (lf 107762072190996) (lf 1024123) (lf 1024123))) (node (node (lf 14429642887) (lf 9371720694350722990108) (lf 14429642887) (lf 14429642887)) (node (lf 57729796874249) (lf 7527091336166825705524) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986864231) (lf 7674593206973476683784) (lf 7986864231) (lf 7986864231)) (node (lf 3506491) (lf 8560172045895129923620) (lf 3506491) (lf 3506491))) (node (node (lf 8486322024707295297670) (lf 9298167905236374257692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465414) (lf 1080963973643878454) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873101) (lf 7969633027961332547596) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375481) (lf 16376070260) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1409392645) (lf 963865983540813870) (lf 1409392645) (lf 1409392645)) (node (lf 134702591025317) (lf 9297969755648862617644) (lf 134702591025317) (lf 134702591025317)) (node (lf 136903762043081) (lf 9298122895628379537484) (lf 136903762043081) (lf 136903762043081)) (node (lf 69826975260727) (lf 9076473702282449567758) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 112711552966797) (lf 15033172035) (lf 112711552966797) (lf 112711552966797)) (node (lf 1630403) (lf 8264952088618760306734) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 8559919828922833928200) (lf 843877) (lf 843877)) (node (lf 17114710238) (lf 127553281785876) (lf 17114710238) (lf 17114710238))) (node (node (lf 1279072873654468628) (lf 9297969746852769595420) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 128107668906181) (lf 9298059832039456702516) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 7305793433487435923464) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293511) (lf 891813892429758502) (lf 3293511) (lf 3293511))) (node (node (lf 128105521160359) (lf 8264916056523206393896) (lf 128105521160359) (lf 128105521160359)) (node (lf 62128917192781) (lf 9150485886046581620800) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 81373255860236) (lf 1957999) (lf 1957999)) (node (lf 3441023) (lf 9076770969544670511172) (lf 3441023) (lf 3441023)))) (node (node (node (lf 7231862348606289805445) (lf 963870386754863158) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101167352037526) (lf 9150449846254446313516) (lf 101167352037526) (lf 101167352037526)) (node (lf 1810643) (lf 1080981565829988430) (lf 1810643) (lf 1810643)) (node (lf 135805995245751) (lf 7674737325460087685134) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5435940877) (lf 1135024766928781398) (lf 5435940877) (lf 5435940877)) (node (lf 1630279) (lf 9371810776238875213870) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 6124985639985762959368) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 1098979474215436310) (lf 3424537) (lf 3424537))) (node (node (lf 1351843) (lf 900805692616146972) (lf 1351843) (lf 1351843)) (node (lf 13758980235) (lf 123157382692916) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388457) (lf 7969930263337716285448) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277145) (lf 118758396592166) (lf 3277145) (lf 3277145))) (node (node (lf 3020201997) (lf 7379562412976084877352) (lf 3020201997) (lf 3020201997)) (node (lf 16309215443) (lf 117660629778496) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 90169349013516) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 10940022812) (lf 9076770970644182138950) (lf 10940022812) (lf 10940022812)))) (node (node (node (lf 13355901063) (lf 1008911876090257472) (lf 13355901063) (lf 13355901063)) (node (lf 1116994424628740264) (lf 9298077842039919706156) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 16980353229) (lf 139653010145376) (lf 16980353229) (lf 16980353229)) (node (lf 1693419988264484952) (lf 7969732111551181389844) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 3556941829) (lf 8264898035527627112476) (lf 3556941829) (lf 3556941829)) (node (lf 57729259987013) (lf 117659421818926) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 8559964864919107715080) (lf 15906709733) (lf 15906709733)) (node (lf 3260711) (lf 118757322850326) (lf 3260711) (lf 3260711))) (node (node (lf 8412526037914533249156) (lf 1116978477548552220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306155323589) (lf 105565330604086) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 127552476479496) (lf 15906726091) (lf 15906726091)) (node (lf 3309923) (lf 1107994372333289542) (lf 3309923) (lf 3309923))) (node (node (lf 131403384938639) (lf 123156577386536) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748167) (lf 9298276011418640646208) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507124990184) (lf 7305793435686459179020) (lf 132507124990184) (lf 132507124990184)) (node (lf 810740302842593320) (lf 127557308317776) (lf 810740302842593320) (lf 810740302842593320))))) (node (node (node (node (lf 1335431) (lf 963864884028997667) (lf 1335431) (lf 1335431)) (node (lf 3691421747) (lf 8855220876281263800364) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 1080976068271784012) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641205941) (lf 118756651761676) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 111060205011083) (lf 639011) (lf 111060205011083) (lf 111060205011083)) (node (lf 8523358271) (lf 8855446056262632734764) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 9372081028500401651824) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1711436586065756268) (lf 9076689878363098628116) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972877333) (lf 783712102304301084) (lf 5972877333) (lf 5972877333)) (node (lf 114912455614661) (lf 864790089736650804) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798631) (lf 9002758780282980319240) (lf 7986798631) (lf 7986798631)) (node (lf 3440961) (lf 9002902910864219226148) (lf 3440961) (lf 3440961))) (node (node (lf 57727112241189) (lf 9372026939125384740892) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929432590) (lf 139650191573046) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823949) (lf 6051198665889813790732) (lf 132507057823949) (lf 132507057823949)) (node (lf 3187075) (lf 8560181070686570725444) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 878307492533633076) (lf 4630683653) (lf 4630683653)) (node (lf 1499191) (lf 100067101294636) (lf 1499191) (lf 1499191)) (node (lf 136354006221000) (lf 9371954907919625748556) (lf 136354006221000) (lf 136354006221000)) (node (lf 113038991888536552793096246) (lf 91268994875406) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 918828892453707914) (lf 16644333688) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11953940561512800755778) (lf 8264961095818015064110) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 106994141370981130044981282) (lf 6051171642093026263048) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 7305649325995941199894) (lf 3219847) (lf 3219847))) (node (node (lf 1286285) (lf 7896026204447548293148) (lf 1286285) (lf 1286285)) (node (lf 119311039013001) (lf 7896125296833490157620) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751488355205487820872) (lf 8707745983091911983112) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3391821) (lf 7305793449980110340134) (lf 3391821) (lf 3391821))) (node (node (lf 128104447385737) (lf 7379481348182792060968) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965257) (lf 112163071557696) (lf 7583965257) (lf 7583965257)) (node (lf 69826438291535) (lf 7305586270103599759372) (lf 69826438291535) (lf 69826438291535)) (node (lf 756694358065217564) (lf 127556503011396) (lf 756694358065217564) (lf 756694358065217564)))) (node (node (node (lf 2617368583) (lf 1144021519950659638) (lf 2617368583) (lf 2617368583)) (node (lf 135252212498582) (lf 900814488709169196) (lf 135252212498582) (lf 135252212498582)) (node (lf 1728715) (lf 1135030259721961550) (lf 1728715) (lf 1728715)) (node (lf 9372063017957968363734) (lf 108861181181966) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 106505) (lf 1117015860944044099) (lf 106505) (lf 106505)) (node (lf 98531217821735768159698950) (lf 918829986730311726) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8929278100447367282850) (lf 7674512142180183867400) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 7674728322658879438870) (lf 3440925) (lf 3440925))) (node (node (lf 88253503491431971867082756) (lf 918820091125661724) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 59928820162629) (lf 8265105214304626065460) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803273) (lf 9002947931467330224136) (lf 136905372803273) (lf 136905372803273)) (node (lf 3539291) (lf 135251071254566) (lf 3539291) (lf 3539291))) (node (node (lf 11068532857727317475340) (lf 7896071247040891846696) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1761367) (lf 138551351017536) (lf 1761367) (lf 1761367)) (node (lf 7584211053) (lf 7969741114352389636108) (lf 7584211053) (lf 7584211053)) (node (lf 963877533110681628) (lf 127556637229126) (lf 963877533110681628) (lf 963877533110681628)))) (node (node (node (lf 73733) (lf 1144019866924638272) (lf 73733) (lf 73733)) (node (lf 516123) (lf 1008900880974069804) (lf 516123) (lf 516123)) (node (lf 6510338135) (lf 138555109113976) (lf 6510338135) (lf 6510338135)) (node (lf 136905775456473) (lf 91269397528596) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 98966046916740) (lf 6641602571436743295004) (lf 98966046916740) (lf 98966046916740)) (node (lf 44535120453641) (lf 9150548926545760272430) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 6125057697579801018376) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 130851950936086) (lf 3359023) (lf 3359023))) (node (node (lf 88858040197222780681601030) (lf 123155772080156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793800333) (lf 9298023804341949300790) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930667) (lf 9076870015751124008968) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260777) (lf 1098992670636671056) (lf 3260777) (lf 3260777))) (node (node (lf 130853629116558) (lf 139649252048936) (lf 130853629116558) (lf 130853629116558)) (node (lf 135804250415303) (lf 13422411848) (lf 135804250415303) (lf 135804250415303)) (node (lf 132506990739664) (lf 8707745985290935238668) (lf 132506990739664) (lf 132506990739664)) (node (lf 1008913530189774888) (lf 135253889826896) (lf 1008913530189774888) (lf 1008913530189774888))))) (node (node (node (node (lf 1597579) (lf 1116987273641295907) (lf 1597579) (lf 1597579)) (node (lf 1387137825643986964) (lf 7084360466799689891884) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8120901719) (lf 117661435084876) (lf 8120901719) (lf 8120901719)) (node (lf 1117027414004498612) (lf 129751768203276) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3020136461) (lf 117660831105102) (lf 3020136461) (lf 3020136461)) (node (lf 1581121) (lf 9298239971626505338924) (lf 1581121) (lf 1581121)) (node (lf 123710025179345) (lf 5239505895649074839560) (lf 123710025179345) (lf 123710025179345)) (node (lf 139104597410012) (lf 9002947938064399990804) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1261056275651919880) (lf 9150368772665060474908) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 128107132035271) (lf 8855301945472603127860) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 891813890416492552) (lf 15638257863) (lf 15638257863)) (node (lf 3178821) (lf 8707836070477622345764) (lf 3178821) (lf 3178821))) (node (node (lf 2751766537) (lf 6420241649148895789096) (lf 2751766537) (lf 2751766537)) (node (lf 62127843434573) (lf 8855446061760190873654) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057627309) (lf 7305577262904345001996) (lf 132507057627309) (lf 132507057627309)) (node (lf 3416479) (lf 7969930296323065118788) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074084997) (lf 12080144436) (lf 11074084997) (lf 11074084997)) (node (lf 11437512784544503578662) (lf 9371765739143089799212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 761939) (lf 9372062994310682837068) (lf 761939) (lf 761939)) (node (lf 140204444672231) (lf 972878684111962126) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 3154239499) (lf 16912449603) (lf 3154239499) (lf 3154239499)) (node (lf 125907840344261) (lf 7527136368864564609070) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 7674485120582419595272) (lf 1876163) (lf 1876163)) (node (lf 3416479) (lf 8560036930209727168534) (lf 3416479) (lf 3416479))) (node (node (lf 1581213) (lf 9371765730346996776988) (lf 1581213) (lf 1581213)) (node (lf 7969930299079227113608) (lf 9371864822732938641460) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205487591464) (lf 107761266884616) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359055) (lf 107763280150566) (lf 3359055) (lf 3359055))) (node (node (lf 1044928033423917192) (lf 9297942731852075089960) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132505178579145) (lf 9298077853035035983936) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735787) (lf 9076473701182937939980) (lf 140203907735787) (lf 140203907735787)) (node (lf 878296495806578716) (lf 8560226107782356140102) (lf 878296495806578716) (lf 878296495806578716)))) (node (node (node (lf 4765048839) (lf 105558351306816) (lf 4765048839) (lf 4765048839)) (node (lf 106115288719529) (lf 9150485875051465343020) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389402717) (lf 1144052852273938510) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957162926262) (lf 9076770939857856561166) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1225023080049508360) (lf 1135043458626453624) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1035945575462789314) (lf 9371864819434403758126) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258181) (lf 8781316786604770230280) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 7674737329858134196246) (lf 3178789) (lf 3178789))) (node (node (lf 99517413531813) (lf 8855355975473992138780) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344237589254090412032012) (lf 8855446060660679245876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063176) (lf 8707836055084459556872) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440993) (lf 1044942878038360132) (lf 3440993) (lf 3440993))) (node (node (lf 15906218125) (lf 109962437656616) (lf 15906218125) (lf 15906218125)) (node (lf 65426915254295) (lf 9298122889031309770816) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584194665) (lf 882806691430170636) (lf 7584194665) (lf 7584194665)) (node (lf 1116982328255512604) (lf 135253218738246) (lf 1116982328255512604) (lf 1116982328255512604)))) (node (node (node (lf 110512261111943) (lf 13423370312) (lf 110512261111943) (lf 110512261111943)) (node (lf 1581229) (lf 1144008871808450604) (lf 1581229) (lf 1581229)) (node (lf 8523604055) (lf 9371954913417183887446) (lf 8523604055) (lf 8523604055)) (node (lf 136905641238713) (lf 1044936278552674324) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5838659603) (lf 7527046286976412385308) (lf 5838659603) (lf 5838659603)) (node (lf 48933703852101) (lf 9150593962542034059310) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547813) (lf 7969732104954111623176) (lf 16443547813) (lf 16443547813)) (node (lf 3359031) (lf 7305658340891777351716) (lf 3359031) (lf 3359031))) (node (node (lf 100617059377319) (lf 139648446742556) (lf 100617059377319) (lf 100617059377319)) (node (lf 8117504253868195217548) (lf 7896125297933001785398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930637) (lf 5460875833932270125068) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244399) (lf 1071975470918910040) (lf 3244399) (lf 3244399))) (node (node (lf 385065) (lf 8855446054063609479208) (lf 385065) (lf 385065)) (node (lf 118211661586583) (lf 138551887888456) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880275) (lf 7969885229540465754124) (lf 16577880275) (lf 16577880275)) (node (lf 878297596391964716) (lf 129756868477016) (lf 878297596391964716) (lf 878297596391964716)))))) (node (node (node (node (node (lf 1106053) (lf 918828887084204067) (lf 9003074085033454960744) (lf 1106053)) (node (lf 7583834157) (lf 6715398563727063498796) (lf 7583834157) (lf 7583834157)) (node (lf 8191327264458147414166) (lf 9150666034429723279432) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727597867061) (lf 8560226075896518934540) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 900812293645844612) (lf 13690830915) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 2072757) (lf 138550008840236) (lf 2072757) (lf 2072757)) (node (lf 17114587351) (lf 9372081014206750490710) (lf 17114587351) (lf 17114587351)) (node (lf 1121531563521802424) (lf 7969876226739257507860) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14429642899) (lf 8855211860285916020764) (lf 14429642899) (lf 14429642899)) (node (lf 57729259970569) (lf 9372026949020989390894) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 90169080578056) (lf 7986815079) (lf 7986815079)) (node (lf 3359035) (lf 1044936279626416164) (lf 3359035) (lf 3359035))) (node (node (lf 100617059360903) (lf 9371909845535072895004) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028331806791) (lf 9371864823832450269238) (lf 61028331806791) (lf 61028331806791)) (node (lf 110016824881924623630630988) (lf 7231763265011608305676) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3252619) (lf 15570763880) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 1144021519279570988) (lf 872488965) (lf 872488965)) (node (lf 12416622741) (lf 8264952087519248678956) (lf 12416622741) (lf 12416622741)) (node (lf 12691900407449987498056) (lf 139651667968076) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 69827109511223) (lf 828744804337893390) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 95118293049477) (lf 139651063988302) (lf 95118293049477) (lf 95118293049477)) (node (lf 614467) (lf 7379508373079091216430) (lf 614467) (lf 614467)) (node (lf 15101305041) (lf 7305541231908302716936) (lf 15101305041) (lf 15101305041)) (node (lf 115457101795695841518534718) (lf 118757188632596) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1286173) (lf 7896017197248293535772) (lf 1286173) (lf 1286173)) (node (lf 119311039013061) (lf 109963242962996) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781959) (lf 1098979473275912200) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 127554355527716) (lf 3342661) (lf 3342661))) (node (node (lf 92919941079177) (lf 774711500119310376) (lf 92919941079177) (lf 92919941079177)) (node (lf 6510223439) (lf 9298276005921082507318) (lf 6510223439) (lf 6510223439)) (node (lf 9298240007368015970476) (lf 8781316788803793485836) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3359103) (lf 9076734940747651481668) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074183301) (lf 878307492667850806) (lf 11074183301) (lf 11074183301)) (node (lf 135802102669479) (lf 7896071249239915102252) (lf 135802102669479) (lf 135802102669479)) (node (lf 680011) (lf 16643981390) (lf 680011) (lf 680011)) (node (lf 136905775308983) (lf 7674728318260832927758) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 95667109314694) (lf 17047249022) (lf 95667109314694) (lf 95667109314694)) (node (lf 8412634141899923931268) (lf 8855301942174068244526) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 78074452492296) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 972878684648833046) (lf 3408145) (lf 3408145))) (node (node (lf 319523) (lf 8855301932278463594524) (lf 319523) (lf 319523)) (node (lf 5302231115) (lf 1116991671688085556) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915945) (lf 9002902895471056437256) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359063) (lf 114360350015526) (lf 3359063) (lf 3359063))) (node (node (lf 3020251173) (lf 8855256902879259574312) (lf 3020251173) (lf 3020251173)) (node (lf 131956429430988) (lf 1116998268757852224) (lf 131956429430988) (lf 131956429430988)) (node (lf 140203773485231) (lf 7969732107153134878732) (lf 140203773485231) (lf 140203773485231)) (node (lf 900827138327379996) (lf 114362497499206) (lf 900827138327379996) (lf 900827138327379996)))) (node (node (node (lf 11208351879) (lf 13087801408) (lf 11208351879) (lf 11208351879)) (node (lf 136902151184553) (lf 8265060173910305767468) (lf 136902151184553) (lf 136902151184553)) (node (lf 15101305037) (lf 131956428636256) (lf 15101305037) (lf 15101305037)) (node (lf 66528440295513) (lf 7674521155976508391444) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1220629) (lf 7084306414808068325404) (lf 1220629) (lf 1220629)) (node (lf 1646665) (lf 1116988373153202222) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 7231799291609604079624) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 9076734915458884042774) (lf 3326245) (lf 3326245))) (node (node (lf 6641602578041397330052) (lf 963856087936253980) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 130305886871749) (lf 9298276004821570879540) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052578913616040) (lf 8707908112678497615880) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3162467) (lf 972886383511928902) (lf 3162467) (lf 3162467))) (node (node (lf 7449468943) (lf 11274928168) (lf 7449468943) (lf 7449468943)) (node (lf 103366625961301253300994070) (lf 9371954901322555981888) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192074449) (lf 1062950676525318156) (lf 132507192074449) (lf 132507192074449)) (node (lf 774711505823563816) (lf 8707908152260916215888) (lf 774711505823563816) (lf 774711505823563816))))) (node (node (node (node (lf 1597573) (lf 11544059948) (lf 135255500439656) (lf 1597573)) (node (lf 925737) (lf 95669054717996) (lf 925737) (lf 925737)) (node (lf 9076798001593970114710) (lf 9372081006510169096264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028083) (lf 8560262104693537964044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9597722763) (lf 1117004870861127756) (lf 9597722763) (lf 9597722763)) (node (lf 1135012671294636188) (lf 9150548925446248644652) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 53332690018385) (lf 9372063005305799114848) (lf 53332690018385) (lf 53332690018385)) (node (lf 1040507) (lf 7674737328758622568468) (lf 1040507) (lf 1040507))) (node (node (lf 14429905047) (lf 6715398554930970476572) (lf 14429905047) (lf 14429905047)) (node (lf 57730333745161) (lf 8264961099116549947444) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927751) (lf 7969741112153366380552) (lf 7449927751) (lf 7449927751)) (node (lf 3350935) (lf 107763145932836) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 9371954881531346681884) (lf 1384489) (lf 1384489)) (node (lf 100948774286038799349235726) (lf 123157516910646) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873069) (lf 8707502790911056789516) (lf 132507057873069) (lf 132507057873069)) (node (lf 3424633) (lf 16510287990) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483134469) (lf 1008901980485607470) (lf 2483134469) (lf 2483134469)) (node (lf 134702591025301) (lf 9371756731943835041836) (lf 134702591025301) (lf 134702591025301)) (node (lf 136904298930377) (lf 9371909871923351961676) (lf 136904298930377) (lf 136904298930377)) (node (lf 69826975162455) (lf 82472901722126) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 774704907278172292) (lf 15033983072) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1663171) (lf 7084369475098456277038) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 8707493781512778776584) (lf 876647) (lf 876647)) (node (lf 140204243271902) (lf 134150351650836) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1279072873654468620) (lf 9371756723147742019612) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 119310502109321) (lf 9371846808334429126708) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 7674728314962298044424) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 936849888703545382) (lf 3342663) (lf 3342663))) (node (node (lf 128104447402121) (lf 8855211866882985787432) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223437) (lf 9298059838636526469184) (lf 6510223437) (lf 6510223437)) (node (lf 69826572574799) (lf 6051207673089068548108) (lf 69826572574799) (lf 69826572574799)) (node (lf 3473791) (lf 118760409858116) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1105927) (lf 1008906378532118582) (lf 1105927) (lf 1105927)) (node (lf 135252279746726) (lf 9298023798844391161900) (lf 135252279746726) (lf 135252279746726)) (node (lf 1810635) (lf 1135024762163740750) (lf 1810635) (lf 1810635)) (node (lf 140204310323415) (lf 7969885230639977381902) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 122889) (lf 1080987066810892384) (lf 122889) (lf 122889)) (node (lf 47834058006599) (lf 109962840309806) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 828743704423596040) (lf 1990851) (lf 1990851)) (node (lf 3522841) (lf 1107986673470193686) (lf 3522841) (lf 3522841))) (node (node (lf 1368227) (lf 109961632350236) (lf 1368227) (lf 1368227)) (node (lf 15772246155) (lf 131953475846196) (lf 15772246155) (lf 15772246155)) (node (lf 136904835899593) (lf 8560226073697495678984) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391835) (lf 8707908129171172032550) (lf 3391835) (lf 3391835))) (node (node (lf 7315234853) (lf 7527136365566029725736) (lf 7315234853) (lf 7315234853)) (node (lf 14430134419) (lf 123158187999296) (lf 14430134419) (lf 14430134419)) (node (lf 1144045712696983726) (lf 7231871351402665394188) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 10469531676) (lf 118760544075846) (lf 10469531676) (lf 10469531676)))) (node (node (node (lf 13356032135) (lf 1080971125838446656) (lf 13356032135) (lf 13356032135)) (node (lf 1116998273120780456) (lf 9371864818334892130348) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 14832738461) (lf 136355548954736) (lf 14832738461) (lf 14832738461)) (node (lf 136905775554793) (lf 90169885884436) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 810733704834072708) (lf 8855193845887406506012) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 40136939708425) (lf 123156980039726) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 8707538817509052563464) (lf 16443580645) (lf 16443580645)) (node (lf 3309863) (lf 8707908120375079010326) (lf 3309863) (lf 3309863))) (node (node (lf 8412526040113556504708) (lf 1134992876326469660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724033677) (lf 7896071254737473241142) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 9003074032256896827400) (lf 16040943819) (lf 16040943819)) (node (lf 3342691) (lf 13289062470) (lf 3342691) (lf 3342691))) (node (node (lf 11745411214) (lf 131952670539816) (lf 11745411214) (lf 11745411214)) (node (lf 119311441748119) (lf 9372062987713613070400) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367919587536) (lf 7674728317161321299980) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 878307491728326696) (lf 129756331606096) (lf 878307491728326696) (lf 878307491728326696))))) (node (node (node (node (lf 1597575) (lf 1008900885470511148) (lf 1597575) (lf 1597575)) (node (lf 1482805) (lf 9150368781461153497132) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 1117004865827618892) (lf 6510288983) (lf 6510288983)) (node (lf 1135043461982863588) (lf 8707908114877520871436) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1155085) (lf 639043) (lf 1155085) (lf 1155085)) (node (lf 4228309039) (lf 9150593961442522431532) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 9372081032898448162936) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1711436586065756252) (lf 108861583835156) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 5972877321) (lf 95667980976156) (lf 5972877321) (lf 5972877321)) (node (lf 119310502125765) (lf 105565196386356) (lf 119310502125765) (lf 119310502125765)) (node (lf 6912794663) (lf 9076545756577952743432) (lf 6912794663) (lf 6912794663)) (node (lf 3506497) (lf 108862657576996) (lf 3506497) (lf 3506497))) (node (node (lf 2751782921) (lf 9298275991627431346204) (lf 2751782921) (lf 2751782921)) (node (lf 1712209) (lf 8265105215404137693238) (lf 1712209) (lf 1712209)) (node (lf 132507057823917) (lf 6124985642184786214924) (lf 132507057823917) (lf 132507057823917)) (node (lf 3219847) (lf 9002902928456405270596) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 900818886352986164) (lf 4630814725) (lf 4630814725)) (node (lf 65424633258007) (lf 7896026213243641315372) (lf 65424633258007) (lf 65424633258007)) (node (lf 1117015867454570696) (lf 9150666036628746534988) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140204444672243) (lf 882806691564388366) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7527046286980775231620) (lf 16643981379) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97926681079912863791333380) (lf 9297978763947629002798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 828740405888663560) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 90170020102166) (lf 3293443) (lf 3293443))) (node (node (lf 1237135) (lf 8264961085922410414108) (lf 1237135) (lf 1237135)) (node (lf 128107132035209) (lf 8265060178308352278580) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487820840) (lf 8781532959386884407304) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457357) (lf 7674728331454972461094) (lf 3457357) (lf 3457357))) (node (node (lf 128105521160329) (lf 95668786282536) (lf 128105521160329) (lf 128105521160329)) (node (lf 7584096337) (lf 7896125303430559924288) (lf 7584096337) (lf 7584096337)) (node (lf 69826438094895) (lf 7674521151578461880332) (lf 69826438094895) (lf 69826438094895)) (node (lf 878294296783290396) (lf 129755526299716) (lf 878294296783290396) (lf 878294296783290396)))) (node (node (node (lf 4764852231) (lf 900825489529700416) (lf 4764852231) (lf 4764852231)) (node (lf 106115288719541) (lf 109962706092076) (lf 106115288719541) (lf 106115288719541)) (node (lf 122060556353738) (lf 1144037459110920270) (lf 122060556353738) (lf 122060556353738)) (node (lf 9372063017957968363702) (lf 8560226076996030562318) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 5435924489) (lf 1144037459110920259) (lf 5435924489) (lf 5435924489)) (node (lf 127008023060679) (lf 112161863598126) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 7969660047360073564168) (lf 1876069) (lf 1876069)) (node (lf 3473693) (lf 8560172038198548529174) (lf 3473693) (lf 3473693))) (node (node (lf 88255274378863047984037892) (lf 112160655638556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 8855401024664405458996) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803241) (lf 9076734907762302648328) (lf 136905372803241) (lf 136905372803241)) (node (lf 3318163) (lf 891820490707484740) (lf 3318163) (lf 3318163))) (node (node (lf 11611185293) (lf 8265006128515753967656) (lf 11611185293) (lf 11611185293)) (node (lf 52232775720983) (lf 139650862661696) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856913489) (lf 8560036924712169029644) (lf 62129856913489) (lf 62129856913489)) (node (lf 1080949679992365084) (lf 129755660517446) (lf 1080949679992365084) (lf 1080949679992365084)))) (node (node (node (lf 335881) (lf 1144021520621748288) (lf 335881) (lf 335881)) (node (lf 1007679) (lf 1080958476085739564) (lf 1007679) (lf 1007679)) (node (lf 6510338127) (lf 139654620758136) (lf 6510338127) (lf 6510338127)) (node (lf 136905775456441) (lf 882806691967041556) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 98966516703364) (lf 6715389547731715719196) (lf 98966516703364) (lf 98966516703364)) (node (lf 57730333745223) (lf 9298122879135705120814) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 828752500516749320) (lf 15906676933) (lf 15906676933)) (node (lf 3326257) (lf 134150485868566) (lf 3326257) (lf 3326257))) (node (node (lf 88859811120685952419553314) (lf 131951865233436) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 130305886822541) (lf 9371810780636921724982) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 130851011411976) (lf 68726792478797) (lf 68726792478797)) (node (lf 3195245) (lf 1107999869891428432) (lf 3195245) (lf 3195245))) (node (node (lf 4362461229) (lf 8265105207707556298792) (lf 4362461229) (lf 4362461229)) (node (lf 119311441649815) (lf 123158724870216) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913395) (lf 9076680866765797359628) (lf 7986913395) (lf 7986913395)) (node (lf 1080971124227833896) (lf 8707908156658962727000) (lf 1080971124227833896) (lf 1080971124227833896))))) (node (node (node (node (lf 1335443) (lf 1116987276527599660) (lf 1335443) (lf 1335443)) (node (lf 1387172460461703204) (lf 7379508371979579588652) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769417) (lf 123158993305676) (lf 66526963769417) (lf 66526963769417)) (node (lf 1135041812513980596) (lf 130851279847436) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5167620109) (lf 136347495546947) (lf 5167620109) (lf 5167620109)) (node (lf 21475369022) (lf 9372026947921477763116) (lf 21475369022) (lf 21475369022)) (node (lf 15101321433) (lf 5460866824533992112136) (lf 15101321433) (lf 15101321433)) (node (lf 2089087) (lf 114359142055956) (lf 2089087) (lf 2089087))) (node (node (lf 153937533648916) (lf 9297942725255005323292) (lf 153937533648916) (lf 153937533648916)) (node (lf 114912455614601) (lf 9298023803242437673012) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 936849886690279432) (lf 15638257831) (lf 15638257831)) (node (lf 3195205) (lf 9002983975657512042532) (lf 3195205) (lf 3195205))) (node (node (lf 7046766629) (lf 6641602578033813061672) (lf 7046766629) (lf 7046766629)) (node (lf 5436465229) (lf 9150593966940080570422) (lf 5436465229) (lf 5436465229)) (node (lf 130307497500845) (lf 7674512144379207122956) (lf 130307497500845) (lf 130307497500845)) (node (lf 3441021) (lf 8560226106682844512324) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221568645) (lf 13087703092) (lf 13221568645) (lf 13221568645)) (node (lf 11437512784544503578646) (lf 7379562415175108132908) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761931) (lf 9372081008709192351820) (lf 761931) (lf 761931)) (node (lf 140204444672215) (lf 1044936278150021134) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 5301723147) (lf 16913031292) (lf 5301723147) (lf 5301723147)) (node (lf 112713432342661) (lf 864786791201767470) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 7969633025762309292040) (lf 1876131) (lf 1876131)) (node (lf 3449251) (lf 91269531746326) (lf 3449251) (lf 3449251))) (node (node (lf 1843357) (lf 7379562406379015110684) (lf 1843357) (lf 1843357)) (node (lf 8560226109437932765320) (lf 12080234548) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205353373736) (lf 7674737322161552801800) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408207) (lf 7674737338654227218470) (lf 3408207) (lf 3408207))) (node (node (lf 1044936279962468488) (lf 7379508369780556333096) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 132506252353741) (lf 12885540928) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090799) (lf 82472767504396) (lf 132507192090799) (lf 132507192090799)) (node (lf 878297595318222876) (lf 8707800060372300988486) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 9597689991) (lf 107215269249088) (lf 9597689991) (lf 9597689991)) (node (lf 136902151184567) (lf 9371846803936382615596) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321693) (lf 123159664394326) (lf 6510321693) (lf 6510321693)) (node (lf 9372058511608756486326) (lf 118756785979406) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10134659219) (lf 1144050657881211000) (lf 10134659219) (lf 10134659219)) (node (lf 963880284776317062) (lf 11677581358) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047258149) (lf 9002677715489687502856) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 8560181045397803286550) (lf 3195173) (lf 3195173))) (node (node (lf 95119098552453) (lf 9150503880653881835548) (lf 95119098552453) (lf 95119098552453)) (node (lf 100344827939109294114947084) (lf 9150593965840568942644) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063144) (lf 8781623031379431981064) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473761) (lf 1071964475802632260) (lf 3473761) (lf 3473761))) (node (node (lf 129753983254668) (lf 8265042157312772997160) (lf 129753983254668) (lf 129753983254668)) (node (lf 65426781003847) (lf 9371909865326282195008) (lf 65426781003847) (lf 65426781003847)) (node (lf 7584194641) (lf 891813890684928012) (lf 7584194641) (lf 7584194641)) (node (lf 1116999920441557020) (lf 8560262142076933308496) (lf 1116999920441557020) (lf 1116999920441557020)))) (node (node (node (lf 110512261111941) (lf 1080973874818842696) (lf 110512261111941) (lf 110512261111941)) (node (lf 1581213) (lf 117659287601196) (lf 1581213) (lf 1581213)) (node (lf 8523604047) (lf 9150666042126304673878) (lf 8523604047) (lf 8523604047)) (node (lf 136905641107641) (lf 1098979474081218580) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3691175943) (lf 774704903049543708) (lf 3691175943) (lf 3691175943)) (node (lf 57729796874309) (lf 9298167915131978907694) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 8707601867903835865096) (lf 15369543845) (lf 15369543845)) (node (lf 3408183) (lf 8707610890496253411364) (lf 3408183) (lf 3408183))) (node (node (lf 96218610196615) (lf 8265105201110486532124) (lf 96218610196615) (lf 96218610196615)) (node (lf 8707800064226900869260) (lf 8265060179407863906358) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930605) (lf 5534662810227242549260) (lf 68727060930605) (lf 68727060930605)) (node (lf 3285391) (lf 1098997068683182168) (lf 3285391) (lf 3285391))) (node (node (lf 532527) (lf 9150593959243499175976) (lf 532527) (lf 532527)) (node (lf 135804116164759) (lf 139651399532616) (lf 135804116164759) (lf 135804116164759)) (node (lf 135256306770130) (lf 8560181039900245147660) (lf 135256306770130) (lf 135256306770130)) (node (lf 810742501865848876) (lf 9003083083436616695896) (lf 810742501865848876) (lf 810742501865848876)))))) (node (node (node (node (node (lf 1138821) (lf 918828892922937388) (lf 129757942218856) (lf 1138821)) (node (lf 925741) (lf 7084333445201925619756) (lf 925741) (lf 925741)) (node (lf 9076798002144061571222) (lf 9298239987019668127816) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329300533) (lf 8707800028486463782924) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 109962438189190) (lf 13691805772) (lf 109962438189190) (lf 109962438189190)) (node (lf 1417373) (lf 139649520484396) (lf 1417373) (lf 1417373)) (node (lf 1827031) (lf 9150666047623862812768) (lf 1827031) (lf 1827031)) (node (lf 1121531562716496056) (lf 8560172037099036901396) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 118209782145171) (lf 9150359765465805717532) (lf 118209782145171) (lf 118209782145171)) (node (lf 57730333810761) (lf 9298276001523035996206) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274567) (lf 828753600028393480) (lf 7047274567) (lf 7047274567)) (node (lf 3391803) (lf 12349374500) (lf 3391803) (lf 3391803))) (node (node (lf 8486285992611741450374) (lf 8855446047466539712540) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523106831) (lf 12214452278) (lf 44535523106831) (lf 44535523106831)) (node (lf 110016382146554406048989228) (lf 7305550241306580729868) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3277175) (lf 15839199340) (lf 3277175) (lf 3277175)))) (node (node (node (lf 2483101701) (lf 878307492130979886) (lf 2483101701) (lf 2483101701)) (node (lf 16443187381) (lf 8855247897879028072492) (lf 16443187381) (lf 16443187381)) (node (lf 123709622509769) (lf 8855401037858544992332) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528440148023) (lf 7305586271203111387150) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 112710479093893) (lf 14362001475) (lf 112710479093893) (lf 112710479093893)) (node (lf 680003) (lf 98967723868206) (lf 680003) (lf 680003)) (node (lf 15101272273) (lf 7674476113383164837896) (lf 15101272273) (lf 15101272273)) (node (lf 17114775790) (lf 8707908119275567382548) (lf 17114775790) (lf 17114775790))) (node (node (lf 1279038238836817932) (lf 8264952078723155656732) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 128107132035269) (lf 8265042163909842763828) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 1107986672530669576) (lf 16577781927) (lf 16577781927)) (node (lf 3162439) (lf 130852890460196) (lf 3162439) (lf 3162439))) (node (node (lf 128104447402149) (lf 94569274638376) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583965263) (lf 9372080996614564446262) (lf 7583965263) (lf 7583965263)) (node (lf 9298226494919463764140) (lf 9002677717688710758412) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3383707) (lf 114362363281476) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 12214362166) (lf 13221666949) (lf 13221666949)) (node (lf 135802102669463) (lf 8265006130714777223212) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608356753915930) (lf 16912449614) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421719) (lf 8560172033800502018062) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1006739465) (lf 1080981565829988419) (lf 1006739465) (lf 1006739465)) (node (lf 1026930679425286276) (lf 9150449847353957941294) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990891) (lf 5534689829625983565832) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 1044936278686892054) (lf 3457297) (lf 3457297))) (node (node (lf 352291) (lf 9298023790048298139676) (lf 352291) (lf 352291)) (node (lf 7181295691) (lf 1135006070466002996) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803301) (lf 9076689871766028861448) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490135) (lf 8560262118987189125158) (lf 3490135) (lf 3490135))) (node (node (lf 7315234859) (lf 9150404808059149271080) (lf 7315234859) (lf 7315234859)) (node (lf 131956429430984) (lf 1135012667535769664) (lf 131956429430984) (lf 131956429430984)) (node (lf 140203773452463) (lf 8560027917512914272268) (lf 140203773452463) (lf 140203773452463)) (node (lf 918841536836894748) (lf 8560262136579375169606) (lf 918841536836894748) (lf 918841536836894748)))) (node (node (node (lf 13355835527) (lf 963875879145463872) (lf 13355835527) (lf 13355835527)) (node (lf 864792845495992488) (lf 8855355984270085161004) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 16980386013) (lf 136354475212896) (lf 16980386013) (lf 16980386013)) (node (lf 66528306077785) (lf 8559964871516177481748) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3556941843) (lf 92369446043676) (lf 3556941843) (lf 3556941843)) (node (lf 44535120453701) (lf 1135002771931119662) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 7674521149379438624776) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 114359276273686) (lf 3162407) (lf 3162407))) (node (node (lf 8412526040113757855906) (lf 1008892084881047580) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 112713566560397) (lf 9372080995515052818484) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 8781695088973470040072) (lf 7449976939) (lf 7449976939)) (node (lf 3228003) (lf 1044943977549987910) (lf 3228003) (lf 3228003))) (node (node (lf 61026049777679) (lf 1008898681950814248) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038939215151126) (lf 9150666030031676768320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057856721) (lf 1107986672799105036) (lf 132507057856721) (lf 132507057856721)) (node (lf 878296496611885096) (lf 9003056057440805912656) (lf 878296496611885096) (lf 878296496611885096))))) (node (node (node (node (lf 1138823) (lf 11543273516) (lf 130857722298476) (lf 1138823)) (node (lf 925761) (lf 7895990184446622285868) (lf 925761) (lf 925761)) (node (lf 1777753) (lf 13690847308) (lf 1777753) (lf 1777753)) (node (lf 136905641320629) (lf 8707836057283482812428) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13624254603) (lf 1135019269370642508) (lf 13624254603) (lf 13624254603)) (node (lf 4362592311) (lf 9298122878036193493036) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 9372081019704308629600) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072701) (lf 7969885233938512265236) (lf 2072701) (lf 2072701))) (node (node (lf 963870385950048390) (lf 7084333436405832597532) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 99135164195684672269221896) (lf 7379562419573154644020) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 8560036922513145774088) (lf 7449927719) (lf 7449927719)) (node (lf 3375425) (lf 8560181053094384680996) (lf 3375425) (lf 3375425))) (node (node (lf 2751782949) (lf 9150666010240467468316) (lf 2751782949) (lf 2751782949)) (node (lf 100949364581849158054887438) (lf 131953610063926) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 130307900154029) (lf 78074720927756) (lf 130307900154029) (lf 130307900154029)) (node (lf 3449251) (lf 7674737355146901635140) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 1135014320159031342) (lf 4630618117) (lf 4630618117)) (node (lf 134702322458773) (lf 7084369473998944649260) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159866687688) (lf 9150593979034708475980) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975162423) (lf 90169483231246) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 918820095354028164) (lf 16107044931) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1728707) (lf 7527091332868290822190) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 9076428662987640897544) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 6125057705276382412822) (lf 3187075) (lf 3187075))) (node (node (lf 10537312397) (lf 7527091322972686172188) (lf 10537312397) (lf 10537312397)) (node (lf 128106595131529) (lf 918833285265195060) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454243913) (lf 7969876220142187741192) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375433) (lf 1044936279760633894) (lf 3375433) (lf 3375433))) (node (node (lf 101716168319113) (lf 9150359772062875484200) (lf 101716168319113) (lf 101716168319113)) (node (lf 7583965261) (lf 9371846814931498893376) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574767) (lf 828744804203675660) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506559) (lf 9003056050843736145988) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2617319431) (lf 1080971125167358006) (lf 2617319431) (lf 2617319431)) (node (lf 135252279746710) (lf 9371810775139363586092) (lf 135252279746710) (lf 135252279746710)) (node (lf 1827027) (lf 1144031961552699470) (lf 1827027) (lf 1827027)) (node (lf 140204310323383) (lf 8560181040999756775438) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5435940873) (lf 1080987063388209219) (lf 5435940873) (lf 5435940873)) (node (lf 98531217785703672605851654) (lf 8855337970971087274030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 7231790284410349322248) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 12349259798) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 7896107269240841109532) (lf 1351717) (lf 1351717)) (node (lf 1053954476615417994) (lf 138550545711156) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136904835899561) (lf 8707800026287440527368) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473755) (lf 127554489745446) (lf 3473755) (lf 3473755))) (node (node (lf 7315234829) (lf 864783492666884136) (lf 7315234829) (lf 7315234829)) (node (lf 16309182611) (lf 131954281152576) (lf 16309182611) (lf 16309182611)) (node (lf 1974385) (lf 7305658327697637818380) (lf 1974385) (lf 1974385)) (node (lf 13087506460) (lf 9003056051943247773766) (lf 13087506460) (lf 13087506460)))) (node (node (node (lf 7305658333200028598407) (lf 1116999922857476160) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1116998273120764072) (lf 11543363628) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 16980353181) (lf 138554572243056) (lf 16980353181) (lf 16980353181)) (node (lf 136905775554777) (lf 7305658332095684329492) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85771907383428) (lf 9297915703657241051164) (lf 85771907383428) (lf 85771907383428)) (node (lf 48933703852103) (lf 138550143057966) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241477) (lf 9076473698983914684424) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 9076843001849941131286) (lf 3326247) (lf 3326247))) (node (node (lf 1368103) (lf 1144000075715428380) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 8265006136212335362102) (lf 130306155323533) (lf 130306155323533)) (node (lf 130857723322570) (lf 129751499767816) (lf 130857723322570) (lf 130857723322570)) (node (lf 3178857) (lf 972891881070067792) (lf 3178857) (lf 3178857))) (node (node (lf 15973343398) (lf 136350717116456) (lf 15973343398) (lf 15973343398)) (node (lf 122610110881991) (lf 9372081002112122585152) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507124990160) (lf 7969876222341210996748) (lf 132507124990160) (lf 132507124990160)) (node (lf 918841537642201128) (lf 130855843250256) (lf 918841537642201128) (lf 918841537642201128))))) (node (node (node (node (lf 1204363) (lf 1080958479508570156) (lf 1204363) (lf 1204363)) (node (lf 64324987412517) (lf 9297942734051098345516) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526426882121) (lf 1135019264605536332) (lf 66526426882121) (lf 66526426882121)) (node (lf 9298276040563618513076) (lf 9076842996352382992396) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3020005387) (lf 1597518) (lf 3020005387) (lf 3020005387)) (node (lf 8523341879) (lf 9298167914032467279916) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457315920) (lf 134152767569947) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1711436586065690716) (lf 7969930269934786052116) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 5972860937) (lf 8264925057125391384604) (lf 5972860937) (lf 5972860937)) (node (lf 128106595147973) (lf 7896071253637961613364) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 91268592222216) (lf 16040927463) (lf 16040927463)) (node (lf 3522881) (lf 114360215797796) (lf 3522881) (lf 3522881))) (node (node (lf 7046766631) (lf 9372062967922403770396) (lf 7046766631) (lf 7046766631)) (node (lf 44535523156041) (lf 8855401025763917086774) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091597) (lf 828743704692031500) (lf 139104396091597) (lf 139104396091597)) (node (lf 3375485) (lf 9076689904751377694788) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9463472261) (lf 918841538447507508) (lf 9463472261) (lf 9463472261)) (node (lf 65424633159703) (lf 8264961094718503436332) (lf 65424633159703) (lf 65424633159703)) (node (lf 136354476007624) (lf 9298239989218691383372) (lf 136354476007624) (lf 136354476007624)) (node (lf 136905775538391) (lf 891813890819145742) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 918828892453707908) (lf 16644595832) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11953940559313576148996) (lf 9371765740242601426990) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925349) (lf 7231763262812585050120) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 7231871356900223533078) (lf 3326211) (lf 3326211))) (node (node (lf 1826959) (lf 9150404801462079504412) (lf 1826959) (lf 1826959)) (node (lf 128107668906121) (lf 9150503893848021368884) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807456308923179341512744) (lf 9002893888271801679880) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490125) (lf 7969876236634862157862) (lf 3490125) (lf 3490125))) (node (node (lf 828755251310133384) (lf 8264925063722461151272) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 101553901350691461298487368) (lf 8265060184905422045248) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 110621361578709332567834670) (lf 7969669056758351577100) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 774708756574732316) (lf 130855037943876) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 2617434119) (lf 900825483422752832) (lf 2617434119) (lf 2617434119)) (node (lf 101717107974313) (lf 8265042159511796252716) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810525) (lf 1135039055815114830) (lf 1810525) (lf 1810525)) (node (lf 9372063017957968232630) (lf 8707800029585975410702) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 663565) (lf 1135039060579942512) (lf 663565) (lf 663565)) (node (lf 118210990497927) (lf 8265060175009817395246) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 8559955857719852957704) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 9076680872263355498518) (lf 3490077) (lf 3490077))) (node (node (lf 88255274414891845003001860) (lf 7896125283639350624284) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928820162573) (lf 9298122882434240004148) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789159081) (lf 114358336749576) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375457) (lf 936856486981271620) (lf 3375457) (lf 3375457))) (node (node (lf 15906218149) (lf 8855301938875533361192) (lf 15906218149) (lf 15906218149)) (node (lf 65426915254343) (lf 8855401031261475225664) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584211049) (lf 8707610877302113878028) (lf 7584211049) (lf 7584211049)) (node (lf 1080949679992627228) (lf 130855172161606) (lf 1080949679992627228) (lf 1080949679992627228)))) (node (node (node (lf 598025) (lf 13423108168) (lf 598025) (lf 598025)) (node (lf 11585104751532353863706) (lf 1116987273641574444) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 8523620447) (lf 9150593984532266614870) (lf 8523620447) (lf 8523620447)) (node (lf 136905775325369) (lf 891813891221798932) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1237015) (lf 7084324429206577840156) (lf 1237015) (lf 1237015)) (node (lf 48933166964745) (lf 9371909855430677545006) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676901) (lf 7231862342004387381256) (lf 15906676901) (lf 15906676901)) (node (lf 3391797) (lf 135249997512726) (lf 3391797) (lf 3391797))) (node (node (lf 88859811084653856798556166) (lf 136349911810076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306960629901) (lf 109963377180726) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792478765) (lf 134149546344456) (lf 68726792478765) (lf 68726792478765)) (node (lf 3244397) (lf 13960151120) (lf 3244397) (lf 3244397))) (node (node (lf 385069) (lf 8855401018067335692328) (lf 385069) (lf 385069)) (node (lf 135804250415255) (lf 131954818023496) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896691) (lf 107761535320076) (lf 16577896691) (lf 16577896691)) (node (lf 1135014319756378152) (lf 9076843038133824847960) (lf 1135014319756378152) (lf 1135014319756378152))))) (node (node (node (node (lf 1597587) (lf 1116999921515298860) (lf 1597587) (lf 1597587)) (node (lf 1387172460461703188) (lf 7527082324569524437036) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510288969) (lf 131955086458956) (lf 6510288969) (lf 6510288969)) (node (lf 1135043461982748852) (lf 5534689832924518449166) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5167751181) (lf 136352529055822) (lf 5167751181) (lf 5167751181)) (node (lf 1581241) (lf 9298276000423524368428) (lf 1581241) (lf 1581241)) (node (lf 15101321425) (lf 5534653800828964536328) (lf 15101321425) (lf 15101321425)) (node (lf 14093884496544902529118) (lf 8560262109091584475156) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 153937533648904) (lf 7527082315773431414812) (lf 153937533648904) (lf 153937533648904)) (node (lf 128107668906183) (lf 9371810779537410097204) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577847527) (lf 972878683709308936) (lf 16577847527) (lf 16577847527)) (node (lf 3227973) (lf 9076770951952484466724) (lf 3227973) (lf 3227973))) (node (node (lf 57727112224777) (lf 7084324435803647606824) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750412361) (lf 9298167919530025418806) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368016167116) (lf 7969660049559096819724) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3473789) (lf 8707800059272789360708) (lf 3473789) (lf 3473789)))) (node (node (node (lf 10000375941) (lf 1008905279020490804) (lf 10000375941) (lf 10000375941)) (node (lf 11437512780695877238806) (lf 7527136367765052981292) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1007709) (lf 14362001486) (lf 1007709) (lf 1007709)) (node (lf 140204444672183) (lf 1107986672933322766) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5301985295) (lf 17046683683) (lf 5301985295) (lf 5301985295)) (node (lf 125907571875973) (lf 105564793733166) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925351) (lf 8559928836122088685576) (lf 1925351) (lf 1925351)) (node (lf 3482023) (lf 882806692101259286) (lf 3482023) (lf 3482023))) (node (node (lf 1843393) (lf 7527136358968959959068) (lf 1843393) (lf 1843393)) (node (lf 8560262138234951729288) (lf 963869282075787316) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803303) (lf 7969885227341442498568) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457359) (lf 7969885243834116915238) (lf 3457359) (lf 3457359))) (node (node (lf 1044936279962452104) (lf 98967321215016) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 132506252353737) (lf 963875879145553984) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735783) (lf 6125057699778824273932) (lf 140203907735783) (lf 140203907735783)) (node (lf 878300893853155356) (lf 8781587036667273412678) (lf 878300893853155356) (lf 878300893853155356)))) (node (node (node (lf 10134560903) (lf 12885426211) (lf 10134560903) (lf 10134560903)) (node (lf 136901614297257) (lf 918828887218683948) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389369933) (lf 131955757547606) (lf 8389369933) (lf 8389369933)) (node (lf 2039929) (lf 127552879132686) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 1144052852273938499) (lf 14161191059) (lf 14161191059)) (node (lf 1035937878814244998) (lf 963865983540903982) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852630117) (lf 9076464691784659927048) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 108861718052886) (lf 3227941) (lf 3227941))) (node (node (lf 125905692598437) (lf 9298077833243826683932) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912724082885) (lf 9298167918430513791028) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855486620552901755048) (lf 9002983960264349253640) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490145) (lf 1107993272821661764) (lf 3490145) (lf 3490145))) (node (node (lf 1433647) (lf 918826688195428392) (lf 1433647) (lf 1433647)) (node (lf 65426781003799) (lf 8855446067257749012544) (lf 65426781003799) (lf 65426781003799)) (node (lf 7584161873) (lf 936849886958714892) (lf 7584161873) (lf 7584161873)) (node (lf 1134992876326379548) (lf 9002983999846767853648) (lf 1134992876326379548) (lf 1134992876326379548)))) (node (node (node (lf 92368171745412) (lf 1135017065582231619) (lf 92368171745412) (lf 92368171745412)) (node (lf 2072769) (lf 123156845821996) (lf 2072769) (lf 2072769)) (node (lf 15101321431) (lf 9298239994716249522262) (lf 15101321431) (lf 15101321431)) (node (lf 136904835801273) (lf 12349243412) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5838659591) (lf 94568469331996) (lf 5838659591) (lf 5838659591)) (node (lf 44535120437257) (lf 9371954891426951331886) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 8781388844198808289288) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424567) (lf 91270471270436) (lf 3424567) (lf 3424567))) (node (node (lf 127005338443943) (lf 8855401011470265925660) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707854109071898132620) (lf 8855355989767643299894) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722466349) (lf 6051171644292049518604) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309935) (lf 1108004267937939544) (lf 3309935) (lf 3309935))) (node (node (lf 925743) (lf 9298167911833444024360) (lf 925743) (lf 925743)) (node (lf 135804653068487) (lf 8265105225299742343240) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007157) (lf 8707754992490189996044) (lf 2007157) (lf 2007157)) (node (lf 878300894926897196) (lf 130856380121176) (lf 878300894926897196) (lf 878300894926897196)))))))
set_option maxRecDepth 524288 in
private def p25674 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c2413b46b58e0e09da001c6b500051ade35b8002a267148416d510780aa441a871c05b21c5430e15590c2a177052c85d415589c6055284ec2af2139429e02d90a6a2631204355479380621e4a842c2ad210941d61549074a0fb0aa483e4187829a061a1a7c2ad069d05b60a5816c82d7052c0b541678296059a0b4c14b02d10b0e15482c285930aa416442e185560b821e8c2af07a105960a58164858b0aa416242c185520b02124c06904911e562928794a0f701a483d5071855241c2897c36d0589444e1809112848706a4121512d8bee1972895c06320d50ade01982b6a25304bc893c0ed002e02b284dc1972135449603191238a4241aa831c50520c6433a890c5690b3d43d627a90f4a23f017c03f46d78dae09dc3b0870aa0af01840d490568ddf1c34377511d80ba020288dc07f2233001c062509b828a078c2eb909aa22f1e7429b5115821e002403f51138066424482182b6a0c71e7429c4249829a09248315057829a415a860c52521810ade15084db056d435615190d4848b149c12290c6a223424c22a80e107a1443e1418140a1d30a8415b4179828a05e20c5c069029a09240c54243829a090a86ac3d905a141360a290d48487090c82650cb80ce416a82bc52721d10ffe036905687f30ffc1fc508180d6432a3cac2ab00d61004170478588ee42023bac7950ee91dee3c2877aa21b073c270835921f1438627790e0a21700f404047058f4e1c1413b50eb8a3643aa884c18d010d441e2868389059d441601c808085bf0aac28d832305bd440e0a6904c8f1318cc3c486eea20306d404342c785520b1a87fc03900fd172e25b85caa1fb00dc03f50fb806e020287ac2a9008643d287cc5670b0d432e28d82ab219543de2518436a1970c7c86550cd854608dc86690e321b3436439550f586ea0b121b9c37306ce1152875c4ef21d50fe61fc8454a1e7077c06250f1825e00fc05750ef8c6a134a3c4c70d0f1106260a68188a1db023406250eb862e156a874c2450311439e2b485caa1c30aa487050e5828a144c11b8178a1c3011c87050e3828a14540bc507b8a3a41ea870c32b058d1d9600280150ec9437e0a280bf02ed437609790db800a004407747298e3a1ca286cc7550dd9435e228837887e3131c2e643ed87e20fb422a50d583c605da205c2a109ca0ada204c409089e102a80cc06d2031434e1548764a1a300fc09790aaa19f08dc86450cd8a220f8416850c9828a4322865c3f505c14326284805702f1431e2fb86710cb10b6e15582daa18b06d419b8086a187019c16f504d80da4132860c3f305b5187e31f86a68c33052c02081648b53187c25c86188b4b16a425b85a48de31e0437850bf8c0a2f4a85ec5070a7142ee27e816ca173092412381b8a16f02340564155828600b40e881548cb715a42d346578cae130432d50b5829a062e293818aa1670aa423282c8a16315ec7f650af890e100a856c23d0f561bfe3c786fea157023405750a983be172a853c515059f0a8c16750a58546016c16850a3809e016c6a246e18dc21e0e3be8782a143011c077509f829a148c269509d81c20fb41e8509b8a6e05dc3cec6e70edd1d0639387408f330aa4196803d058d05660a1904702b11aee3cc86bb0eb2124a3c6c79d0cd21af635e878c856b0a8415a4793805a00d46cc47278f261c9a84cc14302a91a4e3458692a12f017c04050958542136c17e82b4a12717e422a509189b60c0429c508f868a11641ad40b789121aaa059c0b3000e02da846c4850ca21aa2845c553077617ca844c6350d51421e34686230d3d1ace2c1869684571d7c3b0871481eb16b47f740f181e2002407a4089829600ec27d822b035e05aa043c089000a021a358c0030d661ac2842c56d069d0b8e03582e2a10718d4354844f0bf9420624a86a320ff1e943ab46cb8f1e1b2a171c2ab08021494171507d89de0b0283dc14d048606ac0c4507989ba055283bc04701e541d627a8371059141ce36e8770a0e313f402482c48e471d5439146dd8f2a1b72837c31b0dcb146c83546b98d721b92836c09d013e24123a5c77d0e950b7615582dca0d70aac16f50658a4214a40f7501985564192348c68b0d211cfe80c873ea0d315a42e450678316148c29386aca0cb14a416f50638a4e0622830c14d0315417e09281408e771cec3d38756a0bb149482dc2ab05c541668248494a0af0aac29482e2a0ab11941dc837aa0a71e9c39d47778f0a1dda828c5f70c29413e232837a8e3b1e5438e504d8a5206223a2c7a70e89412e36887588d7f1afc39f5049a02e1d623a3c7610e8d411e39187550dc51d2638e87950e91411637c878f0da5410e38e87950ee141062b485a0a07f1be43c7879c8acb12d432a45638ac612d42b2503d8982131c2e4503b896a12dc2e450398d821e8281bc68d08fa16b434f5035841e40ce1018a58a0630d2c22a501b8d16406a817c68b08c640b63028694a057407c14e50298e221b463cd86d0a04f1c4437bc79b0ded409615682af08a9408e231857d0d2d408609184630255407e80b8710a03b084c11e501b88c61a523b2c4f9058d1c5e36d86e78f261b9a361c6c30e2d1abe3578765096540663c087ac8de71e9c37950178f361e623d2c7a70f4940563d287a70e1d1b0636086d68d8b1b443cd86c4a0270e8c24cc4750929125e24c8439092d) (q (ReplayFast.packedGroup 6 0x13d401e832924b508be38b8176808b01141175263898e169a8d2c19d2349498602882d0a4bf15a484f525d89ea496e1b582c4a4b312fc2d35257966203a44aa525591f2027452852538bca0f0a3bcc7790e460ad23bfc72b0efd4946050812ca49f162c2c984d2a49b0abc1558404a497116c8158696a493121c322810d080d491e1478239053a491637f8712a48711748f05241820a042c010523f88ee1a34091845d0e1108be117921ca47b0aa41568378a47711648ff52398b221624269523788ee474483f8492a46b11cc23b8bdc8c37130425a861aa4670d0c19d851b20b548c62cb8380a3a30a5c8e8522f88ba48948258492a45b0e9423a922b88ba4894914d04b0929489e2298451080d489604d812ca4473e746a682ed1f7548860e68220a43f05ec0f9456b8ad60d3a77eccfd1e46066477e521d89f605b290dc63d090a1aa2359c45923d61aca90cc59706f1485e0bd8250a42b170c355521388b61c62908c3cd01c5483e2258406a41b117c34b520b81be48262fd83d082cf13dc0b352078c7e1aa2902c17b03dd474623b91d0a407117c359461f8b86187a900c555037d47fe1a2835c830b061412551fd8b2a163426951f388f647ca8fdc2930d4147d623e91f486ff11441bf51f98b523df211dc16f047540fe81f8694a3ef1e9435151f58b5a1a8a8f9c6230d4147c62b88696a3df0d141c851ed8c0a2c928f5c7a10e6e123a81ec51f207947a628f8652a3cf149416d51e588fa0d148ef51e38b6a1a8a8f0c0e9025540fe81f821ea3bf1a8c39f8390a3bb11f48e951db8b0626428ecd0711be51ebe38587aea3af18c435051d5820208f28e9c29723a3189435051cf84261c120e9c21703a547368e4835aa3974724094503ba076145c2af46c98d9204628e4c7350da9471e3a387aea38b149489551c38c421a82386c70d0f41470627d8166a37f0d3c22a51bd8f3e1cd41ae46c98da21b228ddc17b03d946e62788166a36f01ac16e51b589d2462a8d9c4f1007605a289ac323226946c628a8176a2bf01948af51af83d603128d6c4810d5146ae0339122a33f17942af502d80ca40b227ec4fd233d466e022919aa2df13f4024916ea353010c16151a7862a0b1a8d2c4dd2315468e27e80490591468626384b70c35467e02482c687df0fbc1f584548efb0d7c22a432789de0c9c3be41a78092069a8b8c04721a51df6021877c8e9b0d7439a874ca09b139c8c541a7834e45c2287c50f2099467609790b6a33706c4278822902d5466603586e48637146c18d508789d2421a8cbc3490add465625383c6a327019c372431b8636430a88cd119010146462ef82f10a6d463e02987172285463615a90430a6d462e01681cb213146260308080a30f12d4835518589e205a28c1c19722861e7484851818dba1dc429b517f8e4a1ae40ab517d80b61454826517b80be0cbc0405179806a13748bc90e90e361c74373877102ee07e429b5179833a0c04823517787b20bbc1685175807602028b9c03b03b9411e2749099208e43a28b8c4f122df05ac1408168a2db13f40b5516b80c243f28b4c4fd02d10b7e03182de82cb00ec0b2516780c61b928b2c03b00fd458e00b80f2a2970c7404043838a12452a1bec37d089a0e0a833c51500b6078c1c29066a1e7145402d86e721e605da8b0c59b0bd9457e0f5852320c140b60f5902ca2bb0f3c07150958a0e1dc43b7871d0e4e42541ce82cea1ab016486a46338bea102c31987670e41456e71780d11e2d3ac61ec8eb0a2b3124c3848758a2af0f6c3195155897e167a299c2b7208614ca83cc51f20f1454e24184a8a2a3120c23284a8a07b40f432e514f88ce1a6a8a6c52120b5418e26d9062a297136c2ef85370ede1b9c8865149825e03c284dc02f2135451e09f8baaa28b0404168514383c205da8a0c03d227f13bc162513d8a12145478745618a3219d42b0513b807a018c0404f05835a0184041453d9e0a065c77c453b8e520b42255c53d095614ea89cc76f0a6544de03182dca26b018c3d3512f891204e2001c0030dd9421e1aa82b49e13421c78782fd1e11433686684db006644a63b8871d21d1444628382cea21b014c0f0850902ed433626d853685c3148417050a78cc214d284dc3552129423e34485f70d0d421e17882e71e15419e83390a6a0f340f432950678e5a1bbc0bb502d8a46061a811c52905c11e9e28d82e08f374094888478f807e44a23c3c50921351e060a690668efb0aa4897476d8ba644323b5c05b21991da60a190788d671a2c359476188f6421a3afc399211d04ae091812a82a7050c0a941578286055a096c1230259049e09181268253048c09442b385420aca15cc2a1057105ce0a2817285a30a8c1684177828a05da0bac14502e91a9634686a48d431a34350469f8d1a1a7a3aac68b20451c66345902c8d2b1a2c34a42d385460b4a34bc68b0d2d1a8e34686a2856f0c0415b46d98e321b62366c7190d991c2e3b0870a8e6f1d843af470d8ec21cda35bc70d0d6d1bd638686f480071d54001472b8eaa1caa39ac7810e691cc63c087308d8f1e0436346f98f1e1be2384c79b0e111ad63cd86b48e671e6c39946fb8f4e1bea3b3c77d0f0d12ce3b684b28ea71dac25947518ed212ca3a7c7670965111e3a984468e9b1d3c223470b8ea2111a384c74d088d09de38582768e0f) (ReplayFast.packedGroup 6 0x4e6e14b91f4a6df4dbc9cd516da73e4ad2024c04922d94e7e074939d8da61be410d539b81d234a473f90ff273300e400880eca72f4e0c4e089ab136e27fc4e188eb04264d1e0e092b5052a1a2c9a35395955607dc5125393a08a087a9b0c009002201fa998c213207f118c81f532b88c64cac9434a93a6c22a4a646cc8d26622e82646d393191a189c63d53938c4a18c463b45c78b8a171a9c8c137204a2342058c00f000a02c27c6c6571f194e3600d800d015944e689c8bf493f74e344fd538f88760f9a349c1c90d254e3695888eaa7170c8c7b65389a5d64e1e9c38a46830b131c25f8658821304240c25385a70a2f029c3c20113a94e163868bb6a70709e41408a7f04062f323d8c7b10d454e060a681ee82ff05fc0f9537f8c621a929bec4bf0b41040e0848103004101a69b9806903d94dee09a921ea6f315441e35377931224d4312898ca6eb4dd44d5820713f54dd6100820d15254dce0f881ed0a4606229b8d0fd006e003c056536f80ea26aa98ec0b926394db69678080a6d717dc2b28614a38f471c1f15369879a1152972c55901014b2e97292caa6cf06e40df806120c14d960fb8a96a6c701d40905361a3ea29ca9afc40f08324c3452b535d80ba01fa9adc043216d4d662438138a5ff11e48298745088b0e4422283e695f32bf497f8af8a6af154c344535584f2050280fd01f20354d4e481935183ee245a9a7c487021a04e297ad2f525694d362aa85f2a6571b6499552fb95fa245c97a92faa69713cc27685e8a6932a5c04d898aa68f048c36b5345a68a07dc0fd89aaa68b26dc1008a10a687122481253298a2e4ca2966d02905392f7e96689d5041a2f7a9a0c28b02814cfe2a085eca67b0e748f251df88fa477a99dc05d00c207b299cc4c30992172299bc487021604e2094c09d02514cd60d081951e5d4cce1e586370c1e17f2998cb9d0c462e52997c2eb1a794b3e02f92cea60b118c982532d82263382995c7a30d214ca628c86aca62b01d498a8d168d931b24810511b80ba446a993c05f021d445602f9114a64b07c40f68523264701840c4532185ca14e285ac1bf0372018485a531f881e048298ec0f702714c6e322810d049d44e62118c668d5f117c1ab86968c5f18ac31786af22714c660438d28a62f01d403b89dca62b34140c98d6aa62701d46945311851e0a72370c6e10c151e06244878082e305c45cf530f8ca21ab2978c59b03b914ee05b85bb0a751e063c092f1257905c64ff817115f9478e23e91e2845f015c117530d8ab21a223d8d2bf0f614c2e225845307014c262aa85eaa60f170c89492e90a4e07ba982c69720724a1a981c44906fd4c0602e8082a5ff28449588916a5fb188494452fb94224ad448b52f988c64bd409548d181862342386d2030e1a4b1a97bc06501894bd681c901a830f01a40c352f3813a1cd496252c788be160c963478183161e04032912e8b9712d42e552f1a2be1e04034813891a3030401048cd919a234426952ef88be118c4ac45498a9217ca965ca4703ee2b0a934c46324d24ad2327c64f25954bb69688005007a416c1a052eb8412080c4d552e983de4b8c0f852e780860d0a972c1fd040628428c2c04123094b8e0328188a5c3154c2f852df85520aac19c52dd897212d432c52dba23e44ba96cc04305914b5e00b810ea5ab1c5c0ab52d38bf6134a968c3430672018c82d52cf80ba44ba2e3c5c709a54b36104820f13f54b2e32484d2a5930f1485852c7813e4b161ce91fea5871a5c960c28f20554afe361829ca57b122435652bb8c7e4a2295cc5ab016d4ade2298378a41b15ec90652b588c64892959d2ab0bd50aee15d84fea5631d54231903924494abe03a811ea55b18e432184d2a55716f42e084d2a12b0b9c84a51838a12460a3c2c68d0f0909061758240a55306948b7526d8a1249b28c8c50723210e0e17e8382a4fb139c93e523b873248ea918c46b246145de02c9176a10f00b48435047806a411a953c03321d1450e0299142a3af0a5c8eb527180c649c28d8c05b23614a96019840aa34f011c8d3510d832e4432860c2ab218107961c485d30a1a07942b385b8a36713e49405169809245a28a0c1b32365408e197914080db01b481150bb809242ea951c45907561252928c46124a14a8622e8421253f124c94ed04b24854a6e0c0805d03754a660bd824aa3af11ec8eb52978c72190c927529588ca0ef4254528588c24a12949c47709254a460bf85c103dd4a3e239845d09254a362e180b6a517124c83f86a0a5131224354528788c604b2714c3d71c514a1604e812ca253170c35350ef87ba1c2285ec63b21dd14ee24480b70d5216fc877437186ca0dc422a42418a0e00a426d8241217a106c29d90e8848300a4894423f848209c411f52838ace16da938c31d24e14a0602382c8a2cf0cbc8b34bff8846108420d8bfea4ff0fcc32b527d8432055a93dc42b0d0d0ad638e82b4a4f3001483552778eca41aa88bd11702ed1e1e26d83010f0d45fe2748035081608648bf50a98a2a016c37390a902ed497601a84e9213145160ef8176a0b31b9c393914521c50ad626d82b486270c4c92e41d9a0b21a5a0b4c04109ee07640b45275807203ba939c717213149c601b8082a4df00dc057526d89ae066429b526b88c61a5a934c6d90f461a5a933c4eb0abd499631e8402a4b7))) (q (ReplayFast.packedGroup 6 0x266c9dc53bb88b611645dd53b9a77207ec0fb899ea773281c10089b0a76f130425a8614a76b116c22c8c22a7671cdc24b478b8f161d141f14c61882a1084630499b840607f4104899aa5af10843354659801e4b5a266c4cd0986196230cd16902ce18641be47078da2405c943926b012a1c1a9d5c46123c14e962759040a74731a43028b4aa73f13dc0b6539da576486c0875377848e09a2065c0cb1c814d4e01b90aa9207001c48152d3a04a4b4c22a4c6588fa02fc9bb4bdf89e61872084c10926a62f7a084c13b0211032e6f480cb1eed0426632820d0211449e14b9126a72f03a44b95353831a4d4c1078c64a72b0f2c22a53938c6e0f2c201538d8bfe1a029c4c6370c8247f2058c0b121f54dfe2118120a6ef16d46455375896a13dc9b343f189820fc29b2c25f2531458e0039162a6a74d4c084535fa02e48329a9c13b17994d469889245047d4d262d59204a68f057c0ee534582be06e298fc091069d473e00b801101891c1e2b881dc887f0a548e7422181d2088210dc0e902464c5c10d843f0e0d411682291e0a62f03a497dd39d23c10876109821c8f630a4c3d852f5879e17f2856c297224e18c408090aca48f084c923512d8d0e44b43445221a442035c06c8cb0a5cb396494bc0cd1aad48c697281b6a443382c0698d56a42f09a40dc51dd9aae3a740888ee6a3ab005c00480aea387005c057516d842603a410d512788f64dfa85ad2cd23c132960a5814d037104260a0827b0211322e1a2839d072132260ae80a903b9321e0808c8a973709fc0a04b5b81e2367259ac29305392c362cb869a95f31c3c3d291f280070a8c0014a9385520ab49c6923093c70f1470549dd877626362ab85f28b8b06e42e281bc8213050413f8108930f11849624935a08a049a493c6110d35240e00280c48e0f1be4383400380b6000c8d848cd8b5615c42f5411d807e449a084c141021204749a4898b119a2e7c481938316be084c0918a9701d2049c36786d30df2086c9b28afd251a323c346823d852e08f2481ca97040e3222466c25b13164d249c18b5f01d237a43c78e7e847b0714382411d8212047411e88cd14fe24d410f9350919b29fc95a86d30df2026c49a9383043e07dc57d8aab0c0a03a44f1423d823a042449a821f047a4d4a2e2c03b243908f6084811d14fe4aec49a823d0aaa4c6c0fb8aff15e211ec95a86cf0f4a49a497a85710bfe321c2f5423d94fe07dc57c423ba74a4dba11ac1c9242d087e94c81c9826a46ea08ec109126a04740e4823b146e284414a8903043e4e0c512821312064dbc36787a50df608d4944921b0c424754544421fa706289451b82130aaa4dbc07486d30df2087c10d85ff029e42d4341423b847a072608e9383272a04740e481f71565072608e93510426072408e8935268e2be42aa898c839304744c341c78d16048c36b92b4823b24d40e38a37047a4e0c512821312064dbc07486cf0da61e9437d86cb0df2087c10d85ff029e072411a921b151204049af811c846b2a6414b8a9283934a342aa8a990d0606e414b86210475071e49a9383039217145869383038e4a341038b5a838f4e0c49392b50daa1cd45b093ab168211f49638b350aaa4ad436986cb0d9e048c3459269052e1e949c18571038e422c2f58705164e16ac03b86a50c4208d4343840f023d17160e4893513ba122494690890d5202dc31d85c512e6081c5cd8213131a153c10388cc93bb27744b94c8b852e18c485691d6990f1a0c2d586210d3d27760e4893513ba4ad436081230d16081c5cd8c8b04260a5c8b689fb838a09da4eed2b50da61be436787a5013615544ee8ba1171203a44c6847d04e2278c2ff91c30d05278e910932a93bb1554109898da56a1b4c37c86cb01d245b410f814f0bfe06fc3448071263d24d69c18935272a24d4132825b047a261e0fb92fa926b099412d81c9047b4e0c4818a37144a2a549b780e9042618149c941c983924a349d5823d040e261a11ed2b50db21e8c2318719040e321a0e4d3830392249c5b08b5d161a4ad49cf86ce839307249bb898d126a08f44c447f181d2087a0e4d2b50db21e8c8178c6682134e2408489ff11d6118c4d592250db21e8c367938313821fc44e19397042645b40e48a01251a4dd20e4c9c11386084c47589ab0d16118c09182970e0a072434b47f1a70627044758463244a1b643d1825d274504268ee89ff13564d144fd88eb08c626ac91286d90f464e0c4e093a3135623ac95a86d50e6a279c96389e30212026c3f987f127064c6c9d989dd0aa6422c2b89297265617fc34149dd93ea279c04389dd262e0b741668ca4a767270447580e90f1e4dc49d9855321160eec1ba85f1067a170482d53b393ea279c4ee931705ba0b3466852f3a5e61e7a0b5c4f102d54ec62b885f2a75f01d49d6c0e90d914eae9c18927144a4ac45ad53a989e207729d3c0e9024d4e9636c87a3205d4bee57d860525f547768ee8140a74740bc4fe51dda3ba23ac4ff827b272e4dd44d592b50d9e048c34589c327062704109930714020a5c38281c522d947760a0827b23ba0804481536f88c647828eec27b23ba4e0c100936ea3bb4e0c1008a248f574084783821920351bfe3889310847b0a5c302823d23ba259a11ec2130f521eac37b86ff0d7a087c11e81130cd14e86942903924194e7e3d291dd1681) (q (ReplayFast.packedGroup 6 0x2cc30480cd0a0e068402894191ba6135c93685dd0ede07dc3938a5302520792304c1a100a209043048a5111f2294c1a2846106b61ce436c92848c1307dc3048dd71b9a07348388dbe8c13177426b8e1a89430ef42f280b31c310eae17c8608837f0ef405985e5077e06fc1d5852122460b6c0078005210a1bbc2508e0d06060b0c6f846ef860a0c3437784a189420fba377c2c31bdd0eae6fe84a7061a37ea0dfc1a3077a02cc2f285e3077e173c06681bf1bfe46ac6c641bf819a06fc8d58d8e837f373c6fe8197009e135c2ee81f703fa04fc51e41a3877a02cc1df90191c060efc1de85e30bca02cc2e783ab1c320be4283805100e20e542d580cd034606fc26b85370ede1c9c88892610252080c0e681f70dde129c65e8d7f048241c46c246ef877e07ac09f8ab8837f01c46c69419205a09048ec81be8347386c06682f90a0e01442d584d70a6e1dbc393911124c204a410186ef034604fc4e5412988f2294447c834508c2322c39e86d10e6604a4866835a8ddf080c0e681f71afe457c0f5902d04b62ae2304c2f7094e38321d5c1a11c3107661d5857b03b114e628485388bbb142488b422b84564c422d7c29308b65042274c5af0f0912c62cd85ee895f15f40ec440180521384874415989d205621b7c36f08023522256c35107850ace1598fc51f320bec7e644019f320c0c7e6436f86de358c1768fac86df0ba417b8d3a85670acc7d682e71fc50ace16582ef13b505ae33a86731f0205ac1b782e5080212b41598d2922ce3db41778f77064e37a498080c91c810ace17282b2895b3e04002803d1a520c2417b8f7720de3db2200c36f05ca05ac33a86731f021004023803d1cfe34a417b8f6d0f2a0444767440185ca100469482b385ee3db43ca82b2880306341729167036606b47b68f071e620bbc28a8f7724b60c9c7c38de902aa1b6c3739143223a39021b7c67502d60dbc69491671eda19cc7c0832f007a3c14798805b0a2a100476790d50e5a1bbc0438081031a01740bb81e11c8110060b5867506de34a401e917a86df05ac33a80d31bd20c9c06c8f7682d719d43398f8102d634a40668e41022a04d476742b3822a3b3a124c1171cfd079628a90a482d719d40b58de903ca035c7bb416b8cea07947bb8bf70cda3e2c7b084e50416146432f803702d63e1c1248f07006a102c38d87210dce1e0c159818d0ab215540d690471e62070c1b78f8920ce143c7b680570f2a3b3a1b7c6e70ad24104854868f1eda18248d584af22863902159cf8b04923c1c01a840b0e4a1ae4272836f08020acc0ab44019f160924783803508161c6c373851902a245ac79884ad1f12419c2878f6d00ae44d42008ece895b15a42f0926721524e2a1b7d0470567063c8b58f30849306cc0b4416b8cea07947bb8bf70cda3e2c7b084e50cbe17741a982b30e3e1c843bb878306de161c258860b042a092478381b302d5092633686750ce63e047c58f6109ca2fdc0f28f7706a60acc38f87770bba0dbc2c384ad0e361c9c28c9047031a063c798824926463b3c3229177283d0dbe0e181cd22823c1a0f2cbf70cea19b47c58f6109ca082c28c833506de157c2f385e51f0e3e243b681e51bd11db61ac802f0ef21db20f2c03724e24c047b68e41220e1dfc0f2436f97ee19d47b0818d036615547839047038607340e58f871bd20dbc2d2828b01652fde33a8f610ce63e0428c82e52835276e7d382e91f89082ea0e820a8a9b086473c420ba62615345d4854f0a9a276c1058bf6a83f44d47b64bf7a83a15342a38bf6a83b19cc33a84ef0a9a3d8428c8f8128370ba41818d2922563db29ffca810b06307a227c44f09514c4e33a854d0a9e4ffc043931282b3056415c53ff827e19cc33a854d0a8e153c7c093ff0211435e23290d70951506670784a71c0d505e231848f2092406a643c213190d505623b829328274afc24a5411a5264afe95f87628f1b1e3434a540f8842125aa06c29d28174ecc38a46198c32054478b54098a360b6aa03c22b1669104e23984130925501612d823482531184094424180a209021c1c19707054bbe22d92eea3c70a648f1527d806249f2a01c0271e2d45e628491788c67198c31941d988b60762a00c41f17512ab614b8aaca7d711dc9f58492956f0a4c148828f156d4ffe20f89daa7fb34bc17e8d58a7f7108420a8a8ca7f3005c07753f788b611743f0412da59a04b29fac4f905914fce81c9202a7e34a1448553ef819a03240688ca69937036406b8c9aa7db003c00280ac997b4fb465e80d31b154b661ba92d8a7c34f7c69793e11ab14fb606480cd19514fae8fb8756949f07dc52753e981be03ba9f3c2930f094f9603b811ea7c70c147cd53dfa7be3ea41768fc6a7c30bac69f53df85f20c147c853dd88b622f29edc4f70b4d4f669ec88f703fa23c29ecc20303ee243a9ebc1cd0396381a9eac4ef058d2f66312863117b1318e20a8c62a7a7117422c8954a7a3189449953cf9942035c68e53cd88b2221a945c47725154cd699a93cd032e341a9e6d3351a41498e25c9262a79716442cb82c8a79311b41bc53c382964f0a92cc4b524b14f1e22d845d08b2257a9e2c45b08ba25e29e1c14d036d4f063689250a77f3ee47ee82f91a954ef627a82c0a5b313d496c46498c9209325fcc421083e2fe29dcc48b02812b060fb8ac09337) (ReplayFast.packedGroup 6 0xdbc3c884c9098617243f7888f114223841cd80f48fdf1e4424684c90986172409e90a50fc51f161b790428cd70dbc3c884c909760ab415484650fde0dec2d080ab0f8a21f446b866b0fb11f161b787910fde12ec26485a105521194156837b0156130c2e487c520ce238433587e2a0cf42943359067114142963e49067874e03d2821c8d7091a04f43ec488b8f220dbc8a9846708d21f1644086cd0f89206630e8688901320244458583103120262bd857d1011138e23f840483cb138c0f2504188ce11fc2544db7839a4972094c1cd025111c61f08db686df11c41b74e0f8396383a816d3b30f4140ae9ef82f7061a0c0c7c94f0785d20bd46984159806a05621b7c2a905560dba6f9c3011a81375e6bf87ba9b930ed446b4d8787461f223f7c46524791b3636684111bd60aac15682a9055e0acc35ac4a50d5f127c22a44118d9a0aac15484110d5e103c15946af8d9a0aac35a86af05fe0b9c2388d488d5f1ad420886af0fde22b245bc2ed1aad1fce182932e8fdf063415484970eb21b4480b8dc920424a1c80d926b00560254272857106fa0ae439286b902aa3c5c9b7883702b64ad440446b588220aa47d382ab05523e6436682e505520bcc35a8d3a8d5f1b341728015001a021420886cd0d5e355c15587ef05ce35223f7c2a91a751abe20886cd05560aa43f986af0eb21fbc24b82ff05e63e623f7c3031b0d1abe36682a90da2405c357928724d602542b8837d00f21fba3f9c6cd00f21fca357c2a90d5e37247d3489b9bae4082238c2e50d69104620888ac883b4fcc9284411872a10443ac86d1256a20441409243107910463668463092e1254207841d082211c423b88b71152226c46246b5802a003404041498eb2125a0a3c14702921ad2366c6cd091a22b26f5c49d09464092246c00d024a006c43d866b015e12344438deb013a0efc7054deba74222c244fc2ab002a003415483bf06760ce42ab807e91370aac15792648d9b123443d846311361b34443887b05521d643689017250e49ac04a857106fa0eec45892b11be6083c43246cd8d9a227c3ac8dc98da2405c943835924d5227e246887b08c6226e24b849508ea226c210889e913711c444d4d8b8882125244bc09d23991b363668f071bd612346c5887b08c622b4443889b1b921252366c6cd10f60eec6f5848d1b16118c45688971162404c3ac86d108c6049415491e102823d84130883c9e0f0ab41548471091a118c2248f07092a1d6480b926b0ae21b44943809507023e2604e88869e0f12346c588ac8d9b1234366489b85560abc239847508ee226c452842b24c937ae2468deb0d9937ce13d88109bd70aa42468d8b115a21ec6f5840f0666125c69d87590da2034c9434deb916e0aa47d6848d1b1610844564d8b8d9a1e462528d8a8d9b0aa47d3466b877219aa246c87b091a1b34456448d891a0e6444b448d891a118c6f587590f2137ae1ca901724d60aa43689287012a15c41be8d8d874a220a3c8c40f092611d444b448d891a1b36006812500360e5433580af0552221c04e8deb1bed123624688ac8cd711946c6448d872a0aa42468df30eb21b4480b86af250e49ac04a857106fa221a246c39505520aac19c852d06760abc238848d1e0e493420180f70c423cc42a98071023e1b343c8866b116d3cc61da88b09e0f11d4239889a9e0b108445b46af8da2405c35792869be7118c249839505520aac19c8421116e154c4589013112d37ae1aa83532609375e81c926a9b9b12048124dc98eb21b449424d8d855a0aa491e837b0ae202549824d8b893e40926c3c2ab05520c2417b8f8e9b0b00dc97345338a0a0c0426d86650a65360607488e69aff15f46bec45b0d2d32f601e90d297ef13740ce9190957340ac935476d865e021a205c40b20861db2529c06100fd294629185cc947b154c96f47f58fea083c3f649cb8a2e467a47cc5e70abd000e0a280028ba3159c2e885868ef3116ca0a476d8cce4242396c5df0a6d1c8626b85d10a691c7e02991828ddf0fd48db4609826a07b2250c51f0b990eae27e83b9234504a628a818f22861c5c92e4051877a179405980511c3101560d7808680a301441de80b300aa32c2041c05b0bb901561de80b30bc60efc2e791250106015402e910b025212846ff8dd71be6141c0cb84db07551286059812909ae380c6ec8507032e0eae29b876f032e01748798007010104a602e910b025107960e6909880ab020c1df9125077a02cc2f183ab00a904a609482eb05ea0792094cdeb060204a21d5d1251c060bac17a81bf03cb129c6f741bf807a0b0a0d1c00f069d01561de80b3077e0e542e78055033a13740f28509034614dc6c68771039a1b740df41e589ba06746eb8dcf039a141c8c081be80ab0ef41df85cf00aa375c6c68dc9034641c426d8df280ab173c26b80551b9e361c0d1c0530345015626b83bf0b9e141c02a8d811afe065c01d85370ede1c9c25390971b1643546be405589ae173c02a8dd90347065c0f085dc81070efc89283bd0166178c2e780830346380c6e5850701660e540ce84dd0a6e1dc436e81bf039a386a0dfca5111f2294c84c925d068a118401891cb06b5068e0d182f51c05068e2538e12834307346e24129894e37ea041c06100760694041405183460ef405985e50bc60efc1ca85ab0b9e06fc1d584a1094e)))) (q (q (ReplayFast.packedGroup 6 0x116424a875720a60e4405a8759202e1b4415485e11fda11bc852929700360a1c937416d840a13341cf40b5840a13340b680b5073f11d445240b5840a133400f816d016a4f341cf87590da2405c140846f912219ac41288e124a211b614587e2873f0e5424a42af85260a5c42242ad8d1a16ac3ab87590f4a414c351869f04e60a4c42c886910ba0d14877838a82db11dc346816d003e4f341ca85ab27ce1e1424a885904e60a5c3ab8759108a1e94829869f10ba0d141c8838b0e1202e41ee934f10d105b613c80b5803e08142f184cd02da0a6c15680b508dd0ab60b682ad003e4f341ca8477092a1d6436882af111a04ec3ee87e924a20a2440f42af82da04ec2d5801f072a05b49e6878508ee12543ab87a50d3e1d8431087590da20a5c15582af04f61efc95087c10fa6121c086840c82db0ab400f8205072a13342d5846d073d02d644884bb001a006c1458289016a1f8c0b688250142386c261c1cd1b950e7e446886f073e2372236c205072a007c26685ab0842125c3ac86d1202e130c236828b05121f1c3df91e127ce1f8a261c85910ea20cc22c847725421c643e1828b10e1115e79281971dfd0ab61028395003e13342d582ad08da0a2c3e3845688db08141ca801f099a16ac8bb8457a7ce23121cfc45927cd0ab6156839f081e373422b801f22ee08142f28395099a16ac236846f90ea09f43e4446d88ee12543ab87590f4a405c34f86950c424e3222bc87102761f821cfc2ad072a0e7c1a986cd1081104614b8784873f1f3c09d8864855b0a2c3e782ad10790d4e8219242855b007c102828b0f8e0e5426682ad24861b643b1884909290ab6145840f055a22943f1884308ea459a156c47722cd007e1a9846d040a21f415682050986132426685cd0276081414584cd0b560e7c00f8825040621d200fc45b09a2007c006878505260a5c401884504024e448dd87ec873f208c101887086a708143ff888a855b081415682a9072a441c1a993c9113e1b3488b4353872a0814883857106a635f444f4353840a0d4c88b813b099a1e5c3d2839f074a22921cfc5ab08ee1a8c149910a86a708142f0859b072a441c2458411040a1334470882308ee04941ca82ab05520d4c4408339081e48ba1a9c39f0fcd08161a988ad267242e422b886d109e4ce42ae840f09120d4c4568205204a11bc40485a3878a3fb2102c4970eb2405c9a1820508d6168c6e687e08b47236c3668dd6840b125c3ac86d10b4620441029251110d081610287d88b471f0c401925110b1115e99c884f2686132425d84570b45228623a849090db04ec13f888a9013202446b88230afe223a427c2870aba37ac13d814086a737ac2ae414982920d4a29cc5390f3a05d22e4cfa71f8a0bac7f5455d81ea17240a085c90f9e03d445686cd0aba2284916827b104515762ae846b26864ce2424c0f5115a11dc462455d81ea0f142ae47c991c21b343f145c98992130c2e480f50aba0f1424490248abb03d445684c309760aac1549339002a460c19d83390aba06d47988f7686f70ab4154846d01560dea22bc46b0b410056266848b003e00549a1884f2576486c9ce813b08ae11ac1e2801b001a02bc3e788b1076a22a43e4810110911f267c48db488af13349a18457109e4aec24486ab2436007c00a939d0d52188409d813901721f2436688511196372405c85ab08e6105424881010eae4bfc45047c98b561f643e987c11b0e11cc20a810109221d5c97f87c8909f2194107921b25761334464886d109e1054239934308ae08ac249519f8d864c428c0d22923c142e62668f3095270f147f148db8d9a1f6241bc7bd0d9a20ba414c2f91a591336266829b251a20a2413d3c10eb11ffe1448a928f230e5422b87910f8d1fee1cc84948fd31f7436688da8fcf1f2436688a08f7f20dc3ff92510f7d133626687e70fda4a340fd88268fcf4a3413d87e90fce07ec3fd47e9840207dc3f444cd90ca12ec00a800d003609ec13c816d099a418406290b92576460285cc557251242e48975181a302460e1b7887aa303122c266908d086945ee1768e4aa0c3170c90244cd84f2003425d827b02da130c26682650aaa4a349b344cd802a130c26685c320c209e425d827b001a05b414f8015001a06e40db8557010145de22d8459111d133635586a7090a13328b5c0bf1915459e94e8490a04b11b48125117874a1f22885c3a510b936361d68d8c8f8f117422c87c6a20f11ac3c8487d855a0aa42cd887ca1e70e6c8ff50d58b8607c2814c0751996063c6644af985262be459a446f88de4092095d029025520a641481fd10c942967d383591c150d4e3e387e1099212ec00682a9003602d42d387bb2406160c3d08fb51c361cdc1aa849682931b3444784c909760034154801b016a169c41180a124a237dc70d86d106a6052283fc3990d65419e2a985f2a087412c24b4e07a80e4a4a6e6c6cd1179227e1d288a0911722f436687ce9107322c82986ce90fb11b405583808fdf0eb424a47c581ee044409c80b901b5123e83f848e81eb222c44f80f48f230ab4154921881eb1e4407a859f88ce454a246c481095103d607a87ef06de1f143c884810952119426484bb0b3e22f443e8883091a1f1a441c3a7216121f6006801b015e1f24441857b013a0ebc70347ef88d23732335c8912406209207ac7c50cd6) (q (ReplayFast.packedGroup 6 0x1f940cd87fc80374f0c00e814d0296073400d401d84fa09e40058019015a21043d987eb00160074076853c8b43168441c47db85fa46320cdc29f04fa09e40a6814b0036007400580ed029a05440c7819b1086332a2d0c6051165132e13e82790016007400c80ad099603b42d087db10821ecc3f580e9053e365a3edc4cb029a052c14f81b68b43007400580ed029a052c10088432051132e005801300fe132c14f8ca4899706d4432827d04f2052c26580d71e2e072c25e800b003a133c42a80ed1086185c3ed88451d35132e0da800b003202b426584bd002602042ab85a11bc921960058013053e329419a80808cd719ac3ce90ce90bb10b4986470781d21f2a37fc7070dfd1eae80b86d10f550dfe09f837e90ab05340058013029648c465244c5877e4b821bfc839098a0dfc430813d2436215242cc7111669215645c87cb0fda2302262c13d0989214e318901c898b0dfc26288b8909702040dd44c58f9620e400e800b01da21843f688c108c6478436887110026007495d9289273a1314988884a898b03a426280131cfe19dc82d880890a321444298e8d05fe3a02429c2ed05e63a0a428ccd1199e0b9c669437f86fe007400580f3085a004c41c8877010201dc09e87cb10a203a44298c9c86ff04f41bf485381360a24406437f8f96007400580ed06fe20e2403c3b909510dfe1bf885301360274144880690a712f4005837f059203a4428814d0026052c6c98d951b3e049c6cc86d30d96214c172885500e201fc08c818d0ab2015c8bc8da090ab21440748d9f193a04546c88135019a35ea429c0e90016004c0408c9d00ee21da1bfc85108ce002c009828906fe120c254813f0772020442980e9193a01dc81a885490a7026c40648518016006414480ac86ff119c94a83bd0b2e0dfa29cc5090a71213e03b937e90932074422c7fd0c0a2082421c7fd01d21eda420c7e501361eca3edc7db01362072228c5890d5611442b7439b873647ba356c5c30d5920f69f78c9b1976034c6c44837876a0e9453a4833813e027448548319d8639e40888d1c905f3c1c695482583e24e043ec4823837212ec3f240af801e0014057481f88c20274096481191064a12404ce691d4a0f6474a4803868a0e7436387350d7e036c1ad838d00e20ac4165833e8fff01dc09047f9882a124a326c3cd020a101a323c64d0c8e134a3fbc415251d1fd680a8b348fdf4c9c0049096825704ac59a47ed85261e3623190b482f318143c64027804e0644027927302f106560ca850e8e830bc41db87412221019603291ae8c7f18fc8d647e980ce0b723f3c5690a42134a3f1c42d0aa61a023f0c5550be1040e27588f8801b003408147dd801a4e222e3c00d0b8d1f6600688d08a77003429d464f801a193a3e9c00d21791f3e006925e8f9300348fe47c7801a4aaa3e1c00d25651f0600692ac8f7f003492047bd801a48e23ddc00d249d1ed6006909e89a700342694021801a00823cbd06b097e0d3a3c8c259049919ae28284d9214d052622d84770291192601f919c8c67011c9ea45dd8a3a06b4991455d88ea4a82268c05f21f513360f380530bb91266231812c88db148c0f585cc86f700f4163436f807a425a155c3a509310aa67848f16803f36044df4015801a19242e3400d803e19ac3e7828b06f600347828015118a1344207886d27ba0dbc154855904121fd2154c2ab055211b419c436f801a3c1400a88c506f60dbc236c39528290036436800d10c90dee4368864801b0dec335846d001a083c3ec400d801a13343f185af0fc215743ab87a523a21f040fe82090f861ef22aed2930f22125a236c46d0aba13343da455d88da18cc3e3446d86f616bc2369293092e22f49e68395076a441c458446d85161d5c3d2869d001a15740fe82090f2e20ba1bdc86d10ca19ac1bd87bb0f7e005423647c7841e23623ddc37b0f761efe31988dc8f7700543e487b5801a083c0fe82090406236441887f9104a481443e885311224c441d6940a86f70dec10187b50b5e208a3dac66b05161eea1bdc29303fa08243df87b5257e0dea3dac66b001a20dc9fb87b5252648143b1919f0f811efe33587be8f8748143da47bf85161f3a1bdd293092e0dec8bb4797a40a1fda366c45d1c0d19ae245886d20bd0dbe1b78f0486f70e541bd4633801a02da274c29909d1169e23b87ee891f123c8e8455d91c24744428453d81d2365a268c40f2305095612a824e8993099490044bb8a7a06740c78f2e855f154c34342ad88b647ac6bf416d853216d405f91de82931aec34b40f585e20c2c69540b58336063c0ce8d0e801b003400fc8ad1bd603d200dcef9032a33d2006c00d003e006c22c855d10b1006e00f800d0b5605b4268847727ce1e1424a8859055e1d5c156934f20a602e4645885c801b134405a816d08ee007c2d5813b0f8e1e1424a82970eae1d643d290170d3e09ec13f82ab1f8a14441548fa7003600340578e0b005e1f1c26484bb0b4e05247f689db082a18cc8528695111d0dbe207836f147a21ea2aec4d102da007c2d593cd27cd134600f8d8c873f3e9c45b8fc4840b3dc47ab82eb1ec505b610284cd003e22440b68399114905b60b68205099a007c4488459016a16ac24a87570eb2414c39988a5068a0e441cf85f30ae211be064923a873f16ac10284cd003e2244452834502da) (ReplayFast.packedGroup 6 0x48c8ac863d0f0a09d422e82a7054a1a34091847722b2111c36c91e10f9a11ec14b873b1076211c086864504a911ee13a878508ba048c35088af08f62252350c2a7054a1e1413a923f0f5211dc35185ab0d42188422e868d0246456420f87cd05361d6424a83950e161e843fa85ff20364b8439747f58f0a09d422e82a7054a1a34091847722b2107c22386d923c21f3420786850d0209842a988348f9b218c3c28275054e0a9491f8858888f09d43c2845d02460a9c152868d08ee111a3dcd05b05c6019c89747798c8218dc26942a18fea47ea13ac2a111561f3413a88788e77105445340a38146029c010463d884222d2151c4151186486c45342758ef2230c13a8421116a04ec13a8779082a1ee422d880f115e1cec433863d257a216c2d582a28e7709d420a813b101e2282151d0130e760a8a407d28d243620ac43347b98842105442b88b5074a486c44c4779901e04ec3bc886284eb1f3413a87850f7204ec2d788628f731ee445d480f874a225213ac80f0f9a21cc13a88788f730a2c3e6427584ea229a389c47520fd09d63dc871304ea20b623a88948e270a8446a88d3090a04ec4359383107e1814389931103fa2134416820f0ca21ab446747138542234c38986bd25fa19a2439c7cd101e21cc447921b0276219a447d21b041e231c946882b83fa20aa151c2a3054a11d41c548738f9a0a2c46f82a111aa04ec439827508ea228a444c27f10c52216150814090ff11d41c6480f901e1f3213ac45b04e9203e3c2813b101e218a14fc45b053e1c62407c80f08b621e614588ba90af0e94451480f88e609d615382a5003a09cc13a91588f7304ec4314785854222aa397c85704fe21fa298c0e910a10a86150888e87c70d24269430fa652156a150c2a107c621e2150c30f084622543dc83e30742221429883bd05420a8c3c24531912a0e84187865f115e14c439782a105463fe47e690eb1f591cbe25382a105463f147d390eb1fd50f9630687c6861f0f941f18483116a10a443c88a7112a0e8418743e59142120c3dc929511090c3e23c82a705460a9420c830f0e5e414c3a2838d263a0f92403c06b20d51f7e23090b48faf0b0c1608005230d1ee61f18879027a1f341d48806861f0a841518077061d1e167d38fc500ee44ec6ab447b8d1a0a9c152847d0f090f8e1f183bf11520e541dc8889100e04f43eb43e389060f8c267889111750f8e448888f081e10b421387b9116a0f8c149847b114d0f8e15382a31176230c45384810d520a241428621101e20ec04d80e9024e1b3c3a2889707c51ee6448888f027a1f7c14482030f7111ee15382a308f6188c8e391f291232274448842d111e22d411d8203113d227644e8891115a154c40b8885013a4ec498248ad9142223a454c20f111d22960f582529143083c457489d9122223c8a88885100e080c942839d0db21e8c44e902f113f203c140883a912f11e444a4891827a1f32447c13f10c5201e15082a5250a118444b47af88ca201a3c2c7af23e9009e11b8026887b1f6409c416d8f0a10f40b6488d90ee412c9d545a788be169a445c0e9259a049a443c0670f4d220e9d18c66910300fc8e180ee90fb07ac04692f690f70dac9de478585320e942da878490ef11642d3487587b60f5c7604871876a48aa437cec11d9a0f5c762486d964a03a44a646e184321b82331c5f50cc6455a370c6e102ad20e626e819d0a69002e00588388f57002c3d547e780161f9a323c00b0c8d0056005801490d3002c969400d801600323eec00b0fb9171e00585c68fb3002c3ec453b801614ea327c00b0c9d1f4e00587d28f93002c3e447c780161f1a3e1c00b0f851f0600587c08f7f002c3df47bd80161ef23ddc00b0f75134e00584d28043002c010486580ae43920c8cefd10ca3d340c88d6490cb067c0c98d1090c311fc214929490ab0a1c0a048498b5647da422c45b0555210e1da84ae908317c42b485f290730304006936490471554410c1bd007606e240ec639049d205e2419294902b116c0bc480d80120014087437f86fe490a024c1dd00920df2405c03305711fce17b8f068ba3135c2e8472185fa1fca0cac5030e41013e02781948ffb17849d2464d890e19323f5c31d22491f9611287cb826203c2317c6250c5d1ede0cb91788f6713ac9ba47ab890a191c354401da57e124a005c01d001609ec430401d80160a243d58125053600740a047ab850e1f2a383c2931571185e23e8810825b118409645a1831e06747a7453d8526207a267c467095108b6116826889970f448df44b38c0e180c259437f8da21d643fb401d801622e41bf801d0f95130e1018a86897b483c254401d8502168400e92f8846b095c11a437f86fe0a04005446b89024852209d2c10d290a7e824841284fb116c34a419ba03e0a720a6cd631dd60444752414b88d62c32042c6772511002e042800a81db0ef42f9408584062032005c00b10c10076383883880370e94450401988fa1ec2009c5cd0bdd002e13f829f003600640058817104209f43db846304f21ff40a58013103a0dfc40a87ab0eb2404c405401384f212f4267865f108a185c7c5400b802609e425e84cf0016185c4248f8a801715542a9800a802705340a588228017002c0098084803309f426580190296073c261401980160064056401b89960a7c9e182790036))) (q (q (ReplayFast.packedGroup 6 0x29144a18bbf08c2494436a86d30e6a1be49628571039a1a6c2ff828504422c5a444c39d1c151e1635d815b10d60a2423587848d771aec43cc28902b5216609e886a8c77026c44544518da22162224c5c308a2485422491290c7618d443c88878f7a249a43cc7d3257921ce05b92890c6a171a070c5fb01c20f42435c14110cf0a2c0ad483b97ba2f645b6482d8412080452248139352080c4e947838a4e197235dc7830d751e163c288128c4b18945484813941e07f452245a7a50a412c2d347838406081c5eb46bb8d7629123bdc4630af64bcc90646ff90e643e2351c45b092a41249014625951a189451a44b393024f444c242a7985a30a43128b7a834f069c04f809d1201069e531809b12ad056e188815b054e1a8c63f83bd09662bd42358c85027e2f6c1018a8f050e260c2cd8293050231345ab847d11161ec404a85ab06fa07748b081a703dd12ce0fe84b28d47083c259c13f17b50a9e0ad883b17b630ac188820f03fa31fc57a846b027a321429e898282b70c44153815b0966218c37f820306a2204c5488293027a240459a870f0e221e9480b926b203629c426f847d23ea1a8c8fd85b10b6643e42fa88728e9f01dc1d080da8dff080c23586bb841e2a2a153c15b0966218c15383108b7316e4258c77b0e9d0a9e15384b1052604f443c8203103e298a258c20315210a9e235886b027a21e495893a114c5056e188886309660a9c416815b027a12c42d58867041e082437f859b05021e0c3f680190d751e0e5ac89f9047646ec644800b190512c690284b1041e08244fb415b82b616ac4318311096620b43c1813d0502219c23190b5167e00645ac4867930a00644b246ff98960064640415b90c60c4425982a7105a1e0c09e820f041212c45cb897f13ee1bfc23190b502b62d52258c3bd09611e0e149828f1731182e30587830ea120b6235813d105a04f423584810c7e46b435586350b8e083c104897f172e27dc0af86fe854f12cc431831110ce11ac09e8209110e0a9c4448293190608ec1408b58854f25944c2898111d211f415387b1269224ca443c13d041211ac443888905260a3c4fc8b99104746ec12f817b1046002a444c463216a207c1408b32910f255c4b2898511d2117c23e82930aaa0a7438787110f4a405c35188cd0d2d219e188813d10c6221c09e8867105b083c4bf82811059219e31f820f184e2e5c147881f10cd221e1078c27190214f44bf4885852604b22c3c58710e71ddc3a744b390e6218a12ac255096518be12a862e8d6f095435b474f84aa1d3a3a8c2550ea11ac612a86b090f3080c480487383fa2baa246c3bf091921ae1018a8a90cf04f44bf486390762f2a42dc8870be1215e9f690fa909b044c7fc4847885a4d5a41fc0e9169120ee09f831087370e6c9af873c8d8b1b1406d4827877e419a3fac46507721236216848c8f3f15ec22f92c50e6a1e7c90647d181ae363a39fc3390a4a4b4239dc4a71ac51a862538fac8623317439f873b06221f4410186a1050e29c442287630d864a3459a8a908d431fd435081fd15be2bdca0388448feb07f450746a188b607f456f88450eb21d8c80b86c326222ac414092bb0d411f46188820f18bd0c461888bca8f9b160c04f879f0f421cd439b8d8b06b91ee614a901c8a2316cc34f851107151ea605592f08e7f1cec1888bdb04060a1c547473b8622050235dc281167d0c46188873b02124a3435d473b862231ec39d8c790e7e04ec4be473f8d16118c9c18b5323c21b643d1902f18ee09ec544938316a61d4c5ca873f040227d23a9d1e10d82048c14b821313f64c5a39fc1c926c91cee18886bb8d762bc2385cc650e7e478a35dc1f704f62a22188c70b0f720c4409d827b251a1f3462f873b08ea09e435d473b904e259235dc45b10861254480929d14450c463858311027609ec39d8a7c86231ee4385813b06221aec13c827b0ea648b4511823b15191d4e3fa8c4e8d77261423b82790d750c463d48311074a30fa188c47704f2116c24a87590da20c44915924304f6288a188c96504f62404188870d12ad1cc62d584108623095422d8477092a1d6480b8279124a1a5c2b8908b129e107c03b83510d2a180c26f87d10eb61b2c3ae8731120215dc41d85ab0b6617ac3a9852d0aaa1c8c18888e910164d8a41dc90108ee12543ab87a508221a7c4998621280a080447447a98f520e9462747a9930a09e43d448358b824b42416cc7d04762d52415d049281d209e62592b114e1205621088148e5f0ccc9b646bb88b6260439784210d75203e210922e8feb11dc5388c61245d1cbe39789808f9b0ed462f47a996b24a743d447b984f61ee239dc73b08ee26149588c808f7329f40fb8aea8f53116c422849508ee313a385c7a90e1631fc1da8c4d08ea09e45ab813b1306117463191668e17122490a827b0e151ea63d4813b13051ea63d48c8508ee117413c918116ad1ea61d28c4c82db0e940b6478584062b0239dc84318bd1cbe38c89248e172bd40fb8a8e8d432bcc38c8aa88c7b108422d844688f716d41cc91e4888f1aec38c43a3874612ba153d1d3202a4c42152c827254509d629287b884ab09d412a81251109095612a878504ea117415382a5088e22ec3458123105a4562223c29b11110a8e27c82c084ab09543c282a30c7909563c2847704ea117415382a50d1a) (ReplayFast.packedGroup 6 0x8bc1fb84e9013e24fc1038b02927f116449f44e987ee08bc48089a9110a284c50b93a1027623c21fbc22f1352221427483f703ee486c4808a9d15464e84482c13b12151fee2108a828f9b108448344e99202116427481f71536169c09d8904845f24044d48459045e1fec90d8a2f16122a443e68a188ff722144d48901045e1fec5058421160e1c345724a0b88b2125c3ac86d1202e4894901813b12391fee50584750ff61d64368813b250a23c2517c9a9045e28bc4424a15960e480c50a4a2f920204ec22c8477092a1d643688a2f11821c34915891c918323c42d38a16845f28e41fb88852436230420789010276122c05988331c160f042a981f708b229ec9f88475017e08ba51cc88510ee05b4480813b1551230644288c107ed23ce94288fe9183486c480848b027602cc4798833118123ce24b87570f4a240424591e30166293c460ce131c1610ac1e0488d918224244468a2a9183405c3689285120e484c479448f88b2123c2d38a39246e2a7a247c907091e23d2401c0bf11810fde1fb847b827622121fbc901135202cc24383f708f61aac84685ab0f022ab45468802955b125c7a58757156a414c23a834503c20e4223dc90113522ab423d8a8d817e2a3255aca4f1c250fde2438901081e125c3ab9053156a1aac35485ab07ee44bc05c839915512ad62078aad892e240455487570f4a478c0fb8a8695531d6436881f7250a23f2550c1f711f9200e546847b08ea1fec35587570b562a8223dca8d08ea1fec23d87590da210844014aa1a0a60e62548cb0924062862546c42115151e163c28d288a8315042f84a63813a027c4784a4f813a027c47e4a2f9226494450549db88ea1fea4d4c27f110911ee14c847a8ff711643fd405980b228ba4a7c9a913b50e661cc894e8d4f12fc35343a388ea0e8a431c68f10c5214e14b8852948b0c6489d4a3d80ba43f2405c4e510151f6e26d87da945f145482c47b786021eda429c10110a5102e180840a94470a441478aae916b116c45a4a0f88b6007245ac421003922165078901110a22d41018a5e916b0e9445a4a0f875a22d2442c885116927ee5b99203145d27de4cb8aa1083a30ea49fc6a32406160c22091bc91ef4eec5e98bd508ee12543ac86d113ee23dc351893e93ef283c5d948d5884225da45aca2313f627dc51e88b515b62354a0a48b5852222d460c8c1708ee116ca0948b588ea22d4522849508b6293a51ec9f715aa27dc4fd88b505222a2451e4a4f83ea29aa51ec1f5243629a24fbca2313f622d44fb81fd147a282c5748ae708ee1a8a51ec45908ea1fec3b186c3149e1a8c51e4a4f966a2c224fbc8b513f6288c5278a6308b211d43fd87570ec6414c36189f7151e1a8c5464a8fa6222ad2546d31114092a2e53b8c59083a25aa544c421281929f69888b8e94c7080c5054a4f83fa27ea522c75703ea1e948f18a6c947b2cd450c4a2385164ee2507d251148527de243930f269e16ac4fb49fb916a27e655f81f7148527de05c894e93eb1084247c477091d276e4ed8ac5040e281a4edc1ff03ee29224e9ca07013e2aea4dcc9b913b605b44e949db93b62af24e9cac9157a281c4e98aba93b707dc52049d388ea1a8a309d3330c26134a2b7c34d0add26e65278aca9353083c0fe82031425260e0dc91750379260601e82c892ff121c9c940278a26009a3d5c5bb0f551e163c28ece92fb166c4ee496580fa0af419e480398764a144cb422f90061b520f1cfef1dce382c7f58f451e2e469428181e3045d253e23a91ee914f3a0c0888ed285a71454169472988423082200c7290801228e97280d901a233123e8c8a30fa2229a4a1c4eb27511216242930e87970f2c1b8456b812215aa2b2c4b90ac924ce71c80cd1a39249e078915c924b204c8824107820e4842480c27b116923e619c8341007a4fd2124cd2904923e02474c4b522a9100e985840291c302bc87d48df80ba446246ec5f11082173240cd08f1031236e46d8cc501a6363a46dc0cd019232c246cce971a96044477048d78dba054a46ac45b08b22b62469c54b26891fc610987f091a30c341808d2c919f0ce401e8340919b121490a47c98be217bc29f87c89197112c95b48c98a4a14641a048c7841e07f410489b8918b07f448c438d88ea0d141cc838c9187484421e48c18b56322a45ec53f0bca4ba245dc4fd03b922e630e8680809302a46448048916f06cc0ee48b5850e4ee205dc0bb017a2af2459c56d263d22be10488ae9163083c0fe8b00915f07f44da48ad97a242fc58a458d8b1a16543d5459d84b24c6a2c7c59d0b1e134a451c0d1114522ae1da83a5075a304a454c0870095229e72c88a38192382a414d2230e4220a47c748a185260a64556489fa0ee00e419f489d874a0eb460c48998aa617aa44bcf811d9e045469442d98796101a0c1c2d9030614aa052c0a502ba0772448c7150e6e0aac448489588423112448c877181d223e031914a911705b46074885874a0eb45d8486b8442216613f815a905b125c2108c829027004400280f28d4f1f4c2df86a68f0b044473f46bb98c2317234dc7c70bdd08860ad886b08ce1aec1108597077a0a2424184a90d3620b42f988130aae10ca34dc3bd08ce120c25485970d3619e42f942218f0a21640ad886b0512069c11082031522298c442890084430a240d38467176a)) (q (ReplayFast.packedGroup 6 0x1e948eb8759202e0eb420a89fb0de21af441180990d66221204cc3ad10ee1d5c3d28759202e414c24a83450a22077c43b8759202e1d6c365875d0d8e0eb42e7841508b2200452681490d2a15d412a86f5042201d49b1811f01d6039c07f86b7013202f406d46bd875a26e2351c3ad13a62b2449f8a068b4f08bc10f822104c20f7414588770eae1e943ad86bd0eb2405c39983ad082a48d42d386230ec216ac35186f194361acc58e46a388b20a7c96b8a4d0a5a027c2f58571258a12522d3ca4b0d662faa1fbc43115250f761438261a772087e10f8260871704049574261827608bc48080b3071620cc1ee82611bd10f761d683f7130a242c23986a307b90fde22c86f10da21d6415587f7189d0e2e13c83ad071626144cb892d053e0f7613f89988717116437886d10eb21fdc416421f827609fc1d6838b08b211dc20a84930eae1e948eb827b07ba0fdc1c5827b0b4e1054384825d0ea62424100821f11dd1d4e22c847709261d6436886a311e51c2623b841508b2124c3ab87a50e1224244ca82010ec223bc2d5937b12211c2623b86a311fd169e20a85a708b211dc24987570f4a478c55045a788ee2304359891c87bb11dc2d3922b15090e2e117885884e71a341a285ad206e47d41c583dd04e61c2236bcbd90c462dc22d7ca712406313224acbc7240629021fbc9390d4623d2152c687049e09342aa853f030d08be1fb921b092a0a2c152822f276a30942c1c29311220a721fbc49505160a94480822f0b06080c1fb4583892a0a2c480822f054a42342c38583040629b22c1c421052616bc2c18a888b0f080c534422f845e0a945d94495845e4ee21fbca6914be29ac5188475051e22d2117c5872436240411782a507ee30e4536813b12c24ac413f8c3c87ef161c11782a50dae04ec455847727a612543ac86d10eae1e9448083f7108648ac13f895e87ef0fdc52f859d273628c236bc22f054a04ec4808a6712b648b46094587854a08bc2c38901040e29822c3c901182611d409d895b186a203c533422f827608ba2c1c3a5182d08be2c1822f119a227448086d7120a4f4c13c8583054a1d4c13f85868ea70e94152895312024f4c1528a5f165e2de49348213039a4c5a36bc583045e233444e890108ee160c15283a514be305440789528b0f1a344af8a6b17061d4c59c4583827608bc15288cd1202160c4b08a6d245a30622c1c27927a6240423b84950eb21b441fb922b12a911ee8f08b30880325748f08b3687ef0fdc47d42a588020a9423d88aa854b100490d82a488df11645268a49148215ec80987570eb2414c399846f07310a9615282030b062404152820f15010a96152828b054a160c24583c5120216942c3813b013e3fb449f85a38afe2fa22c3c901027629348588a48854b24042c1848b028209fc059848b078a169420e82a50842125c3ac86d124a2123a152ca8b08ea1a8c15289948b07100423dc8cd045d1006200820312022a1c200940710ed100620088ab08f60a2c36b847a891f027c2c38e1a88f7100448085a5091611ec09d848f013e24fc5f4857f0b45123e24589010b4a29249648a4c88f7122c48080b308f6027c4f1447b920202cc24585a5078a10767f68e0b20da02742bd890888030eb4200828b027626a420e813b08ee1a8c5e9441d97de027c49f44018dae2404059840108b211ec47b841d0b061d6424784948b071b4480b92512406027c6f48265040223ba20ec47b04f2240422c875f0b061bc43688759055610723afc90108b2122c23b84950eb21b4480b928511ea242420885ab0d2e15c42f785eb0aa60f0223dc90108f6123e23a8477083911ee22c84950eb21b4423d86a324a2265449c89f5133111ee9f8848f250a1f32200c5cf08b208bc0ef83d3269e02e423d813b111612543ab87590eba414c39986c7135210045e4809f01b60d141cc887f247601dc28692610efe4a0a200c459092a1d7436387590e661d5c829813b269e02e41e989a9013e036c03b8bbd068a0e6443f85b30ebe48ec200926093ef08044e849a9827622364808a42911711d423b8bc888f711ec36bc48b173511ee2458141045e2414086890108b22234445841d1066108415586d70eb21b4423d488d88b211dc24a87590da222343519251040223bc488c25b2531241612e931a911b240413c888c883b29ec4b7841d18b5222e4fb8c9482ff17040bf488584022762402c09f11e915062e085408f572d949018a288e2706ac2f842a5953e0a9464846f1a3c2494451646d7933225bc389890a8c0337ec6cf8dc51ba638346f7851505d6064c86645878afe476a2c1c901120911ee94392511545074e2c1868b24a2028436786d526561c1437881d2855f10ac157434782461b5c912422f88f608bc4808347141224449168ad2868f22141a3813b04fe4f1a274c3b5205a35fa1fbd1e1143d0d1e117834703ee24040ff8a66868f240411783f7068e486c0fb8a6c868f2214117834702762404274847503ee29ac53488fb25420a1450f44e9920213a21a3c885045e240409d8347084207dc5344347845e0fdc243890109d202fc1d282ab0eae1d643ad9053202e1af40fb84750b9e29a4536880511f61aac3d5941724d61aa42d584d50c0218841c9839125ae141c1a3858689d307dc52f43f7845e222a157c64504ba0aba117c3ad1352) (ReplayFast.packedGroup 6 0x1c0c35f87470889244613a92888e131c244cb86271275243e1488a0e9217188c40a48fd892a14ea450c8a115960a545ba4165831a05923a9c69d0ea51b5e1e986d68b0f31842c346b3881e1aca47dc4b9096123de5fc91388d4f12d435344578efe2aaa0f1c45703c5227e44f80f2888f00c422348f3a7ae3c5a477c871188523569168c58900b201449741a191aa073c0d048d59c1e3c6a468c2ff1a891d865e98761148522fe468896e828f051c45f48d195f225aa460c525219522d67728fe107b23f0a455c91d04fe243a0e9c12303a52276543922d1891225602193028e1318c43844891927235fc5c741478d1a051a3b0cbcf07462ef2156c761055a25a2445c975108625e2442c2090406269243bc2090406238a0c4d10310ee062243fcf6307c23dd21ccc09d073121de29384088b43188c4e444578b42115a3f9c36306d217a2117d3e1045e40ac3f98df290b33f8c77383d91f8920fe83290ca90770bcc7e3483785064d52417c679046120b610189ac8d372ef42d68bd48a930eec2a087bb0a921a6a40dcee107c23ee2037c17d00f601ba37bc6230ded203e1a088cf26b91dd63fd8895245a23522c2c7750b09197625c84b50cb9200e2c985f29003465c26947f98aaa1a223fbc5ef0be214fc3dd47e988b6311a3e6c45b15dd1ee61d28abc8eff1dfc3dc8279154d1bc63788abe8eff24043bf47b98ebe1bc49dc87ab82762c523bfc75f03ee28820b2c4bb02ca4cd23b1c1b910424e7a1d8c3b1074a2c8a156c8fd055a25b20fcc98f03f2241a3afc2790ebd15261dd85488ec320dc91786e08ebf122c88747538dae20ea394c2e30d0d1c2631189368dff189c5d346f78cbe18943138a3a8deb30b43138b848de307f4480820314191b861da83a512d11b3601b90b68d87159c37f421188e60a3c22d82108d27084c38886930dee0872349c68b0e1e1c4438290170d251af60b391b90bd51aee68e8d2105fa3462341c6830d671acc468827c8d670bec18383091a611a8e6a693bf05ea34f2341d3fd1a95193e02382c48b6f4bb49fa45af9a4a39f40888eca8b4f220c7c5457f8afe2ffc63b45a581ba42822d1c51f09a5161e35d841b18cd160e115906a8aff106420d8c008aeb0d2c01045118c1a420a286c5470f8d12c60bd825f0f82093224ac547091f16542f9447b8c9e46b2237c3bf13190eb621683bf22a509ce13982da814311842bf80a124a24724879431188c204aa13ecf9d1fba0c0c6a642738fd208aa117d3e1205620ba115c521203207ca0d3cf611bd20d547bb40ff8a8e134a04cc49125fe1d5a00ec01d050a09f40738099045e122c188841501fe069c1398bbb182e0e94115849684e70264073827d091608bc18880ff034e116c1c687630d864c445d941a796d207f4557928d04e503fe13c801d803a0a2c07f401d845e03fc13e80e70132069c433841508e60eb40808bb3051e4c4400e870f08761d1497e83e6875b2e0c5b4845b041e00745bf928d1445069e09d80ff813208bc9e980f101fe0e343ac86d1075903fe48080ff034e02cc6d5444789ce1b8213ec27d0506111a22cc20d1399111e13e828b01ce4aec223827d013208bc1108459050e161c237820314d511be14f8203143d11665888bb9053e2eea223c13b04fb09f414280e725760264117848b0e5210c407892571d4910060748b3084fb4ee413c80e725764f1c117809902b60e343ac86d1080209f48f08b390da209ec95a8a1e84e72dfc1078b6881cf09cc14593b5013230942238273045e039c433444784e6026409d8bb2883b10842234273a7a609cc04c822f083a08bc04c8273183610543668c24883b255c073896084e74f4c1398099071a1d6436883ad04f22eca1d6c47b12a90e6604d8a3084fb257c14f891e84e708bc04c8c1a83b31f04341409988b208bc139829b01321c5439b838d04410266117809904e6107413e846f07320eb414581d9041e080c54d41d988e64aec0ec439988b20a2c1cc87110e2a405c39b89db071a16ba1ccd2bb251a0a2c22c848f071a1d6480b83992622480c0fe8a04891f4c4451a81f515610fde1078c56873307f4547438d88e61fe213ec41d051609cc101846f083a09cc04c8459045e122c9fd815b08e6124c3b186c3071a09f41fb438da62228ca13eca8508b211cc249875720a61d6480b81fd04fa0a7c1418a2084fb173c34e8459142a2a7c40d8a770b861a5c13e85810aea08244d7921f01720e641c682830a1a1eac2db860309610fde45583f688df0a1c20e43ad85360882139c09908b208bc1d6890104e60884239841509221d5c3ac90530e66405c20e828b075a116424a8345091e11bc04f92030b460d72237d2b908dd123e94680b710061a8a20ed3b904e70264117890104fe09ca1eec09f013a23fa139c15b08e6105409d8273251a0f72139c0b3075a122c1e285a504e610721eec459075a12443ac86d10eae414c05b85ab02764a141ee81f714150f7647e916b11e109ce1d6922b091d098608087b8843f27440fd8abe81ff20fc4b84099813203fc1ee84c28423105400e41d983b229f207fc09908b2160a073c4151c0d026610f8bd501320f74117821f044248d40738207179d039e43b87570f4a414c3ac83ad08b229241398a4081330984141822f043e088413083dd246a169c14588770eae))))) (q (q (q (ReplayFast.packedGroup 6 0x48b4917922b24d210842b88b4521160ec207ec901003a288207cc01b120203f400e827f023d03ae04b8477003a006c5a688711202288200dc01d0036248a04bc01d00062d4200ec1f9012e03e400e80eb029205b420f92430da21b643ac87a3108a49ac2b8908b17e505b60fc825501d6052448084770036490c3688759108a0e8a0a4c45d24861b443ac82ab188d03ae00e825508ee03e40fc809700360524480816d01d6107c4a640eb88b6006c4b188450eb2405c075416d8036222c47f4149803625e207cc0971202006c3ba409784aa11dc108801b03f24f1412a847701f200744988297246e4fac48085ab12f223fc4bb8149111615c4984908b0d7a025c47340f9803607e49e2825508ee124c3ac86d12486095423b801b03f24f1470380f902b625044bc863d120a25da07cc01b03f24f1412a8e0708ee05b44a08979121625dc13d88ff1116208c10080f884ab095400189011139095600d800312f5084622e929e83f309fc07ec01b277103e6473801b81f20a1c00d875f0406288207cc01b0ebe1eaa00dc16d01f20a1c2e7801b03be03f423b8293166a1ec438787110e2a1e9480b873723f6142c0fc845b24961a54422856709be180c44985b883f3006c143828b03f103f600184c281f3006c48082ac81d747c48454097810e03aa00dc13b04220abc1c68287012e006c22d875f0006039c0b68bd128020eec2a98bbd108a0e943ac90170d2e15c407c88230bda1cc45b540f9948618644e84097871a0a1c1578097042103ae03a8398812f116c23b84930eb2405c34a86070eb61b2c3ae86c70292006c347800301ce217c5e88a430aee2ef41d283c902b6121c1da8b6b052e104494585b304aa0e2c5d4807727ca048407c80fd01d61f1404b86b68717173c172838a876b0ed40b643c982da006c5e88c8716d60ed641189f687330544682438d842211dc1578bcf108622321c5c62f077610ac2a98fdc855f0a2c5e942118276000c5ea416d8efe0abc0b692430da21d64108416d871605b448a42af84fe0aba1c5c13b055f05b4378421182da1f341558adc82db1dfc108868d02da0e341da827f07320e2c20a841f1202056c1e4896317e629bc0919243055e0704367843f170d0f26480877487170e641c6827f042205b43bf84770fd20e2c24943b5842205b423b839912020e8e53788ef12c50e6609d838d842205b40fe8bbc87171d5c3ac87a50da2478c921896286ff1b942f6421184222404001889d12f5084609d800303fa2f520ecc0e912f5006e22d84770839000e00d8003251a1dfa001c75f000503fe59c92851255000e07f800300360a1c0ec8203144d076610780038036000c58d848b0282000c00d8287040e286a00dc0ff03b20a2c00d800312020dfc946853b24364aec110847310061054108890f040628121bfc901055a006e00d921b03b1006e00181d9051612241bf8bcf251a02dc90392890b56188400d437f8516000c2e782870ec10d4e922901c83b3000c24581d902810ab610782031501076614581d8853f080c54141d983b203fc14f8203050e2a0a14fc00317a107660ec92fd102907660ec80ff050e07e61018a8483b3000c5e940ffa772000e13d827f0ebe000c07f813b03b207e451083a3256224820fcc75f168624a49168a2683b31d7c495811f945648b45a3400384fe122408f81df01fe04ec0ec921b25761aa405b815b0c4216ac13d837f0dc2105424b8759202e11cc1568003112223d2001c415092e1d5c3a2847302024e3c00141d98276240407f81f907160e3437081d9053e11d44b541f983f2265446a8a9e83f310840fc890912da11d444541f986a60ed40fc429f83b212bc1c58906823f09fc08f41f99922157462b411f81fe1dfc09d811f053e24040ad921b07160e341da81d903f2246a1c6c98f0842484c3d086e127650e2e921823b0db21e8c63683b50eaa1fec1a9429f8efe047c22d8489027603fc20a837f053e0e343ab86fb12ee4aec3548621071613a41cc827b11e10e66244813b25761aa4310826104f623d21c5c91904c22e3a08fc13b0efe03fc1c5890102b6486c4bc845d24861b443ac82ab023e0ed4a078c58871704ec3bf837f12f10766415921281ff04ec13f81d9251a4aec05b85ab2512188490d815b017609ec3bf829b06fe03fc48988ab121a0e9422d800283b309fc946877f251218840ec89010716241c0fb891a8717205448e81f712110766946877f2512188422e890124861b443ac81d9055631120ecc77f102a4a8423a8a7903ee2b9a05ec25f03b1026638484b28007040420a8473092202643ab875b017a000a15dc3c5078e163c15d423f8da61b2c9b1411f953607dc58140ff83f607dc47140bba51a4aec3c0853b0a8e122484480b70b764a2428f82650f664d9c0de882101fe1cbc343868909f61f4a039c3991009006e0ad844508b62dac20a847302021c0c14a8abd0f72006c04c87570eb602ec001c6fb0e8a1b2c11f83e707d20e2c08f83c900e6000a381c101082a4074381873700362ef2222c47315922f1c5b980bf052a0e9420a81010889200e00e8203041207f44dd8a1702be1ea22c2c5850ee11d1e7a38f37060a34322f7c54b10051116222901c81ff17bc2f985bb01fd1c063808b148daf1b5c5f6862716e91c060748940813311cc04c44458e02) (q (ReplayFast.packedGroup 6 0xc0b846518006284231ec00315f918be0018c308c33000c4c5461780063042303c003185d109600184248c07000c55945ed80062df22e4c00316dd171e0018b9c8b73000c5cf45a780062e822bec00317e915de0018c1c8ad3000c5c6455d80062bb229cc00318cd14c60018c6889f7000c63544e980062f8a261c003176d12ce0018be08963000c51244af80062d2a24cc0031631125e0018b5c8927000c5af449180062d82245c003146d12160018a9688ef000c539447580062992239c003148d11760018a9488b7000c4e04451800626da222c003135510fe00189c28843000c4ea441f800627fa20ec00312b1105600189728823000c4c443f7800628021f4c00313d50f9e00188ea8793000c4fe43b780060eda1dac00318a50ec60018966874b000c62043a380062e221cfc00317810e6600189e68717000c56b43338006245a15dc00315c10ace0018ac2855f000c57d427580062d02138c00318a109560018c028497000c5f24175800630ca0b9c003191d05760018afe826f000c54c410d80063002083c003164d03fe0018a5681bf251c04e8bba80b301ac02f833c802b3c0c7588f00801b070c0c6817b2376481407f813702e60b940ae805901be005408381dd037623a489084f306660ca418e84b90576003489084d511d241a4279856903be08cc12a815b021a05d412590a90a721b6c38d841b0d42497473592a51e39092e7a583d91d6e411c757417582ea14e479f8e6f02263ae20bac41b1f990436086817507463e4a0bad0a90db61c6c12583d902ea399a125cfa924ba3c620bac3d9254e3b52086ce711d76044c7a3410782e6037c8dd920502f603fc09b815d0732057c0068253020e1f62006c0c100190056902817b01fe04dc0b9839912860abc0ee81b10496093400a810d20f1037e8dd9205116603fc09b817b02e6057402c87d9078a037c35a405982f6481407f813702e605741cc8287050246ec06087d9001a094c02c82b302be09c202cd20501fe04dc0bd817302ba46ec060800d04a6147c94c82e5050e0a040c681c303be08cc0da81af03ba15a489084f320d2135427a825504ea03c40ba80591e2e3e747f3917f1d3101661c5879321321b6c371872300b20e8c84390a91ba9016676a8f3900b23e4a1c5c0d71b8d05d61c5839f1e1a0e941d881750dd21c7484d8dca8763035c6df43a5a27a141c77d439f8f26426437186dd0e461dc439685090a0e3cec84d8dce87173c5c3c9909907161b6a0aec15d00fa0aca1ccd1bb02f6097c2ac8821001505ce07f9205026e46ec0b983990a2e250c005855a873305cc8dd817b0732075c94d884a873303fc0ee815f240a05cc143828123760e6499d8080873305ec0de825f01821f64006825304e303c4083417384e246ec90280ff026e070c0ae81dd02f6448427581bb007213d426a84f30ad223a401191ab031a077c119813507320e7c1d28f0d21321b6c3738f3b02e646c402b8ed0874b411c874871b0dce0e948548efe874b0e8c77d90c91d650e8e7488fcf22fe3c3a1cfc2a921321b6c37186e70e460e7c17382fd05720d546fe439f873e3e4c76890c91e650e7e17890e31e710e6678b90990db61b9c1c5839f21c60e6479a439f9db63eec8648f3c8733438c1758f428717411c7698f3500b23e3a159c38b03b909c609b83c2820f147c8ae81070b8e194a0eace831d320bac746413781fe0a0490291bb02f6418494885bd03aa1f1c258828704f609c42b885e303ae178406081bb253622cc1cf91ab010200f41598397026e172449e4397872e0e944a4439787520e744a54137826a050409b825310d2192c251815b12aa21641ce88be8567020401e91ab116616ac05c8399072e04d40a0813704a621a42518b1505661c1c5fe439f83764a6c03e8021001a249a1ccc0e92356020401c8135028204dc12988690c96128c404815a872f2d1c5b38617167109c68dd80c101fe07740ae817b04e206c41adc00d049509c607f81dd02ba48140ea87c704f60a1c8dd85f311661f641e786b5028107562ca934681ff0a1c8dd827b050207540bd9353036e0e5c1cc825f012a0e7c07f820f18da08ec5a640ff831a070c07f86d50da61b4439a86cb0e220a74138820f186e32445b1846101d24c5c1fb884f068a0e74823835a873f083c4ba439984be42ac01f8701115a16a4756439783aa05ec8dd93530376152c90285bd20c20754140827b2376023404a85ab017205ec25890ab24de010c01f81bb0bca155c8d5839907460ed41e483b1072e08ec587439790a20e7c0748b13072e2c421e4cb1f0a622eba1dacb1d0a622eb21d8cbb90c2e2f121d1c3b112790e661cc83a305260ec44a5933d12910ec61cf83a9074b0e844a943a392de25844a88397073d0e661cc83a501d20e8c81c8126874b2cb459d83a9073d0e8e0748851181640bc6064399871a114407fd3a701fd0e3614984988717448427581ba855f13ac89042ab82d64a2213ec00314fd09562428651114908460018a47270a2f8a0fcc00325d505b634186b302da09f417f8fa882db0c2c9f1414980062f3208fc0030b52169a084c003259503f6001938681f324cc06880d9196903ae4f88605137d039e9ff857d0af6298204bc003191900760018c5480370424001c75f003a000c075809708ee006c07c80e701fa) (ReplayFast.packedGroup 6 0x2f40b880510eae453a0c0c0510b2e06042f441d58d1e02f40b8842d00a20b049de934b229d061e34780bd0b3e05c2087c1f103a902f605e8467021e16442c487c10b32165c1428051090604f407880b305c2154c2f3853f0aaa41f425487bd02ce19e433f92f5049a2074412818685c302f408785910b121f0402885f105c2129c34042e18d32043a152c0b31b2e333473d8e75060a174205ec10f0b32165c1429341027602f2127c55d10460fa2102c203026d043e145827f021e05020c0c53f0a8e01440a5860d1001043e02885eb229e19ec33c866d049e1c5415240bd800603c4059821b1b55014602885848007000c257406d8b6e4b42028c05108ce454c03685e10cf2453a036c42d00a21dd4144828507ca052c14580f100da44cc05e886d0ba202cc0438c9d01b2367205ec06d085a0f940a5914f277a01440c0406d87ca10b40a5914f277a16242c88285051603c413f80510eea0a2405e806d04e6043c07a87ef02fa0884059810105c2081433b87cd07c201cc6fc42e18f420e5c07481f183e23a441738e8683e30bc4200417d8ea6159a087c42d07ca453c028877500da09cc2c887c70b82162405e846702964ef4142828b01e209fc144886d16ee191408781ed05c24d4c317410fa2be05f42888659021e120c0f8886925e9144673280d11c3d01b61f2914f0b22162405e842d02964ef4142828b01e209fc0288775051216e403680f510da191417085230f9e14442e642e181ea06340dd8763273e19dc40682e101b23992322cb7702020882170ccd1198e332c3b58cde80db01b417081bb000a4e7a2dcc3e5229e16442c480bd0b7118be11085d10fde04046c845b9885a237c02887750fde15b624181388acf3b8c76982eb1db5100617e8e8087cb01443ba842d0c1a1844899867d07ca0a2414288410be61ed42cb93bd0ec605940c089b303ee26820c0c08701e90146347818102e2129c145868f030205c41de8289077e01442e885670c220b0413f83e5050a179420091332356448c23f806b0271100607887d307ba10049ec41818ace183430883e505160a142f2827f0b0a119c1de8289077e014416085d10c5e16e44cd825f0d0e171432287c1030215b411780810012482435745b9885216e2317d13323564d3a2e8c83b24a916e624d866f0cfa093412787b50ada1e6a2c2c28b1735159e2f184d7851609fc8a7814087cb18441f24493826a20f20f8c34f0ada07c2121c243026a228a121c1a9010e090c83d88cf0d51121603f808700c60ce2221c19302aa074436f87770ba10ed67b68f6105ce3dda199c13b0de20cca14ac415052a0ace41b84ae852b08ec0b8427780ce453210ecb4d109631b20fcc21d204e4c420cac4d70ace16140ca41e9892a1f1c3e4417183d205c49a040bf873e02fc15940fd83f203f210dc3dd108611d20f4c17109d221541018484838307f431e41738c620a820b8c01b04fe16e409d8619106e124c0b9928d016e0ed431e85ab02e2070442c41718b7218f414a80bf042603a4091821b029e09dc09386cf0daa1bcc82987050d8e07dc0f484430e9e12140b8916b04aa25f43174277812a027404d862f25e212120b9c8370926084c09d861901d2048c0b9868d052e21c413b86c110ea049a438c83702761864438887581362162438c4930e0609ec0e2848490b309ec242475ba08a1fc23acc13b11fd1d5e33c85e8845708ac89546ff8dfe391c1738e4e8dff0bf41788e428d471a8c3ac87570eb634fa37bc6230dfd189637b8624909f419483547538ea60bf41788ed08e271c4c0f7484b8c0a31ba075c0eb13dd107e274801b0412107c90288458b56170c0b980190769210e04f809b08391ade0e186b69077070c1ee809b129120ae6f08daf022a3282414c829022e044c64f48299b22045464e481591f21f8a404ca6315a920165a680e912e91f4e3e98e811d220c0474747d38fa63a7c1748e868fa70bd43e948039c1a37bc1758dfa8ff7045418681171ccd1fa687d91728fa70bac74247cd8f9a1f4c7f482e71f611f4e17882eb1f491f367e18f9705fa3f423e2cfcf1f820bf47ca47b99eca3b0408a8d1a85330f7492b429185220acc14c824a85230a4c148815c8f67155404347ab886e23dc7be416782ce22a222bc45703fa12621c5c4c303fa0e2a35ac1f70d691a36346868b02e51e861d48b0a8eff2ecc04e89408eeb11fc21484ce8ec33bc46b581111d551d7e7618d1d022a3dba3aec42d06811d6e3ac82f11ab11d663518757060e0bbc6a0475786160c2441d46a38d464efc18682f71f751d1619091368e4321d47b540f58e8a20a439080f48eab13d494047539dc63b741738ed48c4f333c66982fd19ad168631385a088430fdc210841f07ce118c095474590521d1417f82e71a811d1669882f31f2503ce1e680f28e83448c95e473784c61a1a39ac1ad03d91cc63a986d717b91cbe9de88ba8e5b10b41dc84ce8e2b04d40f8423f81d208fc8104635a51218d405b851f110e14ea073c0e71509104609d84108e1304d43c2470381d224d48b646f1847620dc22b46e1896a4df235ecf411d7a0f847a946b79066026c4b046b583f61112359c4ef09ea17ca2bdc57b11350dee6998d4f05ce350a197c32f06f51aa60d48a528007000c9cb457f800615fa34ac00311051a0e001874082e3))) (q (q (ReplayFast.packedGroup 6 0x1fbc07c416181964354086414ba2de0772065d359020a042c0a580cb014639040648de881974d6407b8161077a052c08582e501f243ec065416581a2035c6c1416182e220dc0b0814082974d6407b814b04d204fc09d817102c30a54208849700ee4eb20a5c14b26b2042c1728583050220dc1de828526b2042c172816102ce02020b0c283106e11949ac883d02c202b41a581ed07da090a0b0c16102c9059e01b803d036a059c06480d11bf238141758dec82cf1bfc7228e4b05d639520b2c83d008603d483d81f30ffa059406680d922f639120b2c37b02ca32e465d82e7196d05960688f171a5a34f40948d0a829701a49ac407980f2004a096c3410d46004a095c06b2299043604b8f8c820f1154048813881eb0cf407a801281db08bc009c0ed00262ea2076c13f01d903fe04e898681db20dc0ca894d020e03a4076823b1136043407f812b16ee09740ca894d020e03a40e18e7f039e1e3c6f4412b820e03b40ca894d26de03a444d86d30df203fc0e6916c81ff09ec07f40ed84fe0952009c01303fa2b32009c203032a03b44a68013025a15f4235812a825b15f4144846b041e301c3c6823b051e043431f8b768027004c5fe40ed8afa004c52e846b2069004e009820314a9004e00980ed025a0a0459540ed8afa059414080ed025a08244de40ed829604b42be828103e204342aa80ed02ce2c82076c59b01d907c61408b350e22405c8f6901a829704b4095c20f025504b6096801317f504b62be87ed02c904ae1408b4c802715f409e8293129a004c14485d1025a2fc2009c289041e15f400983bd2065004e10780130b2e40ca009c57d0906004c81a804b08664a52009c20f0afa1dd40099033129a0a4c14d828510da03c473f8b35025609bc387843910921c4a009c57d0eea1a740f882850296186c8d0801283e3083c56781f514b1065609e857c830f10a402588b8821b061c5d581f1021a25341448c09030e2eac0ca8c0b05021fb4594410d827a04320f8c20314b506560869147032a083c6024195821a11ac568818703fa2eaa0c3c13f0219059e94286d10e220a4c104820303fa11849888b77216a2a944de8a1d051200320b2c13d129902f616082c7112a4a52041c44b089d014623f84bc80971a3c05e8171027e012c34780bd02e2119c1d6404b82ca1a3c05e8171050a020c14481670296495c1ee914f0b121644059804b04ce1554160886d00a219dc3bc822123ce10644014051817a0a140b3804b04ce1554340868f017a05c4142804b04ce014425387e081071a3c05e8171050a014402582670aaa020c25385f08307189c0c18e8306163a1a0c1c30505fe3a62041c68f017a05c40b3914f0b1216440a582850096099c2aa86810ef2020c16093cb13020efc0c0c8c925d9020e0c0868f017a05c40b3914f0b221624142804b04ce1554340877902ca03c402891310296063426285cf051202cc8f387d30ba236646d28da11b2a366c5f98bfd09b616d404141818d1e02f40b88167229e16442c482850096099c2aa86810ef205940788289029602cc0c6805103520ffc3f084c510f6061c0c04167817a1a3c0b882850096099c2aa818d02ca0a24028867d01e2059c0d485eb0fc213142cb887b203202cc117886d030317446cc8d9f1b4232741208d9a82cf02f402582850c1a099c2aa805105c21a3c2e780bd02e20144025867108ce19f4142816501e2183430882670aaa0634144865f097e14ac2419295095202cc1df82c102ce060c0c08081000e0d3c22a83fb032a07c41ee8955013629820f8cd991b3e36446d08da91b2a0c0483141958166065492b81d587ba384a0cac113053236c46dc85331b75060634785cf02e2119c24184bf051202cc295850101e206340c0813507f605fc22a834f000e487434c81d510da01dc0ca8cfb0e8e34bc6ac8ca91aba356c1ac8442832b01dc05981951a1e359c65f8cab03ce20220cad1131a66328c69a83dd032907560f88187830e07520f8c0b30ba236646d28da11b2a35ec0f88da2830f0a9418683031d0d06060788181030e07543fd82a599ae0c0466741d59d3e33541828e84830f02cc03b81870e8e35846548ce9046e01ca0c3c11319d633942998cee830302cc078886d0ba220a46cf416785ba003c00884ca82cb1a3c05e813d02e1012e34780bd02e204f40b3868f017a05c40c3818102ca129c0254165817a014429f855525d1012e0b381870302112434785cf017a05c414280f1077a0a2405983bf00a2423c34486870c220b040b29309010e4704025849f03aa1de42b787bf1185075604380f123ce1e0c0ea82a482cb1a24343908f050a03c414487bd0a4e17140b2801f1cfd061e34780bd027e05c20c0c2890302061c0b3868f017a05c425380510d0e423c32082e18f7a17aa0f8c4e10999075607880b310da0a643008ddb0602378a0c3c1670d1e02f40b88285094e119c31a83bf0512061c04385550d0e423c34487830b89061e0b3868f017a05c414280f1094e119c31a83bd051202cc1df81810d0e19748f382c1045e21b42e88d96830315544cd416780a21f840c0868f017a05c41448285030e10b4043813d03aa059c07882a510da01dc35d41678d1e02f40b8813d05120604059818703aa10b414280f103e2059c09f80510a7e19e433987bd25ea20944cd41f18d1e) (ReplayFast.packedGroup 6 0x4e1818012860b0c1400943018602004a1d4c3a900250e861d08012876f108c00943b38766004a17fc2ff00250bf617e801286130c2400943b58832004a1d6c41700250be617c801285ef0bdc00942f585ea004a179c2f300250bc6178801285df0bbc00942ed85da004a175c2eb00250ba6174801285cf0b9c009430d861a004a185c30b00250c1e1838012872f14bc009433390660cca152d06505490006178800087270494380438fa3521cba1bfcab711410dee26388fa81c30ff4070432f89de0cba1bcd137281205b21bbc4ef0c9d0bee17d801286cf0e4c220838e86b3481c0b842d98c6e0b621a1c8c512890cfe02e9353077243ea06ec0dd067e10b4394433f885a0cfc34440dd81ba04f493a433f867e04b41dc91b2868327942d689f280ef01dc0094195832a4f3a19dc4c3040611d2199c6b714d90c5e07a91ab0be107ee10481fa85c30f8467142d785ae268c10189cc85af08041048a3e859b38840898e2483f708340fd8ac4857b186c83542b591b20ad4089811719cd0ad674b8e65022a334a0b6c16d0686004a154c41b183507660ec892c8307004c0c187a710a10a961ff90cb03d90a66166801280030edc341874300020ad2139c7ff002509c6199863c84d7049442b8dab2732441212ad065109e09cc861933683e303a45104153a2460dfa086c6b30591032e2168553102902a688a935d0271007e2d4801f01d639f204bc1530152025c24184890219025e054809706ea166c0658013077607c412a813d27da043c91986cd02710956054928d02a604320f8c0a902a6025c1ba836906ee166c2c9858b0196004c1dd854110d210c4356813d27da043c82d81390d9a03d42ab826d02cd02a604b836906ee032c0098487015105f69ca87ba82a7025c2cb813f0276054a054d3950a91028e2a0905a812f032c00983bb012e028c1ff80a900ce07b2086c2550219028e09980970196004c46680a30776155c0f882d505ae050423284271b0a05f452283790696008405687bf0c9a0a04493865482fb032c009842708ca0eec0be834306ce0fe20f8c13f027609fc0a9c171106e0a5420885c7092e118c34a875a8147032c009809705ae0eec88190fd02a6028c0be81f1027620dc14a826b266a0f220f8c1710d1e09b40a08283023d05f62438465084e19346c28343087a0d9c1fd84548147054c0658013012e0b5c24383bb063e0c5c32688cb0146101c07b817d027e05c441b829508220f249d7849682fb121c94a814082a7025c466848724fe4a540b888370d1e09ac08f40a9a29a4cfc82d40a79a363b040888e76812f054c05380970196004c1dd80a908d604fc09e826d26e2059e32b81670e6208241018625135d02a60a980a7106e09ac946810c812f0a04143828904d6056c983865702c202a404b82951d9a04042e340a982c202a414482810196004c241843d0a9216a497a4161826a01a2053c1530196004c0b083bb02fa0af4053803f0676109c0b888370d1e09ac2d48695000639f20bec17d026a042c9b9417d80260584243843d079a10142138171106e1a3c13591490b521a542d74161890e00dc88f8a3d0271054e06589dd0025043e32c880d0159032e172829908660a641388161077a04fc134828504da0a04241846b0196030c1728351050607c408790c50362150c0be935b05c2054c15282a9067b0cf46e181cd1bfd0cf60e581cf1e210aa61d08a6e854b34f40698df882a709c42418161077a04fc136810f0a86152c1a880cb08d609a4142829905060b9406181f102fa0b84163802305024d6c0d881ab218a08540c681df054a3c5c15488f302a61b6c37391b101a63742170c3cb0f750aa66858ca72362072c46b86e8854b058413883bd027e09b4087854b05ca0a641a880cb08d6120c13482850506030c0f8817d21c206c40d590c5031a0a9417981df1a2e46c437486dd19c2341493e8d7682fb09b42a581b10356431413482150502063406081df054a05f4154833d05c20bcc67b8d0909ce46c437486dd02ae413401180ad19450b866968f1728063cd427382e0867b139417382ed1e2e342c01a82e1a5aa46c2154d0c502fa08547cc84e505520bfc0148f1702ae1b8c391880b044a3a32154c4e5042a33e401a81570dc61c8c405822519a10a969b586150bf204d4206417d854a05f469b82f31f450a967e088d11f29089e69b80d91f4505f617382ed1aa5043e17280cb018609c41de81f102c204fc134826d031a0d440ef82a503d6088c0dd8081220a00f408782a9026a089c0be82e10f8a0cf417382eb1fcd0cf67d182f11f5d0b8693e86db0dc61b9c391880b1e76015c0bb91b10a123e4a152c271077a17c214cc81704e3058412a8171106e04ec34782e503e9095641b8268848309c411d827483eb23dc21b85a901e21a540018ea082c307d406580c305ca058437290191306021a0b0c16103ea032c06182e5010200f41da422f9bce035c7ba41f582c2032c0fa8d291eee0bcc7b641f581860b940f8d1ab0dca17c20cac0d901a6377a0b3cf7501b2349a0b0c3bd02e21a3c41b811e8197032c1728161027e09fc946815b04e6025c32b8167003a0e8c64382b282cf0b9421a82cd0afe3f2a0b0c0cb05ca05841348281106e120c1de813d0272196440680ad212e20f20b0c0cb05ca058424183bd0272)) (q (ReplayFast.packedGroup 6 0x4d41dc8037041e082460f89c511da032e147881e806f02f401884a700920efc24283b902ce00dc3c280cb21e2027441540cb91ca08344a24037877e0ee419a833f22ca077447493230976275c4ec93a111c900c605e8049006e03ac9b0803104424c9c065807f21fa00f40ca842d0266446c0a98485050220fc13388cf082e177481e81ee82a710b42a98835098904ce01880eb26c24c9c2b640cb81d64d840189327044200dc024800500ba018c065826d085a03bc32e86750e7e42cc8a940ef81de034407cc8b510360f6c1eb8eda81df061407783db07c23932077ce291c4d032e075805d0092032c216815302ca03e40fd40cb8062088401b81828063032c23f8049084e1ebc0188f768197099c06582810909032e077826d04ce4ccc0248861098a209c09987dd092a1f9c065413381f2266a077c26d04ce03ac51e82830502121443082d707ba382c1ce816081d7012445180eb084e03bc1368133012e1212099c47f084e154c413813500a22104254816d0ef20afc83a40ef831e228a075c8a3009203ac1368441085a154c2628277025903ae4518037009204cc075842d01dd03ae0cb8220806f012401b80eb045e0a94155826d05990aae155875c859b03ac0998f76845f03ac4518049084e486c136818f826603be09a875e81d712f4140826701d63dda01bc4bd03f603bc88d92db225e00dc01d91150b1a0772077c1fb097a228c48191cf11fa04f4136818f01de04d441841838cae060c71f80d11ee9065e32b81831ee9065613682210cae060c117418f84da03ac09941859ca2396c1ec8e2a8307118410486d682d3063c681413381b234a2075c0d7009203ac0688169147a04cc71d416981ae04cc6f041658aa613144238687092a21041f641538092266c235848480630e5401881331146065486887088267034406b813302ca4d7401c8d97022604d46d74133947a43f402f90dd059900c606880d7009200c40998e3b147a3782099c0d701d70cdc196832101d605946ed8ddd1bc64d7402e916509b6008c6e0813317ed03ae190832d066e034451e803721fa38d471b8e3d14a6013486e85070bbe136c7188e21032e00cc84a82e4806303641ca80491146065468f90d1199a03ac195831523464b646908d1b19ea348c018819d17ee41cc0f240eb81b20e54451819521a233340248d19006603ac69080f50bbe136c8818d07266a142417281338ee21c741e540eb81b20e540ca88a3009203ac099814081d70c7c68d808d085a109c24e84a3044204d467183e11a4e146496e8185069e21a2024c087009201dc07588a302a6065468e91a91a320bf41738d212326346a0a9c153075205a20a9c04902a62eca0bec9410efe1b149424169810e03ac03b8d5682a7054c1368087071a11020a9c13d02a620dc133415381d6012403b80871a3a0ea41d0861681d703ac03b808702a61cea0b3c459183d054e0a9826d010e11040b3820304120e3414389a682cf054c13680490882087c03b808713a20804521838f117a12ca0a9c077263103ae1e08049809202f642a80fc80d301a409c40498092110204bc28104cd012604383bd114602f48d5804910c2216a024c087077a01244cd826d012e065205ec049097a021c1de88a308ca02f42c9859702a609b40b3819508fe43d41b4816902fa130430a8649044e08c40754153810e01244cd83bd1146138405e8183032a43d40a983168307021c45184c125c612f4133860f030603d48b48283071a4c544e841838cfe133404185fc817b0ef40c1826d0be6151c33f80bd21ad060e024899b010e0ef40ca8097010e0ef40ca8049114617cc0a9d18510c2266c1de8483027a030c94a864926b6060c33c82310e02080c104887701d22672024c087077a0a04133859b0092228c0a980771a3a139468d415380ce054a272c2f105ce34849ea8d1889c31fdc28683170be21acc3e3446b809611ac21684c50aa6211c2a088270b7a44b4847861317bd058644289cf0402290207cc16102724c94241883704ce03e2265c4cb1a7513362b086750ac9132e1748d48896735ac1808d3a8963358c6b582f51a91114635a845104021942138c8370d1e09c40fb88ff0962122c22e860526610f9e47f820107cd0d8e38c84b2811f023c1b14227844e132c06c82ed1f81132e6a282e71aa511ee23d85bb0d55131e100820909870a2452144bd890a11ac4cd40eb81d6082445644ab89560bd41748fb089573fdc1758faa843f22bc10f449793f20abe10181fd141907fe4588ac703fe2f9a0fdc8c703f509c613882ae843b087410788ac890b1214104820d04022922242c485040e083c4cf4485905a275a230c5a1138e18c4501444f849608241fb444b9c220ba46fa43e99a8e35841748d38871b012c0fe820907d226d44f888e7260e27cc1c68095013a48841de89e088932c5410489be88831104107820913d911065e7820d13a10d8e1b1834e858b00f416284b5225510e604184e2884b140c3ed442390ca08dc3c44419800a0b1a20bc86f08223d941f08f7e88230f643904401877e1002206c48502d9041e08380c4880b03a41f34401884e41021f6c5f70b450f961db8bd0879b0f6c6d941fb879a07ec0ff89b0879b07ec4eb42e585ca14da1e5c2e521d10f26172842485a30b9416842cf85ca0b3a181c2e50955) (ReplayFast.packedGroup 6 0x6d427884eb0a96154467c8d43043207342568158831f00cc0d581b509e2152c26a818d02ca0ae438d87250dce1ae493e8cf300b646c428781df0b9633fa0b2c3510a96013c2a883c282bf129c02740af80b60b4a027c1ab036a05e427884ef09d6152c2a8818d1e2e057c057818f03ca1b6c373804e815f068c0b28179036a13bc84080af114e34b2057c0af0aa201da057c1a302ca13c40bc81b51e2e13ac2768d4f1aa6334c0e6821902b202bc15941a3836a13bc2a88126832f065c7cd8d2d05ee3e3a0cbc19700260bb47dc41979a7a0ba46a54165834613c40bc8f17031a06d4277815f0aa213ac0c781e50db61b9c0b2418f831e3e7a0b2c1ab036a05e4277854b0aa20634027c1970aa2152c0bc84ef035606340278f3505da3cf2027c04f02ca172c0ef91b11f8905960b28fa0832f34b469e8d0b032e46c40ef85ca834715442a790f709de13ac2a884b503f6154425b84b5034507ee1be812f21b641aa0e9c54b26f106561fc91e6815f0d440d581b502f213c42a585510a9e06341e18f17032a070c4a1925d0db61b9c14480af03a6065c2e5800d04f607c6140826883a712dc25a940920d64664007834f07de43c415a41a3a81241ac0d183ee815f15442a58179036a065414484690aa2152c1a883c309da13bc0da84b5128602bc83582270a9e0a0413d821c832f065c69e8d0b22fa35420cbc2ed02ca013c79e419589e20d441e18f1709d613b425a8195229e07341a880e6832b353c0c790c3019a395a0c7cfbd05da353a0c2cf1305da34020c1c3a9183d05e60bc854b0aa20e84621417d85fe35ba0bdc6230de905e62a883b282eb17c413b80f482cf05d40b382ff05fa34820bacf571a3a0c147b841679a320c2c7ad416585da0bfc7df41638cfe20ba0b0c16105ce0bcc69d41619a920bfc7cc415f9e2e500c01a8d2c82bb3dd469382f31ed5054e18a82c2829725e40748b4e826707c447f41319ff20c2c7f14127824e3eb47f182ff1ac5049e0938fa7061234ea093c2fb0026355a08fd02101ff03a415940fd806217ca075c03125c1037e2d4800301e21a5473e40a58962029417b82f91ff102fe6ab82ed1f8902f63028479251200c43108299075a05e4334843b0f1502966a48fc51fa6129c1868fcc812f10b494a400b84be46ec1bd817b0016322441085450b1d01a61328555217613240dc803d2311012601883c0806f136c01783ca806300dc1dd83bf00620504024827b0166086c12d8de8809301a413d804880d309ec1f34031827600dc0188097077e01a204bd205003d00de1df83bb0aee00dc04b83bf053602f42ab81710062117c2f585712585025e1df8568806f00dc09d83bf029100de1df814104f60eec1df82b3006202dc14a817125de1a2c10d8065012e00dc1a28031077e0e541ae92c70ae2226422e40978746007423b83b1052e1c0c0e281d280cb086c2f6817508ea107410982970e0607141a340378e721b649438414806300dc1dd83bf02760194018827b04ba02cc10d8de880630efc1dd803702760acc0b8827b0166086c01880a480cb04ec13c827b0566019404b80a5876210743868758812f08ec12086070e1a1172032c13b00ca09fc30c40658276012610d80b3056600c607480311b55010615d81f704f611da01bc3bb077e0e5401b85ab0082170c1c5908d044220dc9a0845700920e7c05f84e9068a11e41c8845f0e7a405c95d8362809307f42ae40418b5601041c5829100c901069a085ab0082211427440418d1e01240208211012b003400f40418406082400c80408093113c006809480830e640068476806f16ac1df8037074617240fe86030b8600642d34037877e012401b826902e21a3c08f4037877e0eec1ca803702120e2c05e85ab00820dfc032c06503fa0aec00c815c80cb0e7c05f91e5049501062f285e3251216fc3c0853b2436057c46990c703760ca427f40378b86025c1df83bb02e2012401b82130d1e02f42f185ab0282037c00380a50676025414b90ad02b6121c020816f00ca4d6407b80ea80830efc2f180bd00fa01242f28821037609a4020816308561f0c16c813511b5037e0a085c3042616ac06f8221215a0a1c04a40df8282170c109817101be4d6407b828703da0cec04a816f052e03ae11c86fd0e66491c1cf92c708e5037e09a92110fb10306101827c812f0efc0988140812b08141254069850e0422024c3bf106d00de2d58457093209d42e18019092100c609d883701e1007e05e801f0412120c0188037027a11044a08075177a0a042248701047e1b2420780f7027202e494a8bb3073a05f201bc01f040208245214031803e08041048a43003e0834104803117d20a045e38075027a251c58e80e9006e01249428127177602541de814b06f9012609e8947178e2c7407484830daa1b4c36386cb0242046420780f7027202e494a8bbb01be0e7406d40378ae2166c5dd9285239203fa018c4c7003f274410189a7003e0a244f8401f843e00c4347801f006e03f441b845b0036187c1438405084100de00f80310c7e27444f98203134e04f414088e70fda112200fc68f13a202f4101813d006e09bc078801e806f0a044d34031809200c405e83bf03f600dc2418068806f012401880bd077e121404b8049006202f41df84850512012401880bd077e07ec09e80c30182)))) (q (q (ReplayFast.packedGroup 6 0x3de232800281db0bec7aa40df8306000a06dc49d0005030e0dd81bd044642ea05ecc950c622e9205dc14d01764cb467840bb822e0454734409b894e000a042c13d000501a6001812d072a0292032c563004e156a024c639049901062a5848e803b13d40b6401b800a44fa001c041010a20dc05e801b000604ec9468065082a02ec00e848b009211da00ec837017a04ec20a82b30082006c94680bb003a019423191e10da61be436781230d1601a4109823d22d901a605e80c300ee04ec001804100361054159806508c6478436a86c70176080404d86d30d9603a40428837074610fc1d0855500d2036c13580b904aa03b4207811b01ee4d6421740c3817a04ec001804100364a3420a82b300ca118c8f080bb106e007436986f9018645b42b440c38566118c8f086d90f46006c05a85710d22071410b81c7052e15a205dc0bd02761054159806508c6478436986f90d1e000c14a88370b8e1a543f84065800605c2020c085106e02f400d8451000604ec07f817104e2010405d8065091607dc08440b58062419a00ec00302e200742d380658036012406f841480931a2c09282b301d2118c9b78213207e4bec36786d50da61b1c36581b7009205042ff82b301d208cc00d804b00ca0e541dd807703560464090815b01ee103c9ac815f0172021c06d84510136030c2228189117a02d2032c01b0df61e942ff82b301d2012c03283a10aa617c42d584fb10a60a5c23e86a502b618840d1868080cb0acc0748125024601945ad809b04f90196109811d27da1534132813721fa0a5c669870500ea071422240498566118c09282330d16012410d80b3111201920dbc27b20bd021600d827b010906ae03b83b50241068e207842b04e5012602483c481230244046905480a7014c86f418f9e2e0c1c17d8f0a830b0d044f6418382ca05e435083051ff105e618680131f6505962598d6282c30c2417782fb1a55013e0b0804e82bf09943fc414fa1b644120a4c30f004e158a08fc3dd14be026c4a941098006180a060cf851ec20bac7b6400b80160032001c01b0182037c20a88370006021497c868f0d2a09ec13e81f70402093a06fc13b01090306042827f0a6102f600d8085906e12bc0a48085268214c2042c08509f61fb420a8287018102ae0af8fad0156358a042c085211a12240429207106e047c0a0828b0b521a540b284310b0e3df406f80bd09d2107c0e040df836a155c03b8d5e817b20dc2578489010a481c08f82210a7205e441b8141051616a434a84310b0e3df40b28911074a3f2405e812d1fbe06bc1ce83850aee3ff40fe82030f52170c5064085823e20dc0b8868f01be053c0a081650a764a343c08221010a234c0844085a51214ec1058911251a02140c28077076a060c6b1418580621acc19c418391be4db4406912e829f09a421885870d2a47e206fc1710d1e20dc08f921b04d21a542d480df0f56325c0188f73029e05e608f8148829f05c434786950ad20e94257828f262207e41ce8693029e15dc3d4827c823f09fc41b928d027603c400182b3023e1a542d481f500623a6c06c80d701a233746d38e23259e43b208fd2890c4204ec20a928d053612241ac92072436047c43186cf0df61574130856882cb04ec00f4151867a2a0209bc13707ee054424840ff81fe10520acc5170ac6157c81d820b235902fe1d98182809f02fc7d34027809e009c0bc8f768253057c094404f89de152c2a8804f02ca0f1c0c2901902be05620c2cd171e76004c0c241658a9615441e3804f09de12d40d6912b02ca06162538f4a82cb3cec1748f4082bf132c17b80131f31056625381298e761a84055c2ed1f99013e2a58551004e13c427584ed0a9e013c0b781b701560f1c8a78e4100ba4414118821d1f1502ae09f83c6809f05bc2a58551078e153c05c804f03da04fc0ff404f82de056402780b9096a154401384f1036e44ac2a583c3078e13ac276914f015607b42e540ab83c202e40b784f109de07cc0948a131606250c140827b01562d3411d83428253174c7eb8fb702523c9a027c0b90a9615441e381ed009d056601384eb1f0d013e0e1813f129d009e27581b5004e013c0668d6e811f144c211404f811e056402781b509e213540c68d05006a36dc3718723030a0ae2047c0cd004f0564027808f063615440af80131cba153c2a8804f011e05940af81ab21020c6c27884d5094e10d47178e331c5a0fcc0e680271cc5059618d84eb1cc1057e0ac804f011e0c6c0da84f109d613540c68cb302ca33020acc04f011e0c6c27781b51a760334724408f8a96006c04781b509de34ec7cc855105ee13bc02786a1011f05640af8551011e0bb40098fcc811f06d427884eb09aa06340478cf91a86059601a8db70dc61c8c0b282b882b3074c027408f809e06ac0da854b0aa20ba4047818f1a1a057c1e3408f8db6056402781b509e213ac2a585510a9e12dc26a818d034600d46db81572316356c10a8cad102603c48b1803f011e10cc21b84690042126c9b441a3836a465467d418f831a016c37391b10a1e077c0da854b0b9635d20c2c54b0aa212b20acc1ab036a13c427584ed0a9615440c6818f006605640c28d451a2635b40f290a30db61b9c8d8850f03be172c6b8418f99a2332c6648cd900b600d40f286db0dce46c428781df0b96336a0acc18f009e) (q (ReplayFast.packedGroup 6 0x3fac7e282f91aad045e178826c82233e9c7cc82f11f65040e1758fc4817b1bdc05e4025813600946b78fd505ee3fea016c0650786063c1c04025804a35bc08180130059040e0be8fec805b026c7fd402582ee00b408190191f6a065401284fd0321009680c8f4d022e1bbc8608eed2022219437486dd018e060c1f5811106e613f47538e151e46469c01284d5096a055c83582151025045e80c8f4d01ee3fd41848fe506be045c80881cb236e21ac1ed8eec8397144c0c1845507f63bb411b88650dd61d9c08886631d4e45c4802419581d23ed20c7c17103060b641a492270416134a0bbc7d71f6905a638b927c820700b46998d6501d313bc20c86e4805b01dc699802d1ab60c1c6a781031ada45c466c82a301ee0d7c08b901101d2060c22a83fb022633b2081c02d1ab60c1c6a781032022054e08b852520d60014161411781ee0d7c0ca4103805a356c1838d4f0a5a1f5c07b835f2032344407483d3030613f422a819107f6039c67640e990d646dc1ed8cec805b1f5c06384fd19fa13741fa8ced07e640441f5817103060f4c2968373195a40640168d110322219437486dd02ae08540738d6d0eca0af2073c66104b5031e16e82db096a106204fc32d037d01ae01e81528037103c1da801b00d6027c0738fd1018e12aa073c40f05ea0c047cb80c7807a031c040409f813e351c17a8d68813f0bdc1868fd080d7006c035830d201901ae6bc80b100d6006c0318a4521f6020401d810301d21fa48088169013e063c08b81cb03a24d34073409f8fd617ac1268c1f013e2a020b4c37d0276448c12681cf150103a6058801b081e2914031910502d2044c0bb83fb0102001c0c1813d01d203fc22a812106c21e5a0bbceef06023b5a08bc18f03ca072a074c06b148a006c031910502d2045c87d8103010200ec0748287049e4964370813b03f2072c0c740e98ae201ac3a080e8822f006c7af83011f0503a6089811704c6097c0a5870101d2248c4bd893105260d4c14e40e9872603a43838b5082d33aa41808e88822f0edc4bb8c7518e61c1c1f241039c2e0c046fa40b1876a21aa035c08700ee35e200dc1172812045c28d806b0162103c00d80f70dca4664002922727aa05dc69c8cef05f6044c6aa8cdf020643741c0411780d602c4207801b022e351c1f482ef09de35544e5813b257a35cc2af851d09fa06140b48d1480d701ac13781e680d707cc035851b000a009c058840f00360b1c0bb8d3919de0bec0898d5519be349c09d881304c601920f9c1f30dca09be20781b10162006c1db81171a8e0fa41778d5502760dac193901103ba32bc0e782ad15060994521411785ee045c0098e930c663e5a0f9c6e503cf079c17b8f6a83cf349c058c40f010e06d41da82df0162031e02f840910d502c6040803d018d006e05882df00ee006c6b08d3905f63554058831b1986358428d919919de044c66f8d272336340c1e1925320d640642f38d7321ba345480881dd03e632bc0f381d1141905de009811523323b5a00dc01b016302c40bb826f05ee41f41f4426f9a8e045c0098e9306ee3e5a0bbc087204606d4063cf5f05d23daa058cfcb018e35840439023035a06cc0c68fab1e923c7c02d851501621b6c373914302ee396c0ef88de8163021c0c691b524ba112c0e180b0818f3f2c17682f31f563f8419383771c223a8c0888ee9026a031c72d41498a2e13ac873814920d109b67e9830b1a9109ae129826884cf46ec25091bb14a20942130c2611fc6358c1798fcc84c3098418482f71f8909866a482ef1aad096e2fa808e84ab436c15a424d84b6093412a425d9ef60ba47ae425b849a401a12ac5d7201d093e80c912b037509362ed85d3201105e604d80de82cb05940bc8ff9060a3eb2125ced905ce3b9a11ec07123ba0c2c3b04233846608f20e5c3b703962a0a0d0c1a103ba298200dc01b0dc9088e83e82c1037e0b0c25a9279025902461118090848303dc0cbc13f024105860cb8161032e090469782e71a7d09060cb82f305fe3e420a4c14110e60522119c2331ef20ba47ad423385960bac119423d847a3d9a11fcc1f074e277a11ecf5506023d92113ce7f02263b3a111c227060e088a113c22705de0bec7c94227844e3e720e3c1c7046208e61808fd284673d6417a8f5484630bac1748ff8838f3e640e3822f85ea3eca113c2e91f75088e04882f506023e3a10fc3a7183d087607b90308437086c60f83a71761086e1d7839d178508662799050842f011c83a40ed842e0bbc07642179eae0ba47b1421389da082c342409181223e6c7c882f11f5102460488fb905d63f72048c2e705fa3f1a001c091000505660ac8002825304a4001421190ba000a106c4390005081623d8002812f025c00142018802000a0ffc4e300050296052800283f711ac0014187830e000a0fcc8610005037606e800283ef413c00141f58f5e000a041c08300050146028800283cb1dd400141e18e5a000a0e9c4cf000507362378002838f1a8400141c5908e000a0e0c48d000506f63fa8002836f1f8c00141ab8756000a0d1d295000506268598002830711fc00141718852000a0afc42700050536216800282831204001413f8906000a09ec13f000504ee1de8002826f0ee400141218952000a08ec4a50005046e25180028233127c001410988d2000a07fc4670005) (ReplayFast.packedGroup 6 0x3b601682e906023db4031910505be39ea016c087031a0ed475f81131cea00e4882911d00c6018471a80ed04663d547948007023a14548a186ed0e5602bc1c4825d0292145c43590dd005900c61e18007810a00c400381110136058c0188111000e026c094813b006241f2088c007013604ec018808711c205e4088817f0bce22da0bfc031027606fc0e34111806204ec4708031010e04ec08881dd0bce05fa088d071036604420bcc0310276001c04d813d03024504838817902210606003809b027a04ec01881810bca05e40df8110830304f404d8007006204ec47081790302179c0ea81a0830300c42f5817fa4b604420bcc0310276021c0df817f0aaa071a003c11d02f200c489b813f0276223c003912b097e0d3c3f5845507f6406409c81ef11bd05fe1db829f07c905e6018813b0fae04fc018817923320c6c09c4179806205e20bec289001a07c20bac0270d0905b6111816c8037006c6b041678982201c16c4141a81202aa083d199015502de0d28f16815349649318652812f03f40428167027a05fc0a09289020e0384171928d0316012c0b3813d26ee03f405b85e10b7600c410286470cb220340be873f01ea025c054859b0ec5041e07e80b70bc216fc2dd928902ce04f40a0928d006204e4481818109a6191c2fd817d0e7e05d408d92cf020d0606042817f8b22165414641678502059a0bec3710591059e09e928d092d047e75686671d4903f607e80ef8aae02d609e801e812f05041a7817c809700c401385530096486c35381c1016a01b6976907525a1012e04b8031004e020c924804b038a06dc12f8247023d012e0138031012e04fc0d180832492154c025825902cd012e0368553004e025c025881904be03ba036c553004e00c404b813f0346020c92484b500d9047e2a98027006204fc09c88c1101d03be01880270106154c025813f2492048407792ed119e130432183ff036e1e4430e40ef83121032075cb69170a24bc3838b82812f154c013803102fe025c075816d017600c40bb8217016903ae077802702fe00c404b820d063207e40c0818305b207a40bb810901660b2c028862107a6154c32f80b501d616ac3e384d509ee047c6f88dc71c1a00d407cc3c90e920f2a077c02702fe00c404b81f90302060c16c81e902ee042405980b501d607ec3e384f7031e3c5c06b80f901dd063e0188027030205fc04b81f902ee0424028820d03060b640f480eb0b5607ec1658621031e047e08f833300e611f414b86a50f5a1afc06480d706cd063e013803100a2415c1068319027a009c01880510ce207e40c182d903d205dc08480b30cbe173c07c8793003e067413183030ee21b743b482030e0236646ca8d9f1b4e142420540f9844a03c2077cd931b8a044c6d64097830205fc04b865d0aa6009c018873f0a824bb40cb40978aa6009c01881b7031e025c97693f5004e012c0ad8031016a0dd407580ef04ee03e406b81cb039e11c46fd41cf87ae0f320e5cdbb1c220f6470040ef907a0c6407740978aa6012c01884c10b8207a42f49259027e025a0c7c553004e00c42a092d082ff06042a98027006204d40c7880d027e068c0e581b727ea01b40bf840c839719740e9873e831f04d42a98027006205dc0c782e3119e0ce43598188831f154c93d80270062090c0f641818aa6009c01881810396073c0c7812c83a720340cb41cf836e13e40188027007a065e0c481968397154c01380310672063e0c7852101d5063e2a9803111b906062a980310302190446e41818aa6009c018865d0e7e04fc0d1898103020b220b8cf7902263b1a0b3c6870c8601b2088c1111f99058e1ca80a482bb04447e682391f310446118822f1f59036e08883a101b5053e7ed8ff305e635e206dc0db029b04f45de40db817e14f460740bf810a258a04fc0bf013e310a063c02703a5027e1ce821e809f021405f813d0436027c1ce8969250a1b4438881fd040608249888ae314ea013c0068b8a817f0ebc04fc09f027a086a04fc29b183e083c10d404f847e0e741d789e88093141429a879d10c9010e09f8138804f026c013867f029a05c402181e500923fac6ab8305018e3e9a024c04f018e0122027c2ff05fa35aa024cd3b06163eca021c027029a026c33f811702e2036c0818043013e00f425c8081223a00440e587d08087045c3cc8102804f026c0a78171029a059ca048043009e059c05f8043029a05c402f87ef010e43ec0d680270a8a07dc02483e2829f05c40a68167281219cc021813d03ce08840438555029e24940e7815d10fe02140c7414f82ce079c0a680870366058c141814e83cf05c40a681672812010c0274167808605340b381710e8a05340218102817f053404d80bf02e2010ca04874502cd07960b8874483a33b9c17e8ef0839f3b0c76082e71d7d02fe0a680430136013c0e7809b029a021c2aa80bf1eed073e0a680430136040a0cac09b1f89057673c8e7505ce39da088c3a107523062021c043029a026c0ca80a79eee3e141788f6c808705349ea8043065e026c249813d02e20884870814d065e19cc04d81950222057417080a683970f441b9419582e20534063419184963b7a0c7c3b3100905f608d845482ef060c0af8120822320c417980a68207040c08882e705fa3f4a081cfa702063faa08bc17704da045c1798d6a82ef))) (q (q (ReplayFast.packedGroup 6 0xed408080fb1f9a3d2c70990e307c2051404586e920061ac406a802b1d4900be72e83d91ca50096197800f801e026c0078001004a14b408b802f0066355c17e8d3b0a5a045c013843309fa0f4c1f98d79203241ac98a8d170eca039c6bb403380020c141858fa721823fcc01992771fe100ce18583051f4e13f478b819f004e10cc1e9901901ce3d12017c0250a5a045c0078001096a00bc182830b1f4e469c11e402f8a5a045c29285290a42355c6ba8d171af217540178d7709b219840a48048805f12d426080270c360a1430a4025800201dc6b58025001e009c03b8d6b00ca036c6ab40259aae147428b851b0a32052468b8d751a92053c11b838507c2058a007c00f002709840938013004a00bc7f583091ad500be18683071aad00961308127002604c46b14013a812060c09080f720f9003e0078165000e000405d9171008e004c1da83b7022a21ac6b584b11aee060c27e8153062613646828d790d02101c01284d7028614142fa8c6d18e603cc2b982150c15004e03b8d62801f003c16581710155003e000802f001e004c002906e805f3f34a0483d3000e02fc32f8d630002225c03c86750cf6400c80085f52032023c7a54013800e4f5405580bf0282060c05d88970cea05ec203400f822a3522000c0011dce001c0078137005e3bc40198edf20de02fc16f8005004e33c4775801327aa3b62019c0011dce003c09b803319e20bdc0bc4033805e3bc40008ee7001e023409d402f80023b9c0bc80011dce003c09b830105ea0c3476c8edf148a33c2007c0011dce017477880c500d63bac01f8cf106520c7476c8edf09b6141c0078eb5006a00bc77a8667081603e40c983d71d9e3af482b8ef6805f000477380c5007e33c41948ed9001e3ad401a805d1de20c7476f850709b601ac775802f1cd20adc38e8ecf0ee200cc84880f903260f4c1eb8ebd048a3bda019c03f19e20174778806b1dd6000477380c506523b6476782b70e361c9c18e8edf0a0e106c33282d11dee016c82b8ebc805f00fc6788039001e3ad406280011dce0c7476f83291db201ac775805d1de23b3c3548ebd00b61eda007c03f19e2003c77a80891d9d003e01f8cf10076017477880c500023b9c18e8edf0a0e0ca476c84db00d63bac333802f1cd200cc15b911301f21c6c0c683d307ae1c9c08c811d00fe4d849ae8ef7001e01349048e2d059e11541c490851de500be02e8ef100d63bac33380c500023b9c01f8cf1063a3b7c28383291db201c40c681a508163af4017871f02fd01c602e806b00023b9c062803f19e20c749b0889f04523b3a01fc06b00e200fa062c0011dce05e402e8ef106020bd41868ed91dbe0b14678405d80023b9c003805d066a0f0a035c00101363b9a02ec0011dce001c1e18cf1066200fe05d80cd01a605fa000c18b00023b6401f805d00d63b7c1798cf10eda02360da8ece80d7017401f800101d23b6202ec03f00023b64778830b05e233c489d8ede807f000476c8181002d000601f800105620e5417f819105be33c201fc0d9007e000419b8016807f027c06c800100d600fc02e8337072a020c19181ff1dd6012c2ab90fd1b7a0d541548c2080d7036417d806b1dd500fe71683231dbe0e1c058809e805300fc9fc80ac800302340148000811b035c6de40298bbe3bc2000c39503a23bc4158818b06a2055c0008cf101ea00a40678e2d04ee3bcc28187db07fe061a000c39503a2062c00b818b06a23bc426d839503a20c8476f8001070a0e1c7798e2d10fa01740468a3d018a3af40c681df23221e748d8418b81b2035c6de80d11c5a0626042935281b30364678406b872a06240358ed903a243147674189872a3b7c0c882f120463bc20c3c1991d7906061968cf1064a0364773417f9b7a4344716417b810a4fa20bcc09b1dd505c631980ba82d7026c0ae4163a1c643640574161876a08820abc13701ee05da0a4c13d031a007a09dc137010d04a609f8454824b001c2f8411189ea1f9a076c027034503960af820c81b70e8405840d586be482c22a40bf8a36019205bc17b170218c461d40b1827a02c49468bbd03fa2b72058cc49027a02c41428289010a258c5de8a6f167a0a4c31d40b1810a04f40588bbd12c6311c11d8203167a0a0453740b1988a02fc09280b1016e012c0138007044604fc0d140b78096009c00380b68163012c01380070306486c0fc822301b602c40b380d502da021c89591c5096a1cdc0c340d5800e1b9416f919904a902c60258027000e02c205bc379016302443d98160806f025c2e64017827e07d200ac03701ee106c1e9802d07aa0f6c1ec8101027e04f404290db016202dc3dc8411007243fc93a93e9031a005c22a80d506723d9c1b28f690bb20c0c1b987710ede377436e86e702aa432400a92a91e5503560b581ad06b62e4205bd0db20ba0ffc488825116d60a845c940b1a1b63dd482e8f62806f0f4c01680b107b60f64080808521b62204078821501aa1d7c7b18ddf21fe291489a818d1eae3dc401784db006e1c6c39286e70d7243240ab80b71e590356042888121b60f4c06b8ddd20ba379a058cec3010a039444080f11b5e02c44aa80d50d920a1461140b186aa0d5c75f87551d9100b644b802d007a02c41638a45223a434c204832f225e4d3c3448564805b00b418082e901da044c0b882df1d81) (ReplayFast.packedGroup 6 0x4942908049006d01ae1f883d0808b04fc02e854901fa165c02580ef024a007405a800708a60d2c1b280f500424bd42d480e304f208d41168045037207ac09c4067827e02d402b805d01fa03bc02480410236001c7e2806700a201ac036886880d704fc02e80670a92001c7e280fd0082046c035909300db0da406b8e0280d704fc02e80670a9203bc05a805525ea10f2033c05d01de3f4c00080fd0b2e008c43580b5024a025c0c6801d0b9e01947ed805b0a464edc35e866b1fb1019602e8097003a0fc48f4406384ae1f2a020c13f0082001c090802300ba03bc07e812500c2044429092d080c3017407780070672233c83a4041827e1304003812100ba008c077806d01f9008e09f800700ba057c04184070046192c100815701de007405a80fd024a498c13d80430502075c8af92168047018402e800701ca0b540ab815f040203bc05a84d301fa049402080230035018602e80ef0091017e00387d080bb001c00781350fa21344451405b800e2372020c0070081015e00385ee80ab04dc4b24053804e1cda028c0070a8100b609e802c809f009c109404d803a2a02025c97d016901260038840808f02c4621403b804e1a1a00ec13f01da009c02580130076003c00e86870f2a057201fc0c90f3d00f60fa800e8077155405a4039816e0a9a01ad1990dca019c021402f800e05dc0514025800e043200ec013004e41f415186888037001c32d85e10039004e013801b002600940968091007a020402f802e805b486c0b04025804e006c0098025005705741b7800e804b0e54009801b004e0292009c013236e003a009c0250026018c87d802f005304d43e840258306009c0b3802504c6099400d8029238a44ac34084b50c3a0a240078007026a08ac4a740298036009c00380290785009604380138036009c00980250053060c07b8121001e037c1fd877c804b0f0c0b6401b8cea009400d8159257a0524880815900ee06146ba4025a202004e01380070025006e0d8818d220219ec33a800f004e197c03b801b1aee34142fa844719c218cc083402180fa01ec0104017a7d207fa00ac0171f02005c0198023001e0c740008f7701ae37a4097801510f200a200bc00f063a018c000802d0226005c87f90fd1d3a035c6d540178046003c18e83190646000401a8025002e00aa012c00f0002219c39f8024806b06bc0d4800f06320c74000802d006a3e9c7a280391e2d00d60d781a9001e0c640c6802d004600ec01a803f01ae376201fc00100ae035c1c187871b1e09dc70e403b801e000479d8f0d0bbe015c28484dd05ca1dbc373850f221a3edc13b8e48806b06bc0d4818d000200b40898023007639cc77f812f0bbe00d401f80d11c6500fe13b93531ea20d44212403b835e003c18e802d0046000402b803b22b61e1c13b8f268077000401cc0570f6d00b6007831906460c747f18fad1ff200b40c681a9035e3d2c79085df01ae14241c180351c261f6c72e8351031100b6007831d1fc6018c87e80d71c25008e007831d00c60c64191800102ae014401690ff081a459487e8047004600cc82b803b02263f8c7d68f211c2600e47a5403b9d3a3a2c7368dab1ce600e604f83550a12064c2e787da805b003c18e8177021201440ab8323000200ac0168f8106323eb418e8fe320ae3d2c06b83831c26062472e402d8002003c18e83230632055c0bb8109005600b432f80ff00a2044c333803900763a7408f809f0432073201dc8810fca069a01cc95525f2308a015cfeb008e2204015402d801e0c8c000802d008e1f947c2402d831a003c18e8177021203fc028815707a60c640168fe31f5a027c2e783030ee21c7436e909b1c2602cc0e18f8124ba06bc790402d801e06340008113005a089c74e8e8b20ae06bc04f81cd1ce639b402582190a1200d42058eac805b063401687e51ec100b626d802d26420c0c28485cf009e3ddc82b8f44805b1dcc3a583c8804b3fe41ed900c801f00b40178025001e0004043818d007601540d48039013605743f5806321f6011c01f8e13022636aa023c84d1d5500fe01f91a50db61b743738771008e3edc1808ffe808f140c2eb8839076e3d2c02b850e807f3c341808f20807300e4447816a807700b40178025001e00ec01c888f018100ee017809b0067089c7c0402d805e026c0078087036a00b47c0402f801e021c01781b5004a3ddc16f8f6d05ce3d82017c00f010e00940818063010243ec01d802f1eee44940d481e2805f0094007810300c643ec01782fd01ae37da017c025001e040c03190fb0057035c70c40258056003c0129109007a021c5228081223a018401981b5008e00bc01f4047997a003a01fc03f1e2a3a547a08e531fb2011c7e9403f807e0bc472c8e9d1e8a3fc478b804782d2443201fd00b1cbe3d3c7928eab24fa14548c74033801e2914012832f014d00be01e80810022021493a402b801e01540078087036629140538025801e06fc007803d010201840268087031a4474522809b24b60d441b6802500560f4c0d582c7005e3fec7e68e5d1e963fe47098f210a0e055436d86e70e4e014c057402f800e077401982f5005e0542019ce190192397a017c2f5072e380c7a08f151faa055422186db1fae1b9c8a285ca8057047408c800f007a0204030804d010e063488e8a4501360004435802f06da)) (q (ReplayFast.packedGroup 6 0x83c01c4001800a00041078002800300141078bd3000208ec00382811629001e00282071486083c002c043000a00040038281005e08ec01e40078512015c021400584060102001c2891486081c0214001827a00045e88001029a0004001800502ae004c00280f7004e021409e8009000e04d4085801b006a013c4bf803b01c205d400580ab027643ec2a2873500b6163c24b400b8026009c2d28cbd04910026002802704810016042813d000a00c402e8008800b001402e8085027a00260218bb30efe1e7c5e94005827a007c08e8005004e021409e85590012098c02982110c82184c00580dd112e005403e8016801700cc124810507fa00841a6812880131c040788bb3001215ec0214009976602746d580b305122f4a002c085027a2502001c005027a00040428003128200243bd8bb280132ecc5e980a10985000e09e8001010a250409e80010012000c02c8bd28013001409e80012562002481083930502290a004c6d90f46406c002926b0ae615e436787a525621a3c1d3813d044211e40138001010a000c016813714861a6c42f8bd5224e1a7c8f18b6b0c5a18a455f82810016182c3a8870101e227443b38e9700ea198c9d64005827a000402140038742003a000c011006e00041078003010a00e2001c02d06a2000c002803c8007048c1018049052611f43d88707166a0a840cd85b309be1c442fa81470d8500060088001041e080c0264001802200dc002813d00060884004820f00464a2431092bb010a07f4006803f02024d4440f800102de1824015400d851e00fa004c20f002200140428023003200240fe804b001a02d200cc023027a004401b8005010a0a4c3858019003a0254015401d8fbe0a040174019802200dc09e80050006088423c8173007d000e042921b00061674107802300120a4c00c881f005100662ce8023007e021490d859d0012117c23e8293042a4c44209881f0542006438880450a1618ac2d890170d2e16043054009804a032c02a4003a436000c1078023005e0024014831100a1002601c87ed0091000e001925702961dec00e81d8800b0a240048085027a0a1407880b3041e080c002802311fe02746d54009850a0214013828900b200240098135003603c412480870e6a0aba01bc20f008d00b695d921b004e06f400480770fde00b46b14011841e00da007c00f044246dc14c8195002100ee01390af0ef20d24094401b8026009c00d87950075017609f80c68007000c402405b827e100a02cc13f03c1015e00182ac80ab000c5d140518006324a025c003160901260018c70808b000c3ea404380062f3a020c003150100fe0018b8e807b000c6374039800625d201bc00318d900be0018b4c8057000c48c402980062642012c0031325008e0018c1e803b16b423e803f0735006e015806880230a641da8fcc801304fc01e400782ae003a001c05d01de02d4003800301fa04940088285010a04d4140800902be055c0bb8105003602cc226809300410026003800300220a040428009021e00a2008c13d003a00241348003026a001c72080d11eed00260048003039202d2004c0850022017400480b303b603f2004c007000601740778011004601640048025027e068c07b800300ba03bc095905b0fe6130484e8454804b04fc001805d0096068c0778097016a0154056821d213a130402d402380ba4b6407e4011800604d402f4009800e01740bb815f01de025c07e806105aa016a002c13304061c02001c003000a473c0214003800a01740778007000600240128011004604948a680f5016a00bc0d4801d012e03f40428051008204f4021817d0152094c05c815b016247542d58571006e0004080807301d60e74704403782b611e402e8097003a00e44088098805f001402e80ef0092000c042812501fa00bc028804100ba03bc05a804303d606e40eb93da805f001404291cf005e0a2401b402f800a01740778049016a049404b805b0a3e473c13380070022008c8a680b1005e056a020c285124e1ef2002c13f000a000c02e80ef024a010408d8023012e010c459806b08a900de00180b300bd001609f800300ba03f40778049024a010408d8097003a02d402880430ad611b40028289050a16443b1886904fe09aa002c05d004603f40018043012e03bc092804908da007405a800504a600340544005827e017407e80030086025c0778125009211b405a803727b600140dd403780ba025c0778125009211b407e801d016a075c14081b904f609a2017c03700ba025c00e80230cae000c07e85711fb6056c23c805d012e00740038039017a0d141ce868b08be392c64c8edb01920f7c3a6400580fa10f2001c13f00ba03bc02481250082046c01180b5000e012c02b886b000a0b2c02a802f016201140288003006e01bc2ba8868800701740778097016a11b4001832d0185011609f805d005e008c04b80ef024a0fc41e880fd00ca02c400282cb10d6001c01b83710007017407780b5000e03d40018020805f001402e802310d603bc0928007016200bc28f85c1239e00de00083e11fe60e1c731402f827e008c00282cb00ba02d402b80ef0092010408d8097003a134c02d83cf08aa038c022865700c64a62002c05d01de049401180670a420014008905a800b04fc02e80670082046c01b802f000a10f201bc05d01de) (ReplayFast.packedGroup 0 0x27a021400089410002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25674 : (runProg 6 (evenMask 217) (s25674,get4 s25674 0) p25674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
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
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h28 h42 h64 h72 h76 h79 h80 h94 h103 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25674 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4325,(R (R Z7831 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5411,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2235,Z5780,Z2235,Z2235⟩,⟨Z2947,Z7007,Z2947,Z2947⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4584,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u94 (R u93 Z1531 93) 94),(R (R Z5490 u42 42) u106 106),(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,⟨(R u109 Z2411 109),Z5859,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3099 u128 128),Z7248,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u12 Z522 12),Z5096,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1832,Z5581,Z1832,Z1832⟩,⟨Z2575,Z6803,Z2575,Z2575⟩,⟨Z3577,(R Z7513 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z970,Z5180,Z970,Z970⟩,⟨Z1975,Z5677,Z1975,Z1975⟩,⟨Z2751,Z6888,Z2751,Z2751⟩,⟨Z3830,(R (R (R Z7717 u28 28) u64 64) u128 128),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4362,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1333 u28 28) u30 30),(R (R Z5436 u42 42) u106 106),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u12 Z2261 12),(R (R Z5799 u42 42) u106 106),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2999,(R Z7042 u28 28),Z2999,Z2999⟩⟩,⟨⟨Z267,(R Z4644 u103 103),Z267,Z267⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5507,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2472,(R Z6720 u28 28),Z2472,Z2472⟩,⟨(R Z3234 u64 64),Z7275,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z5119 u103 103),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1853,Z5608,Z1853,Z1853⟩,⟨(R u113 Z2613 113),(R Z6833 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3637,(R (R Z7551 u64 64) u128 128),Z3637,Z3637⟩⟩,⟨⟨(R u24 Z1008 24),Z5317,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u8 Z2037 8),Z5701,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2782,Z6911,Z2782,Z2782⟩,⟨Z3878,Z7744,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4464,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1385 u28 28),(R Z5456 u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2303 45),(R (R (R Z5818 u42 42) u103 103) u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3033,(R (R (R Z7127 u28 28) u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4670 u42 42) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1759 u106 106),Z5536,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2512 113),Z6743,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3337,(R Z7344 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z5141 u42 42) u106 106),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1869,(R Z5627 u103 103),Z1869,Z1869⟩,⟨Z2660,Z6850,Z2660,Z2660⟩,⟨Z3689,(R (R Z7604 u64 64) u128 128),Z3689,Z3689⟩⟩,⟨⟨(R u29 Z1044 29),Z5347,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5727 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2820,(R Z6948 u28 28),Z2820,Z2820⟩,⟨Z4144,Z7773,Z4144,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4526 u42 42) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1452,(R (R Z5474 u42 42) u106 106),Z1452,Z1452⟩,⟨(R u45 Z2338 45),(R (R Z5840 u42 42) u106 106),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3054,(R (R Z7166 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R u65 Z447 65),Z4732,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1815,(R Z5561 u103 103),Z1815,Z1815⟩,⟨(R u49 Z2528 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3493,Z7370,Z3493,Z3493⟩⟩,⟨⟨Z923,Z5164,Z923,Z923⟩,⟨Z1953,Z5646,Z1953,Z1953⟩,⟨Z2678,Z6867,Z2678,Z2678⟩,⟨Z3763,(R (R (R Z7696 u28 28) u64 64) u128 128),Z3763,Z3763⟩⟩,⟨⟨(R u24 Z1154 24),(R (R Z5383 u42 42) u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2209,Z5744,Z2209,Z2209⟩,⟨Z2867,(R Z6985 u28 28),Z2867,Z2867⟩,⟨Z4184,Z7801,Z4184,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4336,(R (R Z7839 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5422,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2239,Z5786,Z2239,Z2239⟩,⟨(R Z2967 u42 42),Z7014,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4607,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u94 (R u93 Z1535 93) 94),Z5494,(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5864,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨(R Z3104 u128 128),Z7255,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u79 Z555 79),Z5100,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1836,Z5586,Z1836,Z1836⟩,⟨(R u49 Z2579 49),Z6808,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3593,Z7522,Z3593,Z3593⟩⟩,⟨⟨Z986,Z5184,Z986,Z986⟩,⟨Z1996,(R Z5682 u103 103),Z1996,Z1996⟩,⟨Z2762,Z6893,Z2762,Z2762⟩,⟨Z3857,(R (R (R Z7729 u28 28) u64 64) u128 128),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4396 u42 42) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1347,Z5440,Z1347,Z1347⟩,⟨Z2274,Z5804,Z2274,Z2274⟩,⟨Z3011,Z7061,Z3011,Z3011⟩⟩,⟨⟨Z292,(R (R Z4652 u42 42) u106 106),Z292,Z292⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5515,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2482 u128 128),Z6724,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z7281,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z5123,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1857,Z5614,Z1857,Z1857⟩,⟨(R u113 Z2617 113),(R (R (R Z6838 u28 28) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3644,(R Z7578 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z1023,Z5321,Z1023,Z1023⟩,⟨(R u8 Z2043 8),(R (R Z5710 u42 42) u106 106),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2786,Z6915,Z2786,Z2786⟩,⟨Z3882,Z7748,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4488 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1406,Z5460,Z1406,Z1406⟩,⟨(R u109 Z2313 109),(R (R (R Z5822 u42 42) u103 103) u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3038,(R (R Z7136 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4680,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R Z1763 u106 106),Z5540,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2516 113),Z6750,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3433,(R Z7348 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5148,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1905 109),(R (R Z5632 u42 42) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2666,(R (R Z6855 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3726,Z7616,Z3726,Z3726⟩⟩,⟨⟨Z1102,Z5362,Z1102,Z1102⟩,⟨(R u45 Z2096 45),(R Z5731 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2834 u103 103),Z6954,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨(R Z4160 u103 103),Z7779,(R Z4160 u103 103),(R Z4160 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4532,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1462 u76 76),Z5478,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2359 109),(R (R Z5845 u42 42) u106 106),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7187 u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z471 12),Z5082,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1820,(R Z5565 u103 103),Z1820,Z1820⟩,⟨(R u49 Z2532 49),Z6772,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3500,Z7381,Z3500,Z3500⟩⟩,⟨⟨Z932,(R Z5168 u103 103),Z932,Z932⟩,⟨Z1960,Z5654,Z1960,Z1960⟩,⟨(R u113 Z2708 113),Z6872,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3771,(R Z7700 u28 28),Z3771,Z3771⟩⟩,⟨⟨Z1174,(R Z5393 u103 103),Z1174,Z1174⟩,⟨Z2214,Z5748,Z2214,Z2214⟩,⟨(R Z2887 u128 128),(R (R (R Z6991 u28 28) u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩,⟨Z4260,Z7806,Z4260,Z4260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4344 u42 42) u106 106),(R (R Z7848 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u24 Z1223 24),Z5426,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2247,(R Z5791 u103 103),Z2247,Z2247⟩,⟨Z2983,Z7020,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z233 65),Z4620,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1555 29),Z5498,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2457 u16 16),Z5869,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3179 u64 64),Z7259,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u12 Z567 12),Z5106,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1844,Z5599,Z1844,Z1844⟩,⟨(R u49 Z2589 49),Z6813,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3615,Z7534,Z3615,Z3615⟩⟩,⟨⟨Z992,Z5188,Z992,Z992⟩,⟨Z2001,(R (R Z5690 u42 42) u106 106),Z2001,Z2001⟩,⟨Z2771,Z6901,Z2771,Z2771⟩,⟨Z3864,Z7734,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4420,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1357 u89 89),Z5445,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5809,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3018,(R Z7096 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4660 u42 42) u106 106),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1712,Z5526,Z1712,Z1712⟩,⟨(R u49 Z2499 49),(R (R Z6730 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3319,(R Z7309 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u94 (R u80 Z709 80) 94),(R (R Z5131 u42 42) u106 106),(R u94 (R u80 Z709 80) 94),(R u94 (R u80 Z709 80) 94)⟩,⟨Z1861,(R (R Z5618 u42 42) u106 106),Z1861,Z1861⟩,⟨Z2645,Z6842,Z2645,Z2645⟩,⟨Z3656,(R (R (R Z7587 u28 28) u64 64) u128 128),Z3656,Z3656⟩⟩,⟨⟨Z1030,Z5329,Z1030,Z1030⟩,⟨(R u8 Z2048 8),(R Z5717 u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2801,Z6922,Z2801,Z2801⟩,⟨Z3886,Z7757,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4508,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1410 u89 89),Z5464,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u109 Z2319 109),(R Z5829 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3044,Z7143,Z3044,Z3044⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4696,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1789,Z5548,Z1789,Z1789⟩,⟨(R u113 Z2520 113),Z6755,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3452,Z7353,Z3452,Z3452⟩⟩,⟨⟨Z894,Z5156,Z894,Z894⟩,⟨Z1924,(R (R Z5637 u42 42) u106 106),Z1924,Z1924⟩,⟨Z2670,Z6859,Z2670,Z2670⟩,⟨Z3739,(R (R Z7629 u64 64) u128 128),Z3739,Z3739⟩⟩,⟨⟨Z1114,(R (R Z5366 u42 42) u106 106),Z1114,Z1114⟩,⟨(R Z2133 u106 106),(R (R Z5735 u42 42) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2841,Z6963,Z2841,Z2841⟩,⟨Z4165,Z7785,Z4165,Z4165⟩⟩⟩,⟨⟨⟨Z141,Z4548,Z141,Z141⟩,⟨(R u29 Z1473 29),(R Z5482 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,(R (R Z5849 u42 42) u106 106),Z2382,Z2382⟩,⟨Z3082,Z7221,Z3082,Z3082⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5088,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1824,Z5572,Z1824,Z1824⟩,⟨(R u113 Z2552 113),(R (R Z6778 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3531,(R (R Z7387 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z941,(R (R Z5172 u42 42) u106 106),Z941,Z941⟩,⟨Z1967,Z5660,Z1967,Z1967⟩,⟨Z2734,Z6878,Z2734,Z2734⟩,⟨Z3794,(R Z7706 u28 28),Z3794,Z3794⟩⟩,⟨⟨(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R Z5401 u42 42) u106 106),(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,⟨Z2222,(R (R Z5754 u42 42) u106 106),Z2222,Z2222⟩,⟨(R (R Z2891 u88 88) u128 128),Z6995,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩,⟨Z4294,(R (R Z7816 u64 64) u128 128),Z4294,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4356,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1327,Z5430,Z1327,Z1327⟩,⟨(R u12 Z2251 12),(R Z5795 u103 103),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2995 u106 106),(R (R Z7026 u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u8 Z251 8),(R Z4627 u103 103),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u29 Z1568 29),Z5502,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6569,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u94 Z3202 94),Z7266,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5111,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1848,Z5603,Z1848,Z1848⟩,⟨(R u113 Z2603 113),(R Z6829 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3620,Z7546,Z3620,Z3620⟩⟩,⟨⟨Z999,Z5192,Z999,Z999⟩,⟨Z2032,Z5697,Z2032,Z2032⟩,⟨Z2775,Z6907,Z2775,Z2775⟩,⟨Z3874,(R (R Z7740 u64 64) u128 128),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4442 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1381 u28 28),Z5452,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2297 45),Z5813,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3029,(R Z7120 u28 28),Z3029,Z3029⟩⟩,⟨⟨Z300,(R (R Z4666 u42 42) u106 106),Z300,Z300⟩,⟨(R Z1737 u42 42),Z5532,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2508 113),Z6739,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3328,Z7323,Z3328,Z3328⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u95 95),Z5136,(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R u79 (R Z776 u77 77) 79) u95 95)⟩,⟨Z1865,Z5623,Z1865,Z1865⟩,⟨Z2652,Z6846,Z2652,Z2652⟩,⟨Z3679,Z7591,Z3679,Z3679⟩⟩,⟨⟨(R Z1037 u88 88),Z5336,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2067,Z5722,Z2067,Z2067⟩,⟨Z2810,Z6926,Z2810,Z2810⟩,⟨Z4131,Z7769,Z4131,Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4520,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1443,Z5469,Z1443,Z1443⟩,⟨(R u45 Z2331 45),(R Z5835 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3049,(R (R Z7151 u64 64) u128 128),Z3049,Z3049⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4720,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1811,Z5557,Z1811,Z1811⟩,⟨(R u49 Z2524 49),Z6759,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,(R (R Z7361 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z908,Z5160,Z908,Z908⟩,⟨Z1943,Z5642,Z1943,Z1943⟩,⟨Z2674,Z6863,Z2674,Z2674⟩,⟨Z3759,(R Z7690 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z1140,Z5371,Z1140,Z1140⟩,⟨Z2198,Z5740,Z2198,Z2198⟩,⟨Z2852,(R (R Z6970 u64 64) u128 128),Z2852,Z2852⟩,⟨Z4176,(R (R Z7795 u64 64) u128 128),Z4176,Z4176⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4563 u42 42) u106 106),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u94 (R u93 Z1527 93) 94),(R Z5486 u103 103),(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,⟨(R u45 Z2393 45),Z5855,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3092,(R Z7240 u28 28),Z3092,Z3092⟩⟩,⟨⟨(R u12 Z515 12),Z5092,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1828,Z5577,Z1828,Z1828⟩,⟨(R u113 Z2556 113),Z6797,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3566,(R Z7490 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z960,(R (R Z5176 u42 42) u106 106),Z960,Z960⟩,⟨Z1971,(R Z5672 u103 103),Z1971,Z1971⟩,⟨Z2745,(R (R Z6883 u64 64) u128 128),Z2745,Z2745⟩,⟨Z3816,(R Z7712 u28 28),Z3816,Z3816⟩⟩,⟨⟨(R u24 Z1205 24),Z5407,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2229,(R (R Z5771 u42 42) u106 106),Z2229,Z2229⟩,⟨(R u113 Z2927 113),Z7001,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4312,(R (R Z7822 u64 64) u128 128),Z4312,Z4312⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4328,(R (R Z7832 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5416,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2236,Z5781,Z2236,Z2236⟩,⟨Z2953,(R (R Z7008 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R Z190 u72 72),(R Z4592 u103 103),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u94 (R u93 Z1532 93) 94),(R (R Z5491 u42 42) u106 106),(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z5861,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨(R Z3100 u128 128),Z7249,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u79 Z550 79),Z5097,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1833,Z5582,Z1833,Z1833⟩,⟨(R u49 Z2576 49),Z6804,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3578,(R Z7515 u28 28),Z3578,Z3578⟩⟩,⟨⟨Z972,Z5181,Z972,Z972⟩,⟨Z1976,Z5678,Z1976,Z1976⟩,⟨Z2754,(R Z6890 u28 28),Z2754,Z2754⟩,⟨Z3847,(R Z7721 u28 28),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z35,Z4364,Z35,Z35⟩,⟨(R u94 Z1344 94),Z5437,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u12 Z2262 12),(R (R Z5800 u42 42) u106 106),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3005,Z7050,Z3005,Z3005⟩⟩,⟨⟨Z282,(R Z4647 u103 103),Z282,Z282⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5508,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2474 80),Z6721,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3235 u64 64),Z7276,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5120 u42 42) u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1854,(R Z5609 u103 103),Z1854,Z1854⟩,⟨(R u113 Z2614 113),(R Z6834 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3639,Z7552,Z3639,Z3639⟩⟩,⟨⟨Z1017,Z5318,Z1017,Z1017⟩,⟨Z2038,Z5704,Z2038,Z2038⟩,⟨Z2783,Z6912,Z2783,Z2783⟩,⟨Z3879,Z7745,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4468,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1394,(R (R Z5457 u42 42) u106 106),Z1394,Z1394⟩,⟨(R u45 Z2304 45),(R (R (R Z5819 u42 42) u103 103) u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3034,Z7128,Z3034,Z3034⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4671 u42 42) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1760 u106 106),Z5537,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2513 113),Z6746,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3339,(R Z7345 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5142,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1870,(R Z5628 u103 103),Z1870,Z1870⟩,⟨Z2661,Z6851,Z2661,Z2661⟩,⟨Z3690,Z7606,Z3690,Z3690⟩⟩,⟨⟨Z1095,Z5358,Z1095,Z1095⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5728 u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2822,Z6950,Z2822,Z2822⟩,⟨Z4148,Z7774,Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4527 u42 42) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1454,Z5475,Z1454,Z1454⟩,⟨(R u45 Z2339 45),(R (R Z5841 u42 42) u106 106),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3055,(R (R Z7172 u64 64) u128 128),Z3055,Z3055⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5073,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R Z1817 u103 103),(R Z5562 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2529 49),(R Z6768 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3495,Z7371,Z3495,Z3495⟩⟩,⟨⟨Z925,(R (R (R Z5165 u42 42) u103 103) u106 106),Z925,Z925⟩,⟨Z1954,Z5648,Z1954,Z1954⟩,⟨Z2679,(R (R Z6868 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3764,(R Z7697 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R u24 Z1155 24),Z5385,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2210,Z5745,Z2210,Z2210⟩,⟨Z2869,(R Z6986 u28 28),Z2869,Z2869⟩,⟨Z4188,(R (R Z7802 u64 64) u128 128),Z4188,Z4188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4338 u103 103),(R (R Z7841 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u24 Z1219 24),(R Z5423 u103 103),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2240,Z5787,Z2240,Z2240⟩,⟨(R Z2970 u42 42),(R (R Z7015 u64 64) u128 128),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u1 Z195 1),Z4608,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u94 (R u93 Z1536 93) 94),Z5495,(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,⟨Z2435,Z5865,Z2435,Z2435⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7256 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u79 Z556 79),Z5101,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1837,Z5589,Z1837,Z1837⟩,⟨(R u49 Z2586 49),Z6810,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3595,Z7525,Z3595,Z3595⟩⟩,⟨⟨Z988,Z5185,Z988,Z988⟩,⟨Z1998,(R Z5683 u103 103),Z1998,Z1998⟩,⟨Z2763,Z6894,Z2763,Z2763⟩,⟨Z3858,(R (R (R Z7731 u28 28) u64 64) u128 128),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4399,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1348,Z5441,Z1348,Z1348⟩,⟨Z2276,Z5805,Z2276,Z2276⟩,⟨Z3012,Z7066,Z3012,Z3012⟩⟩,⟨⟨Z293,(R (R Z4655 u42 42) u106 106),Z293,Z293⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5516,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),Z6725,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R Z7282 u64 64) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5125,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1858,Z5615,Z1858,Z1858⟩,⟨Z2626,Z6839,Z2626,Z2626⟩,⟨Z3649,(R Z7579 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z1024,Z5322,Z1024,Z1024⟩,⟨Z2044,Z5714,Z2044,Z2044⟩,⟨Z2787,(R (R Z6916 u64 64) u128 128),Z2787,Z2787⟩,⟨Z3883,Z7752,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z87,Z4490,Z87,Z87⟩,⟨(R (R Z1407 u89 89) u95 95),Z5461,(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,⟨(R u109 Z2314 109),(R Z5824 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3041,Z7137,Z3041,Z3041⟩⟩,⟨⟨(R u8 Z357 8),Z4688,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1765,Z5541,Z1765,Z1765⟩,⟨(R u113 Z2517 113),Z6751,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3434,(R Z7350 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5149 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1906 109),(R (R Z5633 u42 42) u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2667,Z6856,Z2667,Z2667⟩,⟨Z3729,(R (R Z7617 u64 64) u128 128),Z3729,Z3729⟩⟩,⟨⟨(R u24 Z1107 24),Z5363,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z2121 109),(R (R Z5732 u42 42) u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2836 u103 103),(R (R Z6958 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨(R (R Z4162 u42 42) u106 106),Z7780,(R (R Z4162 u42 42) u106 106),(R (R Z4162 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4535,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1463 u76 76),Z5479,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2363 109),(R (R Z5846 u42 42) u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7208,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z473 12),Z5083,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1821,(R (R Z5566 u42 42) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2549 113),Z6773,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3503,(R (R Z7382 u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨Z933,(R Z5169 u103 103),Z933,Z933⟩,⟨Z1962,(R (R Z5656 u42 42) u106 106),Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3773,(R Z7703 u28 28),Z3773,Z3773⟩⟩,⟨⟨Z1193,(R (R Z5398 u42 42) u106 106),Z1193,Z1193⟩,⟨Z2217,Z5750,Z2217,Z2217⟩,⟨(R (R Z2888 u88 88) u128 128),Z6992,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,⟨Z4262,(R (R Z7807 u64 64) u128 128),Z4262,Z4262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4345,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1255 29),Z5427,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2248,(R Z5792 u103 103),Z2248,Z2248⟩,⟨Z2987,(R (R Z7021 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R (R (R Z4621 u42 42) u103 103) u106 106),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u29 Z1557 29),Z5499,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5871,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7263,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u12 Z569 12),(R Z5107 u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1845,(R Z5600 u103 103),Z1845,Z1845⟩,⟨(R u49 Z2590 49),Z6815,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3616,Z7536,Z3616,Z3616⟩⟩,⟨⟨Z993,Z5189,Z993,Z993⟩,⟨Z2002,(R (R Z5692 u42 42) u106 106),Z2002,Z2002⟩,⟨Z2772,Z6903,Z2772,Z2772⟩,⟨Z3866,Z7735,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4428,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1360,(R (R Z5447 u42 42) u106 106),Z1360,Z1360⟩,⟨(R (R Z2292 u76 76) u106 106),Z5810,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3023,(R (R Z7106 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4662 u42 42) u106 106),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1733 u42 42),Z5527,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2505 49),Z6734,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3320,Z7311,Z3320,Z3320⟩⟩,⟨⟨(R u94 (R u80 Z711 80) 94),Z5132,(R u94 (R u80 Z711 80) 94),(R u94 (R u80 Z711 80) 94)⟩,⟨Z1862,Z5619,Z1862,Z1862⟩,⟨Z2649,Z6843,Z2649,Z2649⟩,⟨Z3672,Z7588,Z3672,Z3672⟩⟩,⟨⟨Z1031,Z5330,Z1031,Z1031⟩,⟨(R u8 Z2049 8),(R (R Z5718 u42 42) u106 106),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2804,Z6923,Z2804,Z2804⟩,⟨Z4126,(R (R Z7758 u64 64) u128 128),Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4512,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1412 u89 89) u95 95),(R Z5465 u103 103),(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,⟨(R u109 Z2322 109),(R Z5830 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3046,(R (R Z7144 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4699,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1791,(R Z5551 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2521 113),Z6756,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3454,Z7354,Z3454,Z3454⟩⟩,⟨⟨Z904,(R Z5157 u103 103),Z904,Z904⟩,⟨Z1936,Z5638,Z1936,Z1936⟩,⟨Z2671,Z6860,Z2671,Z2671⟩,⟨Z3741,(R (R Z7632 u64 64) u128 128),Z3741,Z3741⟩⟩,⟨⟨(R Z1120 u30 30),Z5367,(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z2189,(R (R Z5736 u42 42) u106 106),Z2189,Z2189⟩,⟨(R u24 Z2844 24),Z6964,(R u24 Z2844 24),(R u24 Z2844 24)⟩,⟨Z4168,(R (R Z7786 u64 64) u128 128),Z4168,Z4168⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4551,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u29 Z1475 29),(R Z5483 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2383 45),(R (R Z5850 u42 42) u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3086,(R (R Z7226 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5089,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1825,Z5574,Z1825,Z1825⟩,⟨(R u113 Z2553 113),Z6793,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3536,(R (R Z7394 u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨Z957,(R (R Z5173 u42 42) u106 106),Z957,Z957⟩,⟨Z1968,Z5661,Z1968,Z1968⟩,⟨Z2736,Z6879,Z2736,Z2736⟩,⟨Z3797,(R Z7709 u28 28),Z3797,Z3797⟩⟩,⟨⟨(R (R Z1199 u88 88) u95 95),(R (R Z5402 u42 42) u106 106),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨Z2223,(R (R (R Z5761 u42 42) u103 103) u106 106),Z2223,Z2223⟩,⟨(R (R Z2892 u88 88) u128 128),Z6996,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩,⟨Z4296,(R (R Z7817 u64 64) u128 128),Z4296,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4357,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1328 u28 28) u30 30),Z5432,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u12 Z2252 12),(R (R Z5796 u42 42) u106 106),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z2996 u106 106),(R (R Z7030 u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4628 u103 103),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1606,Z5504,Z1606,Z1606⟩,⟨Z2466,Z6713,Z2466,Z2466⟩,⟨(R (R Z3205 u125 125) u128 128),Z7269,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5112,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1850,Z5604,Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R Z6830 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3632,Z7547,Z3632,Z3632⟩⟩,⟨⟨(R u24 Z1001 24),Z5313,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2033,Z5698,Z2033,Z2033⟩,⟨Z2776,Z6908,Z2776,Z2776⟩,⟨Z3875,Z7741,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4443 u42 42) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1382 u28 28),Z5453,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2298 45),Z5815,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3030,(R Z7121 u28 28),Z3030,Z3030⟩⟩,⟨⟨(R u8 Z303 8),(R (R Z4667 u42 42) u106 106),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1750,Z5533,Z1750,Z1750⟩,⟨(R u113 Z2509 113),Z6740,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3331,Z7326,Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z5137,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨Z1866,Z5624,Z1866,Z1866⟩,⟨Z2653,(R (R Z6847 u64 64) u128 128),Z2653,Z2653⟩,⟨Z3680,(R (R Z7596 u64 64) u128 128),Z3680,Z3680⟩⟩,⟨⟨(R Z1038 u88 88),Z5338,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2068,Z5723,Z2068,Z2068⟩,⟨Z2815,Z6930,Z2815,Z2815⟩,⟨Z4132,Z7770,Z4132,Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4523 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1444,Z5470,Z1444,Z1444⟩,⟨(R u45 Z2332 45),(R Z5837 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3050,Z7156,Z3050,Z3050⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4724,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1812 u103 103),Z5558,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2525 49),Z6760,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3488,Z7362,Z3488,Z3488⟩⟩,⟨⟨Z920,Z5161,Z920,Z920⟩,⟨Z1946,Z5643,Z1946,Z1946⟩,⟨Z2675,Z6864,Z2675,Z2675⟩,⟨Z3760,(R Z7691 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u94 Z1141 94),(R (R Z5375 u42 42) u106 106),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2199,Z5741,Z2199,Z2199⟩,⟨(R u24 Z2853 24),(R Z6982 u28 28),(R u24 Z2853 24),(R u24 Z2853 24)⟩,⟨Z4178,(R (R Z7796 u64 64) u128 128),Z4178,Z4178⟩⟩⟩,⟨⟨⟨Z177,(R (R Z4564 u42 42) u106 106),Z177,Z177⟩,⟨(R u94 (R u93 Z1528 93) 94),(R Z5487 u103 103),(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,⟨(R u45 Z2394 45),Z5856,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3093,(R Z7242 u28 28),Z3093,Z3093⟩⟩,⟨⟨(R u12 Z516 12),Z5093,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1829,Z5578,Z1829,Z1829⟩,⟨(R u113 Z2557 113),Z6799,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3572,Z7492,Z3572,Z3572⟩⟩,⟨⟨Z967,(R (R Z5177 u42 42) u106 106),Z967,Z967⟩,⟨Z1972,Z5674,Z1972,Z1972⟩,⟨Z2748,Z6884,Z2748,Z2748⟩,⟨Z3821,(R Z7714 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R u24 (R u8 Z1207 8) 24),Z5408,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2230,(R (R Z5772 u42 42) u106 106),Z2230,Z2230⟩,⟨(R u113 Z2933 113),Z7002,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4316,(R (R Z7826 u64 64) u128 128),Z4316,Z4316⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4333,Z7834,(R u65 Z19 65)⟩,⟨(R u24 Z1216 24),Z5419,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2237,Z5783,Z2237,Z2237⟩,⟨Z2959,Z7010,Z2959,Z2959⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4595 u42 42) u106 106),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u94 (R u93 Z1533 93) 94),(R (R Z5492 u42 42) u106 106),(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,⟨(R u109 Z2420 109),Z5862,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3101 u128 128),Z7250,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u79 Z551 79),Z5098,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1834,Z5583,Z1834,Z1834⟩,⟨(R u49 Z2577 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3589,(R Z7516 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z979,Z5182,Z979,Z979⟩,⟨Z1983,Z5679,Z1983,Z1983⟩,⟨Z2755,Z6891,Z2755,Z2755⟩,⟨Z3854,(R (R (R Z7722 u28 28) u64 64) u128 128),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4368,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 Z1345 94),Z5438,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R Z2263 u42 42),(R (R Z5801 u42 42) u106 106),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3006,(R Z7057 u28 28),Z3006,Z3006⟩⟩,⟨⟨Z290,(R Z4648 u103 103),Z290,Z290⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5511,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2476 80),Z6722,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3237,(R (R Z7277 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z671,Z5121,Z671,Z671⟩,⟨Z1855,(R (R Z5610 u42 42) u106 106),Z1855,Z1855⟩,⟨(R u113 Z2615 113),(R Z6836 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3641,(R (R Z7556 u64 64) u128 128),Z3641,Z3641⟩⟩,⟨⟨Z1018,(R Z5319 u103 103),Z1018,Z1018⟩,⟨(R u8 Z2039 8),Z5705,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2784,Z6913,Z2784,Z2784⟩,⟨Z3880,Z7746,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4472,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1395,Z5458,Z1395,Z1395⟩,⟨(R u45 Z2306 45),(R (R (R Z5820 u42 42) u103 103) u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3035,Z7129,Z3035,Z3035⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4672 u42 42) u106 106),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1761,Z5538,Z1761,Z1761⟩,⟨(R u113 Z2514 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3393,(R Z7346 u28 28),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5144,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1873 45),(R Z5629 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2663,Z6853,Z2663,Z2663⟩,⟨Z3716,(R (R Z7611 u64 64) u128 128),Z3716,Z3716⟩⟩,⟨⟨(R u24 Z1096 24),Z5359,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5729 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2828,Z6952,Z2828,Z2828⟩,⟨Z4152,(R (R Z7775 u64 64) u128 128),Z4152,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4528 u42 42) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1457,Z5476,Z1457,Z1457⟩,⟨(R u109 Z2357 109),(R (R Z5843 u42 42) u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3060,Z7180,Z3060,Z3060⟩⟩,⟨⟨Z459,Z5077,Z459,Z459⟩,⟨Z1818,(R Z5563 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2530 49),Z6769,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3496,Z7375,Z3496,Z3496⟩⟩,⟨⟨Z930,(R Z5166 u103 103),Z930,Z930⟩,⟨Z1956,Z5650,Z1956,Z1956⟩,⟨Z2680,Z6869,Z2680,Z2680⟩,⟨Z3765,(R Z7698 u28 28),Z3765,Z3765⟩⟩,⟨⟨(R u24 Z1158 24),(R (R (R Z5390 u42 42) u103 103) u106 106),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2211,Z5746,Z2211,Z2211⟩,⟨Z2872,(R Z6987 u28 28),Z2872,Z2872⟩,⟨Z4254,Z7803,Z4254,Z4254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4342 u42 42) u106 106),(R (R Z7842 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R (R Z5424 u42 42) u106 106),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2241,Z5788,Z2241,Z2241⟩,⟨Z2973,Z7016,Z2973,Z2973⟩⟩,⟨⟨(R u65 Z221 65),Z4612,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 Z1552 94),Z5496,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2440,Z5867,Z2440,Z2440⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7257,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u79 Z557 79),Z5103,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1838,Z5593,Z1838,Z1838⟩,⟨(R u49 Z2587 49),Z6811,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3613,(R (R Z7530 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z989,Z5186,Z989,Z989⟩,⟨Z1999,(R (R Z5688 u42 42) u106 106),Z1999,Z1999⟩,⟨Z2764,Z6896,Z2764,Z2764⟩,⟨Z3860,(R (R (R Z7732 u28 28) u64 64) u128 128),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4403,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1349,Z5442,Z1349,Z1349⟩,⟨Z2285,Z5806,Z2285,Z2285⟩,⟨Z3016,(R (R Z7067 u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4656 u42 42) u106 106),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5521,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2495 49),Z6726,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3263 u95 95) u125 125),(R (R Z7291 u64 64) u128 128),(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5126,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1859,Z5616,Z1859,Z1859⟩,⟨Z2628,Z6840,Z2628,Z2628⟩,⟨Z3651,(R Z7580 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z1025,Z5323,Z1025,Z1025⟩,⟨(R u8 Z2045 8),Z5715,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2795,Z6918,Z2795,Z2795⟩,⟨Z3884,(R (R Z7753 u64 64) u128 128),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z88,Z4495,Z88,Z88⟩,⟨(R (R Z1408 u89 89) u95 95),Z5462,(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,⟨(R u109 Z2315 109),(R Z5826 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3042,Z7138,Z3042,Z3042⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4694,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1770,(R (R Z5544 u42 42) u106 106),Z1770,Z1770⟩,⟨(R u113 Z2518 113),(R Z6753 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3439,(R Z7351 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5150 u42 42) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1917 109),(R (R Z5634 u42 42) u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2668,Z6857,Z2668,Z2668⟩,⟨Z3735,Z7618,Z3735,Z3735⟩⟩,⟨⟨(R u24 Z1108 24),Z5364,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z2122 109),(R (R Z5733 u42 42) u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2839 u103 103),Z6961,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨(R (R Z4163 u42 42) u106 106),(R (R Z7781 u64 64) u128 128),(R (R Z4163 u42 42) u106 106),(R (R Z4163 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4540,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1464 u76 76),Z5480,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2364 109),(R (R Z5847 u42 42) u106 106),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3080,(R (R Z7214 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R Z506 u76 76),Z5084,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1822,(R (R Z5567 u42 42) u106 106),Z1822,Z1822⟩,⟨(R u113 Z2550 113),Z6774,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3505,Z7383,Z3505,Z3505⟩⟩,⟨⟨Z934,(R Z5170 u103 103),Z934,Z934⟩,⟨Z1963,Z5657,Z1963,Z1963⟩,⟨(R u113 Z2719 113),Z6875,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3774,(R (R (R Z7704 u28 28) u64 64) u128 128),Z3774,Z3774⟩⟩,⟨⟨(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R Z5399 u42 42) u106 106),(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,⟨Z2219,Z5751,Z2219,Z2219⟩,⟨(R Z2889 u88 88),Z6993,(R Z2889 u88 88),(R Z2889 u88 88)⟩,⟨Z4272,(R (R Z7811 u64 64) u128 128),Z4272,Z4272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4350,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1307,Z5428,Z1307,Z1307⟩,⟨(R u12 Z2249 12),(R Z5793 u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2993 u106 106),Z7022,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z247,(R (R (R Z4623 u42 42) u103 103) u106 106),Z247,Z247⟩,⟨(R u29 Z1564 29),Z5500,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5872,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7264 u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z5108 u42 42) u106 106),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1846,(R (R Z5601 u42 42) u106 106),Z1846,Z1846⟩,⟨(R u49 Z2591 49),Z6816,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3618,(R (R Z7538 u64 64) u128 128),Z3618,Z3618⟩⟩,⟨⟨(R u24 Z995 24),Z5190,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2030,Z5693,Z2030,Z2030⟩,⟨Z2773,Z6904,Z2773,Z2773⟩,⟨Z3868,Z7738,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4431,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1376,Z5448,Z1376,Z1376⟩,⟨(R Z2293 u76 76),Z5811,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3026,(R Z7118 u28 28),Z3026,Z3026⟩⟩,⟨⟨Z298,(R (R Z4663 u42 42) u106 106),Z298,Z298⟩,⟨Z1735,Z5530,Z1735,Z1735⟩,⟨(R u113 Z2506 113),(R Z6737 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3325,(R (R Z7319 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z5133,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1863,Z5620,Z1863,Z1863⟩,⟨Z2650,Z6844,Z2650,Z2650⟩,⟨Z3675,Z7589,Z3675,Z3675⟩⟩,⟨⟨Z1035,(R (R Z5333 u42 42) u106 106),Z1035,Z1035⟩,⟨(R u8 Z2050 8),Z5719,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2807,Z6924,Z2807,Z2807⟩,⟨Z4128,(R (R Z7762 u64 64) u128 128),Z4128,Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4514,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1440,(R (R Z5466 u42 42) u106 106),Z1440,Z1440⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z5831 u103 103),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3047,Z7146,Z3047,Z3047⟩⟩,⟨⟨(R u8 Z366 8),Z4707,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1799,(R (R Z5552 u42 42) u106 106),Z1799,Z1799⟩,⟨Z2522,Z6757,Z2522,Z2522⟩,⟨Z3455,Z7356,Z3455,Z3455⟩⟩,⟨⟨Z906,(R (R Z5158 u42 42) u106 106),Z906,Z906⟩,⟨Z1937,Z5639,Z1937,Z1937⟩,⟨Z2672,Z6861,Z2672,Z2672⟩,⟨Z3756,(R Z7688 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u94 Z1138 94),Z5368,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2196,(R (R Z5737 u42 42) u106 106),Z2196,Z2196⟩,⟨Z2846,Z6965,Z2846,Z2846⟩,⟨Z4173,(R (R Z7790 u64 64) u128 128),Z4173,Z4173⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4552,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u29 Z1476 29),(R Z5484 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2384 45),(R (R Z5851 u42 42) u106 106),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3087,(R Z7238 u28 28),Z3087,Z3087⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5090,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1826,Z5575,Z1826,Z1826⟩,⟨(R u113 Z2554 113),(R Z6795 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3551,(R (R Z7396 u64 64) u128 128),Z3551,Z3551⟩⟩,⟨⟨Z958,(R (R Z5174 u42 42) u106 106),Z958,Z958⟩,⟨Z1969,Z5662,Z1969,Z1969⟩,⟨Z2742,(R (R Z6880 u64 64) u128 128),Z2742,Z2742⟩,⟨Z3811,(R Z7710 u28 28),Z3811,Z3811⟩⟩,⟨⟨(R u24 Z1203 24),Z5403,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2224,(R (R Z5769 u42 42) u106 106),Z2224,Z2224⟩,⟨(R u49 Z2895 49),Z6999,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z4300,Z7818,Z4300,Z4300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4358,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1329 u28 28) u30 30),Z5433,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨Z2259,(R (R Z5797 u42 42) u106 106),Z2259,Z2259⟩,⟨(R Z2997 u106 106),(R (R Z7033 u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4639 u103 103),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5505,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2468 80),Z6714,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3211,(R (R Z7271 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z5113,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1851,Z5606,Z1851,Z1851⟩,⟨(R u113 Z2605 113),(R Z6831 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3633,Z7549,Z3633,Z3633⟩⟩,⟨⟨(R u24 Z1002 24),Z5314,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u8 Z2034 8),Z5699,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2779,Z6909,Z2779,Z2779⟩,⟨Z3876,Z7742,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4444 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1383 u28 28),Z5454,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2299 45),Z5816,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3031,(R Z7122 u28 28),Z3031,Z3031⟩⟩,⟨⟨(R u8 Z304 8),(R (R Z4668 u42 42) u106 106),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1751,(R Z5534 u103 103),Z1751,Z1751⟩,⟨(R u113 Z2510 113),Z6741,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3333,(R (R Z7331 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z5138,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨Z1867,(R (R (R Z5625 u42 42) u103 103) u106 106),Z1867,Z1867⟩,⟨Z2654,Z6848,Z2654,Z2654⟩,⟨Z3682,Z7597,Z3682,Z3682⟩⟩,⟨⟨(R Z1040 u88 88),Z5342,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2070,(R (R (R Z5725 u42 42) u103 103) u106 106),Z2070,Z2070⟩,⟨Z2817,(R (R Z6931 u64 64) u128 128),Z2817,Z2817⟩,⟨Z4136,Z7771,Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4524 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1446,Z5472,Z1446,Z1446⟩,⟨(R u45 Z2333 45),(R (R Z5838 u42 42) u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3051,(R (R Z7157 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨(R u65 Z434 65),Z4728,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1813 u103 103),(R (R (R Z5559 u42 42) u103 103) u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2526 49),Z6761,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3489,Z7364,Z3489,Z3489⟩⟩,⟨⟨Z921,Z5162,Z921,Z921⟩,⟨Z1948,Z5644,Z1948,Z1948⟩,⟨Z2676,Z6865,Z2676,Z2676⟩,⟨Z3761,(R Z7693 u28 28),Z3761,Z3761⟩⟩,⟨⟨(R (R Z1144 u85 85) u88 88),Z5377,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2203,Z5742,Z2203,Z2203⟩,⟨(R u24 Z2856 24),(R Z6983 u28 28),(R u24 Z2856 24),(R u24 Z2856 24)⟩,⟨Z4180,Z7797,Z4180,Z4180⟩⟩⟩,⟨⟨⟨Z183,Z4576,Z183,Z183⟩,⟨(R u94 (R u93 Z1529 93) 94),(R (R Z5488 u42 42) u106 106),(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,⟨(R u45 Z2396 45),Z5857,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3094,(R Z7245 u28 28),Z3094,Z3094⟩⟩,⟨⟨(R u12 Z520 12),(R Z5094 u103 103),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1830,Z5579,Z1830,Z1830⟩,⟨(R u113 Z2558 113),Z6801,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3574,Z7496,Z3574,Z3574⟩⟩,⟨⟨Z968,Z5178,Z968,Z968⟩,⟨Z1973,Z5675,Z1973,Z1973⟩,⟨Z2749,Z6885,Z2749,Z2749⟩,⟨Z3823,(R Z7715 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u24 (R u8 Z1209 8) 24),Z5409,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2231,(R (R Z5773 u42 42) u106 106),Z2231,Z2231⟩,⟨(R (R Z2942 u89 89) u125 125),Z7003,(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩,⟨Z4318,Z7827,Z4318,Z4318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4334,(R (R Z7836 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5420,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2238,Z5784,Z2238,Z2238⟩,⟨Z2964,Z7011,Z2964,Z2964⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4596 u42 42) u106 106),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u94 (R u93 Z1534 93) 94),(R (R Z5493 u42 42) u106 106),(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z5863,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨(R Z3103 u128 128),Z7251,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z554,Z5099,Z554,Z554⟩,⟨Z1835,Z5584,Z1835,Z1835⟩,⟨(R u49 Z2578 49),(R Z6807 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3591,(R (R (R Z7521 u28 28) u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨Z985,Z5183,Z985,Z985⟩,⟨Z1984,(R (R (R Z5680 u42 42) u103 103) u106 106),Z1984,Z1984⟩,⟨Z2757,Z6892,Z2757,Z2757⟩,⟨Z3855,(R (R (R Z7726 u28 28) u64 64) u128 128),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4380,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u94 Z1346 94),Z5439,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨Z2273,Z5803,Z2273,Z2273⟩,⟨Z3009,Z7059,Z3009,Z3009⟩⟩,⟨⟨Z291,(R (R Z4651 u42 42) u106 106),Z291,Z291⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5514 u42 42) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2479 80),Z6723,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),Z7278,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5122,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1856,Z5612,Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R Z6837 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3642,(R (R Z7563 u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨Z1019,(R (R Z5320 u42 42) u106 106),Z1019,Z1019⟩,⟨(R u8 Z2040 8),Z5707,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2785,Z6914,Z2785,Z2785⟩,⟨Z3881,(R (R Z7747 u64 64) u128 128),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4487 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1396,Z5459,Z1396,Z1396⟩,⟨(R u45 Z2312 45),(R (R (R Z5821 u42 42) u103 103) u106 106),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3037,Z7131,Z3037,Z3037⟩⟩,⟨⟨(R u8 Z354 8),Z4679,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1762 u106 106),Z5539,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2515 113),Z6748,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3395,(R Z7347 u28 28),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5146,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1885 45),(R Z5630 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2665,Z6854,Z2665,Z2665⟩,⟨Z3722,Z7612,Z3722,Z3722⟩⟩,⟨⟨(R u24 Z1099 24),Z5360,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5730 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2831,Z6953,Z2831,Z2831⟩,⟨Z4156,Z7776,Z4156,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4531,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1460 u76 76),Z5477,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2358 109),(R (R Z5844 u42 42) u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3066,Z7182,Z3066,Z3066⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z5081 u42 42) u106 106),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1819,(R Z5564 u103 103),Z1819,Z1819⟩,⟨(R u49 Z2531 49),Z6771,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3498,(R (R Z7376 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z931,(R Z5167 u103 103),Z931,Z931⟩,⟨Z1957,Z5652,Z1957,Z1957⟩,⟨(R u49 Z2682 49),Z6870,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3769,(R Z7699 u28 28),Z3769,Z3769⟩⟩,⟨⟨Z1167,(R Z5392 u103 103),Z1167,Z1167⟩,⟨Z2212,Z5747,Z2212,Z2212⟩,⟨Z2878,(R Z6990 u28 28),Z2878,Z2878⟩,⟨Z4256,Z7805,Z4256,Z4256⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4343 u42 42) u106 106),(R (R Z7845 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5425,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2242,(R (R (R Z5789 u42 42) u103 103) u106 106),Z2242,Z2242⟩,⟨Z2976,Z7017,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z227 65),Z4616,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1554 29),Z5497,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2456 u64 64),Z5868,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3158,Z7258,Z3158,Z3158⟩⟩,⟨⟨(R Z562 u76 76),Z5104,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1840,Z5598,Z1840,Z1840⟩,⟨(R u49 Z2588 49),Z6812,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3614,Z7533,Z3614,Z3614⟩⟩,⟨⟨(R u24 Z990 24),Z5187,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z2000,(R (R Z5689 u42 42) u106 106),Z2000,Z2000⟩,⟨Z2770,(R (R Z6900 u64 64) u128 128),Z2770,Z2770⟩,⟨Z3861,Z7733,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4416,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1353,Z5443,Z1353,Z1353⟩,⟨(R (R Z2290 u76 76) u106 106),Z5808,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3017,(R (R Z7094 u64 64) u128 128),Z3017,Z3017⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4659 u42 42) u106 106),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5523,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2496 49),Z6729,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3318,Z7307,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z708 80),Z5129,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1860,(R Z5617 u103 103),Z1860,Z1860⟩,⟨Z2634,Z6841,Z2634,Z2634⟩,⟨Z3652,(R Z7582 u28 28),Z3652,Z3652⟩⟩,⟨⟨Z1029,Z5324,Z1029,Z1029⟩,⟨(R u8 Z2046 8),Z5716,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2796,(R Z6921 u28 28),Z2796,Z2796⟩,⟨Z3885,Z7756,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4500,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1409 u89 89) u95 95),Z5463,(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,⟨(R u109 Z2318 109),(R Z5827 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3043,Z7139,Z3043,Z3043⟩⟩,⟨⟨(R u8 Z360 8),Z4695,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1788,Z5547,Z1788,Z1788⟩,⟨(R u113 Z2519 113),Z6754,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3451,(R (R (R Z7352 u28 28) u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z883,Z5151,Z883,Z883⟩,⟨(R Z1920 u103 103),(R (R Z5636 u42 42) u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2669,Z6858,Z2669,Z2669⟩,⟨Z3738,(R (R Z7622 u64 64) u128 128),Z3738,Z3738⟩⟩,⟨⟨(R u24 Z1111 24),(R Z5365 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2128 109),(R (R Z5734 u42 42) u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2840,Z6962,Z2840,Z2840⟩,⟨(R (R Z4164 u42 42) u106 106),Z7784,(R (R Z4164 u42 42) u106 106),(R (R Z4164 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨Z139,Z4544,Z139,Z139⟩,⟨(R Z1465 u76 76),(R (R (R Z5481 u42 42) u103 103) u106 106),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2365 109),(R (R Z5848 u42 42) u106 106),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3081,Z7218,Z3081,Z3081⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5086,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1823,(R (R Z5570 u42 42) u106 106),Z1823,Z1823⟩,⟨(R u113 Z2551 113),Z6777,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3506,Z7386,Z3506,Z3506⟩⟩,⟨⟨Z936,(R Z5171 u103 103),Z936,Z936⟩,⟨Z1966,Z5658,Z1966,Z1966⟩,⟨(R (R Z2731 u85 85) u125 125),(R (R Z6877 u64 64) u128 128),(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩,⟨Z3793,(R Z7705 u28 28),Z3793,Z3793⟩⟩,⟨⟨(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R Z5400 u42 42) u106 106),(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,⟨Z2220,Z5752,Z2220,Z2220⟩,⟨(R (R Z2890 u88 88) u128 128),Z6994,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩,⟨Z4280,(R (R Z7814 u64 64) u128 128),Z4280,Z4280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4354,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1316,Z5429,Z1316,Z1316⟩,⟨Z2250,(R Z5794 u103 103),Z2250,Z2250⟩,⟨Z2994,Z7025,Z2994,Z2994⟩⟩,⟨⟨(R u8 Z250 8),(R (R (R Z4624 u42 42) u103 103) u106 106),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u29 Z1566 29),Z5501,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6521 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7265,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u12 Z580 12),Z5110,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1847,Z5602,Z1847,Z1847⟩,⟨(R u113 Z2602 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3619,(R (R Z7545 u64 64) u128 128),Z3619,Z3619⟩⟩,⟨⟨(R u24 Z996 24),Z5191,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z2031,Z5694,Z2031,Z2031⟩,⟨Z2774,(R Z6906 u28 28),Z2774,Z2774⟩,⟨Z3873,Z7739,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4436,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1380,Z5449,Z1380,Z1380⟩,⟨(R (R Z2294 u76 76) u106 106),Z5812,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3028,(R Z7119 u28 28),Z3028,Z3028⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4664 u42 42) u106 106),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1736 u42 42),Z5531,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2507 113),Z6738,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3327,Z7322,Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z5135,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨Z1864,Z5622,Z1864,Z1864⟩,⟨Z2651,Z6845,Z2651,Z2651⟩,⟨Z3677,Z7590,Z3677,Z3677⟩⟩,⟨⟨(R Z1036 u88 88),Z5335,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2051,Z5720,Z2051,Z2051⟩,⟨Z2809,Z6925,Z2809,Z2809⟩,⟨Z4130,(R (R Z7765 u64 64) u128 128),Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4515,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1441,Z5468,Z1441,Z1441⟩,⟨Z2329,(R Z5833 u103 103),Z2329,Z2329⟩,⟨Z3048,Z7147,Z3048,Z3048⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4716,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1800,Z5554,Z1800,Z1800⟩,⟨(R u49 Z2523 49),Z6758,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3456,Z7360,Z3456,Z3456⟩⟩,⟨⟨Z907,Z5159,Z907,Z907⟩,⟨Z1940,Z5641,Z1940,Z1940⟩,⟨Z2673,(R (R Z6862 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3758,(R Z7689 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u94 Z1139 94),Z5369,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2197,Z5739,Z2197,Z2197⟩,⟨(R u24 Z2847 24),Z6966,(R u24 Z2847 24),(R u24 Z2847 24)⟩,⟨Z4175,(R (R Z7793 u64 64) u128 128),Z4175,Z4175⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R Z4562 u42 42) u106 106),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R (R u29 Z1483 29) u30 30),(R Z5485 u103 103),(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,⟨(R u45 Z2385 45),Z5854,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3088,(R Z7239 u28 28),Z3088,Z3088⟩⟩,⟨⟨Z512,Z5091,Z512,Z512⟩,⟨Z1827,Z5576,Z1827,Z1827⟩,⟨(R u113 Z2555 113),Z6796,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3564,(R (R Z7397 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨Z959,(R (R Z5175 u42 42) u106 106),Z959,Z959⟩,⟨Z1970,(R (R Z5665 u42 42) u106 106),Z1970,Z1970⟩,⟨Z2743,(R (R Z6882 u64 64) u128 128),Z2743,Z2743⟩,⟨Z3813,(R (R (R Z7711 u28 28) u64 64) u128 128),Z3813,Z3813⟩⟩,⟨⟨(R u24 (R u8 Z1204 8) 24),Z5404,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2225,(R (R Z5770 u42 42) u106 106),Z2225,Z2225⟩,⟨(R u113 Z2921 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4308,Z7821,Z4308,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4360,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1330 u28 28) u30 30),Z5434,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u12 Z2260 12),(R (R Z5798 u42 42) u106 106),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2998 u106 106),Z7037,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4640 u103 103),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u94 (R u80 Z1644 80) 94),Z5506,(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,⟨(R u80 Z2470 80),Z6715,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3232 u64 64),Z7272,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5118,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1852,Z5607,Z1852,Z1852⟩,⟨(R u113 Z2612 113),(R Z6832 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3635,Z7550,Z3635,Z3635⟩⟩,⟨⟨Z1005,Z5316,Z1005,Z1005⟩,⟨Z2035,Z5700,Z2035,Z2035⟩,⟨Z2781,Z6910,Z2781,Z2781⟩,⟨Z3877,Z7743,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4451,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1384 u28 28),Z5455,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2300 45),(R (R (R Z5817 u42 42) u103 103) u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3032,(R Z7126 u28 28),Z3032,Z3032⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4669 u42 42) u106 106),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1754,(R (R Z5535 u42 42) u106 106),Z1754,Z1754⟩,⟨(R u113 Z2511 113),Z6742,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3335,(R Z7343 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z5139,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨Z1868,(R Z5626 u103 103),Z1868,Z1868⟩,⟨Z2659,Z6849,Z2659,Z2659⟩,⟨Z3684,Z7598,Z3684,Z3684⟩⟩,⟨⟨(R Z1041 u88 88),(R (R Z5345 u42 42) u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2073,(R Z5726 u103 103),Z2073,Z2073⟩,⟨Z2818,Z6946,Z2818,Z2818⟩,⟨Z4140,Z7772,Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4525 u42 42) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1448,(R Z5473 u103 103),Z1448,Z1448⟩,⟨(R u45 Z2337 45),(R (R Z5839 u42 42) u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3052,(R (R Z7162 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z441 65),Z4731,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1814 u103 103),(R Z5560 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2527 49),Z6762,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3491,(R (R Z7369 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z922,Z5163,Z922,Z922⟩,⟨Z1951,Z5645,Z1951,Z1951⟩,⟨Z2677,Z6866,Z2677,Z2677⟩,⟨Z3762,(R Z7695 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z1148,(R Z5382 u103 103),Z1148,Z1148⟩,⟨Z2205,Z5743,Z2205,Z2205⟩,⟨(R u24 Z2859 24),(R Z6984 u28 28),(R u24 Z2859 24),(R u24 Z2859 24)⟩,⟨Z4183,Z7800,Z4183,Z4183⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4583,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u94 (R u93 Z1530 93) 94),(R (R Z5489 u42 42) u106 106),(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,⟨(R u109 Z2409 109),Z5858,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3098,(R (R (R Z7247 u28 28) u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u12 Z521 12),(R (R Z5095 u42 42) u106 106),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1831,Z5580,Z1831,Z1831⟩,⟨Z2574,Z6802,Z2574,Z2574⟩,⟨Z3575,(R (R Z7500 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z969,Z5179,Z969,Z969⟩,⟨Z1974,Z5676,Z1974,Z1974⟩,⟨Z2750,Z6887,Z2750,Z2750⟩,⟨Z3824,(R Z7716 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u24 (R u8 Z1211 8) 24),Z5410,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2232,Z5774,Z2232,Z2232⟩,⟨Z2946,Z7004,Z2946,Z2946⟩,⟨Z4320,(R (R Z7829 u64 64) u128 128),Z4320,Z4320⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25674 ok25674)
