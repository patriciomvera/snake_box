import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s31292 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 57349) (lf 57349)) (node (lf 125906229502117) (lf 7527082315773431414812) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 139652204838996) (lf 8523341871) (lf 8523341871)) (node (lf 6912794663) (lf 828740402130911246) (lf 6912794663) (lf 6912794663))) (node (node (lf 900799099506311300) (lf 13087408144) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745468587) (lf 139648580960286) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472097464460) (lf 10403102742) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13503584177088541540398) (lf 129752439291926) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 6420178585566483398790) (lf 116553870237760) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11215908652483279650832) (lf 918828887084367916) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 9076798002144061571222) (lf 127553751547974) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980596) (lf 135252279214136) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5972877333) (lf 6198817656675055681552) (lf 5972877333) (lf 5972877333)) (node (lf 7010591510958326464662) (lf 138550545711156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353181) (lf 1071931485487415304) (lf 16980353181) (lf 16980353181)) (lf 3293443))) (node (node (node (lf 1089541) (lf 3440987) (lf 1089541) (lf 1089541)) (node (lf 100616656707719) (lf 8265096193911231774748) (lf 100616656707719) (lf 100616656707719)) (node (lf 680003) (lf 1130481580922486792) (lf 680003) (lf 680003)) (node (lf 132506789404873) (lf 738671707447132180) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 24740957921293) (lf 13087506460) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812884133) (lf 9297942731852075089960) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192721) (lf 137999715713060) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718383) (lf 8707610890496253411364) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675923) (lf 1080973874818842696) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 131952938975276) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509769) (lf 630578719991365640) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805189939383) (lf 15570108486) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1286299) (lf 9371702673355143708688) (lf 1286299) (lf 1286299)) (node (lf 101717040857256) (lf 139650191573046) (lf 101717040857256) (lf 101717040857256)) (node (lf 1826975) (lf 6051207673089068548108) (lf 1826975) (lf 1826975)) (lf 3375385))) (node (node (node (lf 2617319431) (lf 3277173) (lf 2617319431) (lf 2617319431)) (node (lf 3825541159) (lf 6420241643651337650206) (lf 3825541159) (lf 3825541159)) (node (lf 57730333810761) (lf 747682759690207244) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943819) (lf 9932767252) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049477) (lf 900827139132686376) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218744414351) (lf 1080956277062369320) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672078421) (lf 1130538757541249062) (lf 64327672078421) (lf 64327672078421)) (node (lf 7584161873) (lf 1044925280483328036) (lf 7584161873) (lf 7584161873))) (node (node (lf 117108525670547) (lf 14362632278) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702859460757) (lf 1144009971319963694) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056413) (lf 675614715594063880) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 135255768875116) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10551960982613777399822) (lf 900799095143661584) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056383) (lf 1144030862041055296) (lf 2056383) (lf 2056383)) (node (lf 1990885) (lf 8560117989505461846028) (lf 1990885) (lf 1990885)) (lf 3195173))) (node (node (node (lf 1140924423) (lf 3244417) (lf 1140924423) (lf 1140924423)) (node (lf 101716168335525) (lf 1080950779504230430) (lf 101716168335525) (lf 101716168335525)) (node (lf 15772262603) (lf 1130531059349127182) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823917) (lf 91269531746326) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 87420906365067) (lf 900827139535339566) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362461225) (lf 8855446054063609479208) (lf 4362461225) (lf 4362461225)) (node (lf 65426915254343) (lf 1269840) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 135251071254566) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650327059) (lf 1144046259834699888) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407757334) (lf 954862082686713908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321693) (lf 828737102924939272) (lf 6510321693) (lf 6510321693)) (lf 8523849841)) (node (node (lf 319523) (lf 7895918118056491204636) (lf 319523) (lf 319523)) (node (lf 12685058221) (lf 123158724870216) (lf 12685058221) (lf 12685058221)) (node (lf 7315693605) (lf 1107962482066587660) (lf 7315693605) (lf 7315693605)) (lf 3408183)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 918820090991345692) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325175) (lf 9298239994716249522262) (lf 17114325175) (lf 17114325175)) (node (lf 16577847527) (lf 9530032142) (lf 16577847527) (lf 16577847527))) (node (node (lf 900812294115631236) (lf 774704902311346204) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 15772016811) (lf 7379472340983537303592) (lf 15772016811) (lf 15772016811)) (node (lf 14899822734) (lf 85222218137622) (lf 14899822734) (lf 14899822734)) (node (lf 140203907735783) (lf 1044917583902015510) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1140973577) (lf 548928) (lf 1140973577) (lf 1140973577)) (node (lf 1466419) (lf 1080958476085624876) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 138005219033158) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 972878680488017976) (lf 2023543) (lf 2023543))) (node (node (lf 3825377289) (lf 711647910256951312) (lf 3825377289) (lf 3825377289)) (node (lf 9076653869361651826838) (lf 12214337590) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338079) (lf 1107960283043332104) (lf 6510338079) (lf 6510338079)) (lf 3178761))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 9371909845535072895004) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504451858498) (lf 1130494775062216712) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 132506789388457) (lf 91269397528596) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 80999653353768227677749252) (lf 900806791725080606) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 7527082322370501181480) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461164236816) (lf 1071946881670430756) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856913489) (lf 7969822192339821985828) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161191059) (lf 1135017070347386952) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 98967723868206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159866687688) (lf 6789041405042750504968) (lf 123159866687688) (lf 123159866687688)) (node (lf 1112522164304265398) (lf 16509747270) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1286173) (lf 7379472327789397770256) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 1144024264971190336) (lf 516157) (lf 516157)) (node (lf 6510288977) (lf 7969669056758351577100) (lf 6510288977) (lf 6510288977)) (lf 3375389))) (node (node (node (lf 4764852231) (lf 3449251) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999399) (lf 95668115193886) (lf 57728185999399) (lf 57728185999399)) (node (lf 12101460473106039095304) (lf 85221547048972) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 68726792478797) (lf 1044916484390387732) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 6346382602072256233604) (lf 13087604776) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131404458746023) (lf 7896107275837910876200) (lf 131404458746023) (lf 131404458746023)) (node (lf 12544308436063486623764) (lf 138001057890360) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132507124990184) (lf 8707836070477622345764) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117110136348821) (lf 1080987068958376032) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 8265105211006091182126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056415) (lf 6125057697579801018376) (lf 2056415) (lf 2056415)) (node (lf 1139548161054703804) (lf 135247849717830) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12819095695) (lf 1143993478645547024) (lf 12819095695) (lf 12819095695)) (node (lf 2056363) (lf 1144031961552699456) (lf 2056363) (lf 2056363)) (node (lf 1990887) (lf 9395814412) (lf 1990887) (lf 1990887)) (lf 3162407))) (node (node (node (lf 2751602697) (lf 783715955024183312) (lf 2751602697) (lf 2751602697)) (node (lf 128105521160359) (lf 109961766567966) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 828743703551475732) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 9076545764274534137878) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96216999387271) (lf 13087653934) (lf 96216999387271) (lf 96216999387271)) (node (lf 7583834159) (lf 138549740404776) (lf 7583834159) (lf 7583834159)) (node (lf 65426780905495) (lf 16846094424) (lf 65426780905495) (lf 65426780905495)) (node (lf 64329148440629) (lf 1044926379995037734) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 118209782145171) (lf 16913031292) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 1144013269854847028) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389369933) (lf 8707691939896383438856) (lf 8389369933) (lf 8389369933)) (lf 8523751489)) (node (node (lf 1400995) (lf 6420223628153316507676) (lf 1400995) (lf 1400995)) (node (lf 16980091053) (lf 8265096220299510841420) (lf 16980091053) (lf 16980091053)) (node (lf 15638241445) (lf 6789068429939049660430) (lf 15638241445) (lf 15638241445)) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 10469507100) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1144019320927797406) (lf 9372081014206750490710) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1908841) (lf 78070694854670) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 900805692213190684) (lf 11476770955) (lf 11476770955)) (node (lf 3020201997) (lf 94569274638376) (lf 3020201997) (lf 3020201997)) (node (lf 130856783528078) (lf 1130533258909286422) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203907735727) (lf 8781623039076013375510) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5435957261) (lf 139648916504640) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 109962706092076) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 1130534363923857512) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975031351) (lf 1098979471933440056) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1261038683465875464) (lf 6346436645261274316816) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 3825655861) (lf 116560447045686) (lf 3825655861) (lf 3825655861)) (node (lf 15101321431) (lf 639588118269378572) (lf 15101321431) (lf 15101321431)) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3178857) (lf 10000343173) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 139648446742556) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504384708614) (lf 137997836664840) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1080992019110461608) (lf 828743699994705940) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 95118293049483) (lf 1080950779504255006) (lf 95118293049483) (lf 95118293049483)) (node (lf 1433647) (lf 7379517376979811090472) (lf 1433647) (lf 1433647)) (node (lf 16309199059) (lf 16845684774) (lf 16309199059) (lf 16309199059)) (node (lf 7584194665) (lf 9076626836764408348708) (lf 7584194665) (lf 7584194665))) (node (node (lf 7748434236364146507923) (lf 13691805772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 9371765740242601426990) (lf 134702322573477) (lf 134702322573477)) (node (lf 761931) (lf 6789068426640514777096) (lf 761931) (lf 761931)) (node (lf 1040507) (lf 15972810832) (lf 1040507) (lf 1040507))) (node (node (lf 10478164998020038606868) (lf 7379481334988652527632) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564861) (lf 13690830912) (lf 1564861) (lf 1564861)) (node (lf 123709958095064) (lf 738667309400621068) (lf 123709958095064) (lf 123709958095064)) (lf 3490077))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (node (lf 7046766629) (lf 7527091324072197799966) (lf 7046766629) (lf 7046766629)) (node (lf 128107668906121) (lf 747682759824424974) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 6125057705276382412822) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046286980775231620) (lf 94568939257900) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071952929991475342) (lf 9298059825442386935848) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705007239381) (lf 1044936279022436408) (lf 134705007239381) (lf 134705007239381)) (node (lf 16175169768) (lf 828753596270444582) (lf 16175169768) (lf 16175169768))) (node (node (lf 954862087519248530) (lf 1135030264486920288) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1499191) (lf 123156980039726) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 8707601867903835865096) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 1062977062656868432) (lf 2089087) (lf 2089087))) (node (node (lf 15100797073) (lf 112159850332176) (lf 15100797073) (lf 15100797073)) (node (lf 4362575917) (lf 16107044928) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 129751768203276) (lf 1925315) (lf 1925315)) (lf 3326247))) (node (node (node (lf 92918464454791) (lf 900827137522073616) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447385737) (lf 8265105202209998159902) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 85222083919892) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167084) (lf 7969822184643240591382) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745239183) (lf 12080930868) (lf 11745239183) (lf 11745239183)) (node (lf 7583670313) (lf 8264925065921484406828) (lf 7583670313) (lf 7583670313)) (node (lf 103367511432038939215052822) (lf 16846258284) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664576213) (lf 8707836071577133973542) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782145159) (lf 1144052852273938499) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669479) (lf 112162266251316) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305037) (lf 9127460872) (lf 15101305037) (lf 15101305037)) (lf 8389402689)) (node (node (lf 88255274378863047984037892) (lf 7822176177757792567324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592311) (lf 131955086458956) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 675618014800035854) (lf 1892455) (lf 1892455)) (lf 3162439)))) (node (node (node (node (lf 1335435) (lf 3473751) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 7822338307344378200092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 532541) (lf 138554572243056) (lf 532541) (lf 532541)) (node (lf 108807456308923179341512744) (lf 7969669061156398088212) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624500363) (lf 954848888547205148) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 7822203205952626606120) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 747687708499165220) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943791) (lf 91270471270436) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956873) (lf 954873085252239432) (lf 9731956873) (lf 9731956873)) (node (lf 16308920467) (lf 9371900847131911159852) (lf 16308920467) (lf 16308920467)) (node (lf 5973385289) (lf 6051162634893771505672) (lf 5973385289) (lf 5973385289)) (node (lf 135805995245751) (lf 9076770962947600744504) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1261056277933621256) (lf 7527028265980833103888) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 3825639465) (lf 9371909859828724056118) (lf 3825639465) (lf 3825639465)) (node (lf 1827031) (lf 666609715362562060) (lf 1827031) (lf 1827031)) (lf 3211535))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 2751782949) (lf 756691603112132638) (lf 2751782949) (lf 2751782949)) (node (lf 44535120453641) (lf 1130534357481406472) (lf 44535120453641) (lf 44535120453641)) (node (lf 7181262891) (lf 8707691946493453205524) (lf 7181262891) (lf 7181262891))) (node (node (lf 112709673787525) (lf 1134993975838007326) (lf 112709673787525) (lf 112709673787525)) (node (lf 3154436111) (lf 918826688061112360) (lf 3154436111) (lf 3154436111)) (node (lf 16309182611) (lf 1044926383417786406) (lf 16309182611) (lf 16309182611)) (node (lf 925805) (lf 127554355527716) (lf 925805) (lf 925805))) (node (node (lf 5704491029) (lf 1135023662652096579) (lf 5704491029) (lf 5704491029)) (node (lf 101716973625493) (lf 963865983540789294) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608356753915930) (lf 8707529810309797806088) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 129756868477016) (lf 2056427) (lf 2056427))) (node (node (lf 1302559) (lf 7822230214356251344912) (lf 1302559) (lf 1302559)) (node (lf 2056381) (lf 1008922871206674496) (lf 2056381) (lf 2056381)) (node (lf 843811) (lf 8560036924712169029644) (lf 843811) (lf 843811)) (lf 3440927))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 3825541129) (lf 918821190502973470) (lf 3825541129) (lf 3825541129)) (node (lf 127557845983368) (lf 16845488142) (lf 127557845983368) (lf 127557845983368)) (node (lf 139104127639757) (lf 7969732112650693017622) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81604190059559036492267526) (lf 11543273516) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3154485289) (lf 9371864816135868874792) (lf 3154485289) (lf 3154485289)) (node (lf 990910679573217428) (lf 1130534360702631992) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16577896691) (lf 11140644902) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080563219) (lf 16107724912) (lf 2080563219) (lf 2080563219)) (node (lf 65424633159703) (lf 819754092523339828) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 747672310303211528) (lf 1810525) (lf 1810525)) (lf 1148555360443678910)) (node (node (lf 15033680028) (lf 131951059927056) (lf 15033680028) (lf 15033680028)) (node (lf 4094074909) (lf 1144052852273938496) (lf 4094074909) (lf 4094074909)) (node (lf 8929278100447367282850) (lf 1062926485121712140) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195187))) (node (node (node (lf 110510650499205) (lf 1080943082922860560) (lf 110510650499205) (lf 110510650499205)) (node (lf 1044928033423917192) (lf 131951999451166) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124504285601153036) (lf 738675561106538518) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298240007367613317292) (lf 9076626829067826954262) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 96217938911367) (lf 12214362166) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362412049) (lf 8264952087519248678956) (lf 4362412049) (lf 4362412049)) (node (lf 135804250415255) (lf 16846323828) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461493) (lf 127555697705016) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963870385950048390) (lf 6715317483540607893520) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135801968418967) (lf 9371909858729212428340) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980353237) (lf 130851011411976) (lf 16980353237) (lf 16980353237)) (lf 3187075)) (node (node (lf 95119098552453) (lf 9297933718055750565916) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309039) (lf 123159530176596) (lf 4228309039) (lf 4228309039)) (node (lf 7449927751) (lf 738668408912248846) (lf 7449927751) (lf 7449927751)) (lf 3342663))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 98966515908636) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341855) (lf 8855446079352376918102) (lf 8523341855) (lf 8523341855)) (node (lf 16040927463) (lf 7969822180245194080270) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379454313395251101828) (lf 1134986279256612880) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234443) (lf 9372080983420424912926) (lf 11611234443) (lf 11611234443)) (node (lf 129757137707148) (lf 16845553686) (lf 129757137707148) (lf 129757137707148)) (node (lf 140203907735787) (lf 135249997512726) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1187857) (lf 131952334995520) (lf 1187857) (lf 1187857)) (node (lf 11216124825265393434640) (lf 954857684640202796) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1108004270019068054) (lf 138004279394374) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1135041812513849524) (lf 101160439038008) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 3825393673) (lf 6346391609265000529936) (lf 3825393673) (lf 3825393673)) (node (lf 9076653869361651925158) (lf 139650057355316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 1107960283043250184) (lf 1826911) (lf 1826911)) (lf 3326211))) (node (node (node (lf 872488965) (lf 3539291) (lf 872488965) (lf 872488965)) (node (lf 127005875314855) (lf 8855392004271011168284) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663171) (lf 1130485978969063432) (lf 1663171) (lf 1663171)) (node (lf 132506789404841) (lf 8560027921910960783380) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42333143965709) (lf 1134992876326379548) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739076749) (lf 6715425583125804515368) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716465226405969936) (lf 1044925280483049499) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9372026984762366017710) (lf 9076545771971115532324) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 82814444134824463330082835) (lf 13423108168) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64325255864357) (lf 138550008840236) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709622493385) (lf 5534662808028219293704) (lf 123709622493385) (lf 123709622493385)) (node (lf 1144050111280365782) (lf 15838576710) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1302683) (lf 6420241635954756255760) (lf 1302683) (lf 1302683)) (node (lf 12416630964) (lf 918844280247222336) (lf 12416630964) (lf 12416630964)) (node (lf 17114587295) (lf 6789077436038792790028) (lf 17114587295) (lf 17114587295)) (lf 3408153))) (node (node (node (lf 4764803079) (lf 3162487) (lf 4764803079) (lf 4764803079)) (node (lf 2751782921) (lf 774706001621647390) (lf 2751782921) (lf 2751782921)) (node (lf 48933703852041) (lf 10403020812) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943787) (lf 127553281785876) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479093893) (lf 918841537642201128) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384971431) (lf 11274813480) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262711230546) (lf 12349300792) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 925777) (lf 1062939679261245476) (lf 925777) (lf 925777))) (node (node (lf 117110136283283) (lf 14362001475) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322458773) (lf 109962840309806) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810587) (lf 675614716265152520) (lf 1810587) (lf 1810587)) (node (lf 139104664527069) (lf 118753162035270) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10671546511) (lf 1008885487811166224) (lf 10671546511) (lf 10671546511)) (node (lf 1466539) (lf 1080981565829988416) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 8707691942095406694412) (lf 1876163) (lf 1876163)) (lf 3227941))) (node (node (node (lf 4899020807) (lf 702640711203520528) (lf 4899020807) (lf 4899020807)) (node (lf 92919941079177) (lf 10603724830) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980235) (lf 1071941932995690510) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091597) (lf 747680006213517334) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 96216999387275) (lf 1080959579020197934) (lf 96216999387275) (lf 96216999387275)) (node (lf 3154452497) (lf 123156577386536) (lf 3154452497) (lf 3154452497)) (node (lf 48934106488855) (lf 2056272) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 1044926379994955814) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447049751) (lf 16912449571) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957927) (lf 963869282075672628) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820749) (lf 828737103596027912) (lf 6241820749) (lf 6241820749)) (lf 8523849825)) (node (node (lf 417827) (lf 86871887822876) (lf 417827) (lf 417827)) (node (lf 12685058205) (lf 131954818023496) (lf 12685058205) (lf 12685058205)) (node (lf 7852564517) (lf 8707836057283482812428) (lf 7852564517) (lf 7852564517)) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 954848888547180572) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819226783) (lf 9372026971011221946454) (lf 12819226783) (lf 12819226783)) (node (lf 16040911015) (lf 9530114062) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739467) (lf 810737553593761820) (lf 1006739467) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 7527046293573482151976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15973564558) (lf 137998776270870) (lf 15973564558) (lf 15973564558)) (node (lf 16175194343) (lf 1062931982679932950) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957263) (lf 1597504) (lf 5435957263) (lf 5435957263)) (node (lf 3691421747) (lf 11543248940) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 127553751547984) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975260759) (lf 1044936275599687736) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5972860937) (lf 7379409277394614468624) (lf 5972860937) (lf 5972860937)) (node (lf 9076653868811560468630) (lf 1144014369366474806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523604055) (lf 5460875833932270125068) (lf 8523604055) (lf 8523604055)) (lf 3211529))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 127005338427527) (lf 123155772080156) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027664485213765386246) (lf 1130504670667014152) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108474212521) (lf 747678907372978196) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 81000834017446539126980612) (lf 900827138461597726) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062952877763674252) (lf 7822230227550390878248) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728595) (lf 1107975678689460260) (lf 1728595) (lf 1728595)) (node (lf 7584211049) (lf 8560118002699601379364) (lf 7584211049) (lf 7584211049))) (node (node (lf 12013723795) (lf 1144024264971190339) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 819750793988456494) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159866671304) (lf 78074452492296) (lf 123159866671304) (lf 123159866671304)) (node (lf 1144050110474928310) (lf 14496235600) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 33537050976269) (lf 8855211853688846254096) (lf 33537050976269) (lf 33537050976269)) (node (lf 516147) (lf 954875276826345536) (lf 516147) (lf 516147)) (node (lf 12986944728738600517712) (lf 8559964867118130970636) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391773))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (node (lf 57727112241161) (lf 810734798640676894) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532535098123534344) (lf 972854493581082636) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 68727060930637) (lf 1062930883168305172) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7526974222789667537028) (lf 1135014319756378152) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384938639) (lf 8265042157312772997160) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262711230484) (lf 101165472284728) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 132507124990184) (lf 9076770951952484466724) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117110136283269) (lf 15033720928) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002839869819446395028) (lf 8855401021365870575662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826971) (lf 6789140484234552836104) (lf 1826971) (lf 1826971)) (node (lf 1139548161054572732) (lf 1044953867785797702) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8191210140077751713934) (lf 7527172381168909221904) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150015983770) (lf 1080987063388209216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892547) (lf 9395896332) (lf 1892547) (lf 1892547)) (lf 3211559))) (node (node (node (lf 4899086345) (lf 89619861864464) (lf 4899086345) (lf 4899086345)) (node (lf 128104447402121) (lf 7896125284738862252062) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388921869) (lf 10403086356) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127590573) (lf 101165136543766) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731956871) (lf 819754099167117364) (lf 9731956871) (lf 9731956871)) (node (lf 7583686673) (lf 139649252048936) (lf 7583686673) (lf 7583686673)) (node (lf 103366625961301253300994070) (lf 15570526312) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329169461) (lf 1062940778772955174) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985488007) (lf 17046986878) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015777091735) (lf 7822320306140008218676) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241755165) (lf 8781478916191355863048) (lf 6241755165) (lf 6241755165)) (lf 8523620417)) (node (node (lf 1466531) (lf 6641584557038233780252) (lf 1466531) (lf 1466531)) (node (lf 16980091037) (lf 116561923440716) (lf 16980091037) (lf 16980091037)) (node (lf 16443613413) (lf 81373390077966) (lf 16443613413) (lf 16443613413)) (lf 3506491)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 1144000075715313692) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592313) (lf 131956428636256) (lf 4362592313) (lf 4362592313)) (node (lf 62129453998121) (lf 1044913185855504398) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624254603) (lf 900805692213452828) (lf 13624254603) (lf 13624254603)) (node (lf 7315234853) (lf 9297933724652820332584) (lf 7315234853) (lf 7315234853)) (node (lf 53331750395977) (lf 1071941933532561430) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194287) (lf 8707908120375079010326) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957257) (lf 139651063988288) (lf 5435957257) (lf 5435957257)) (node (lf 16308936883) (lf 7896125292435443646508) (lf 16308936883) (lf 16308936883)) (node (lf 6510288983) (lf 1130538761970434152) (lf 6510288983) (lf 6510288983)) (node (lf 13798700558169410289718) (lf 1107986671322398776) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1261056275651919880) (lf 6420223621556246741008) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4362543159) (lf 8265105215404137693238) (lf 4362543159) (lf 4362543159)) (node (lf 1843423) (lf 8559928838321111941132) (lf 1843423) (lf 1843423)) (lf 3178765))) (node (node (node (lf 11074084997) (lf 3211625) (lf 11074084997) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 9372080982320913285148) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 85221278613512) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 828743700665794580) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112710479093899) (lf 10940039198) (lf 112710479093899) (lf 112710479093899)) (node (lf 3154468903) (lf 8855256902879259574312) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 91269867552806) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695761) (lf 11006427172) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 1080980466318344259) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 900815587818078254) (lf 134702322573461) (lf 134702322573461)) (node (lf 778323) (lf 81372987424776) (lf 778323) (lf 778323)) (node (lf 2072827) (lf 16375513168) (lf 2072827) (lf 2072827))) (node (node (lf 10478164998020038606860) (lf 8264925050528321617936) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548467) (lf 1135019264605519936) (lf 1548467) (lf 1548467)) (node (lf 843877) (lf 7969732107153134878732) (lf 843877) (lf 843877)) (lf 3522845))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 8264961087021922041886) (lf 31338833158153) (lf 31338833158153)) (node (lf 15571026121) (lf 1130494775464869902) (lf 15571026121) (lf 15571026121)) (node (lf 139104396091627) (lf 6789140491931134230550) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7527046286980976582788) (lf 954857684640227372) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1071961176664260750) (lf 9371846801737359360040) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510599237781) (lf 1130531062167699512) (lf 121510599237781) (lf 121510599237781)) (node (lf 1990771) (lf 8560118003799113007142) (lf 1990771) (lf 1990771))) (node (node (lf 954862087049461892) (lf 1144037463741677664) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772698647) (lf 131953073193006) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056395) (lf 6789149491433807593480) (lf 2056395) (lf 2056395)) (node (lf 8523800687) (lf 1099005860212703312) (lf 8523800687) (lf 8523800687))) (node (node (lf 15100780689) (lf 116557896908816) (lf 15100780689) (lf 15100780689)) (node (lf 4362575901) (lf 1135039055815114816) (lf 4362575901) (lf 4362575901)) (node (lf 1925283) (lf 134149814779916) (lf 1925283) (lf 1925283)) (lf 3178801))) (node (node (node (lf 110510650499207) (lf 954842291477438480) (lf 110510650499207) (lf 110510650499207)) (node (lf 128105521160329) (lf 8855401012569777553438) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124504285802504266) (lf 972858891627593748) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 8855504637150434525356) (lf 8707691947592964833302) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 96217938911371) (lf 100066497396790) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362444817) (lf 9297942734051098345516) (lf 4362444817) (lf 4362444817)) (node (lf 135804250415315) (lf 15973179502) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664576181) (lf 12348604472) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 819742003734659206) (lf 1144052856904466556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669463) (lf 9298077846437966217268) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980386013) (lf 118756383326216) (lf 16980386013) (lf 16980386013)) (lf 7584096321)) (node (node (lf 88255274414891845003001860) (lf 92369446043676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592303) (lf 138552156323916) (lf 4362592303) (lf 4362592303)) (node (lf 7449944167) (lf 6125057700878335901710) (lf 7449944167) (lf 7449944167)) (lf 3211591)))) (node (node (node (node (lf 1597579) (lf 3539287) (lf 1597579) (lf 1597579)) (node (lf 100617059377319) (lf 112160655638556) (lf 100617059377319) (lf 100617059377319)) (node (lf 532537) (lf 139654083887216) (lf 532537) (lf 532537)) (node (lf 13282128667113555558440) (lf 8707538824106122330132) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7453250302387237781643) (lf 1080949679992627228) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 8264925063722461151272) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395921) (lf 828752501791981604) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718439) (lf 747687702794911780) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731940489) (lf 963880277192015907) (lf 9731940489) (lf 9731940489)) (node (lf 8929043885775664726162) (lf 8855401020266358947884) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288969) (lf 6789032397843495747592) (lf 6510288969) (lf 6510288969)) (node (lf 140204310323415) (lf 9003074058645175894072) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 237595) (lf 8264898028930557345808) (lf 237595) (lf 237595)) (node (lf 4362543145) (lf 123157516910646) (lf 4362543145) (lf 4362543145)) (node (lf 17114587351) (lf 666609716033650700) (lf 17114587351) (lf 17114587351)) (lf 3244303))) (node (node (node (lf 738671712145571973) (lf 3244399) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 31338833174565) (lf 7379454321087469649950) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745223) (lf 1130537656016338952) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 8781478922788425629716) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293082253) (lf 1144001175226966046) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 954855485616947240) (lf 7449468967) (lf 7449468967)) (node (lf 8929188018558074372242) (lf 1130531060959739942) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584194641) (lf 129753378816036) (lf 7584194641) (lf 7584194641))) (node (node (lf 5704687637) (lf 1144030862041055299) (lf 5704687637) (lf 5704687637)) (node (lf 134702591025317) (lf 1008901980485582894) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827037) (lf 6124994647185017716744) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 129757942218856) (lf 2072701) (lf 2072701))) (node (node (lf 10551816850382935736334) (lf 98965710602256) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564851) (lf 1080980466318344256) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 101164465455116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490079))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (node (lf 7046897705) (lf 954849988058808350) (lf 7046897705) (lf 7046897705)) (node (lf 127557845983368) (lf 137998239318030) (lf 127557845983368) (lf 127557845983368)) (node (lf 139104127639725) (lf 8560027923010472411158) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961376916589078724614) (lf 1135014320024813612) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 4362461229) (lf 116559507521576) (lf 4362461229) (lf 4362461229)) (node (lf 9003002018649834406036) (lf 1130538758749208632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662547) (lf 11140726822) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691241495) (lf 1135039055815114819) (lf 3691241495) (lf 3691241495)) (node (lf 93694038668630720082395158) (lf 100067638165556) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321749) (lf 8560036922513145774088) (lf 6510321749) (lf 6510321749)) (lf 1148555360443547838)) (node (node (lf 15033680016) (lf 138548129792016) (lf 15033680016) (lf 15033680016)) (node (lf 4094009373) (lf 112163608428616) (lf 4094009373) (lf 4094009373)) (node (lf 7315726437) (lf 1044912086343876620) (lf 7315726437) (lf 7315726437)) (lf 3391797))) (node (node (node (lf 110512261111941) (lf 1080971122617221136) (lf 110512261111941) (lf 110512261111941)) (node (lf 1044936279962468488) (lf 9298239963929923944478) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 129757137707210) (lf 1130494776001740822) (lf 129757137707210) (lf 129757137707210)) (node (lf 1957999) (lf 10066903062) (lf 1957999) (lf 1957999))) (node (node (lf 10671480967) (lf 13087719478) (lf 10671480967) (lf 10671480967)) (node (lf 7583834153) (lf 98967589650476) (lf 7583834153) (lf 7583834153)) (node (lf 135804116164759) (lf 16846340214) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664330421) (lf 129754720993336) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 963870386419851398) (lf 7379400270195359711248) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015642742935) (lf 123157382692916) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803997) (lf 134149546344456) (lf 14832803997) (lf 14832803997)) (lf 3195139)) (node (node (lf 125905692598437) (lf 95667980976156) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309023) (lf 131955623329876) (lf 4228309023) (lf 4228309023)) (node (lf 7449927719) (lf 7969732108252646506510) (lf 7449927719) (lf 7449927719)) (lf 3375433))))) (node (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (node (lf 6641602578041397330052) (lf 100066027552796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292335) (lf 123159664394326) (lf 12819292335) (lf 12819292335)) (node (lf 16577798375) (lf 9002839848374808018958) (lf 16577798375) (lf 16577798375))) (node (node (lf 900812293645844612) (lf 1135014318145765392) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15772000427) (lf 6420241649148895789096) (lf 15772000427) (lf 15772000427)) (node (lf 16040681615) (lf 85222218055702) (lf 16040681615) (lf 16040681615)) (node (lf 16175194347) (lf 82468741365782) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973581) (lf 131954482479168) (lf 1140973581) (lf 1140973581)) (node (lf 11216124835161132302352) (lf 963864884029161516) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 1108007568621101206) (lf 138004682096710) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1103514964915290292) (lf 972878680487936056) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5972877321) (lf 6420178585559972954128) (lf 5972877321) (lf 5972877321)) (node (lf 9076653869361651925142) (lf 963870381587300406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338135) (lf 972852292208951304) (lf 6510338135) (lf 6510338135)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 127004935774343) (lf 116558702215196) (lf 127004935774343) (lf 127004935774343)) (node (lf 1728707) (lf 738675560167014408) (lf 1728707) (lf 1728707)) (node (lf 128108608430249) (lf 8707601874500905631764) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 42334217707533) (lf 1144000075715338268) (lf 42334217707533) (lf 42334217707533)) (node (lf 846771849111306380) (lf 810740296198815784) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396716473473078755344) (lf 1044925283906158628) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1974385) (lf 101166076067876) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 13422362691) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 139649520484396) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159866687700) (lf 6051171642093026263048) (lf 123159866687700) (lf 123159866687700)) (node (lf 1144050111280365750) (lf 15972810822) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1269907) (lf 6715389541134645952528) (lf 1269907) (lf 1269907)) (node (lf 12416630952) (lf 1080973869248479296) (lf 12416630952) (lf 12416630952)) (node (lf 1843297) (lf 82472767504396) (lf 1843297) (lf 1843297)) (lf 3424537))) (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (node (lf 7046766631) (lf 94568603549726) (lf 7046766631) (lf 7046766631)) (node (lf 57729796874249) (lf 16845471756) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 129752305074196) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835717) (lf 1080971124227833896) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384971407) (lf 7527172394363048755240) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544200349672429731860) (lf 16845832248) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 132507192107241) (lf 1107975676206039076) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339626117) (lf 1144031961552699459) (lf 99516339626117) (lf 99516339626117)) (node (lf 6936804533563976614036) (lf 8265096203806836424750) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827027) (lf 7969669054559328321544) (lf 1827027) (lf 1827027)) (node (lf 139104664527037) (lf 127550328799302) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12819095703) (lf 1080943082922835984) (lf 12819095703) (lf 12819095703)) (node (lf 2056371) (lf 14362001472) (lf 2056371) (lf 2056371)) (node (lf 1876131) (lf 9002839847275296391180) (lf 1876131) (lf 1876131)) (lf 3260709))) (node (node (node (lf 1140924421) (lf 878294295977984016) (lf 1140924421) (lf 1140924421)) (node (lf 128104447402149) (lf 1134993975837982750) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925323) (lf 1130534357884059662) (lf 1925323) (lf 1925323)) (node (lf 139104396091565) (lf 747680006884605974) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9731956875) (lf 11678277678) (lf 9731956875) (lf 9731956875)) (node (lf 7583686697) (lf 131952670539816) (lf 7583686697) (lf 7583686697)) (node (lf 65426915254295) (lf 14496784472) (lf 65426915254295) (lf 65426915254295)) (node (lf 9224480056519836713138) (lf 1107976775717666854) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985488019) (lf 16912769148) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957911) (lf 1008905279020466228) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369941) (lf 7969822176946659196936) (lf 8389369941) (lf 8389369941)) (lf 8523849793)) (node (node (lf 1351843) (lf 9371657643955939688476) (lf 1351843) (lf 1351843)) (node (lf 16980091061) (lf 138551887888456) (lf 16980091061) (lf 16980091061)) (node (lf 15906709733) (lf 9076842996352382992396) (lf 15906709733) (lf 15906709733)) (lf 3211577)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 963856087936139292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 138552827412566) (lf 17114325167) (lf 17114325167)) (node (lf 16577781927) (lf 127552879132686) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033517067) (lf 810733699330375708) (lf 5033517067) (lf 5033517067)) (node (lf 1417261) (lf 8264916056523206393896) (lf 1417261) (lf 1417261)) (node (lf 130856783528078) (lf 1044920335768289302) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507192058031) (lf 1107967979624726550) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1140957193) (lf 138546787147840) (lf 1140957193) (lf 1140957193)) (node (lf 92487031301390908245950482) (lf 1135001672419377196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106603593) (lf 138004547862608) (lf 48934106603593) (lf 48934106603593)) (node (lf 65428660084791) (lf 1062950674377605176) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5973155861) (lf 8264852992934283558928) (lf 5973155861) (lf 5973155861)) (node (lf 1515577) (lf 109963377180726) (lf 1515577) (lf 1515577)) (node (lf 6376054815) (lf 6789041407241773760524) (lf 6376054815) (lf 6376054815)) (lf 3227913))) (node (node (node (lf 2483200005) (lf 3162467) (lf 2483200005) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 131951865233436) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736542807803314182) (lf 10402988040) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789159081) (lf 9076545763175022510100) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 95117487743115) (lf 954849988058832926) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 98967321215016) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 1130504672680280102) (lf 5839167571) (lf 5839167571)) (node (lf 925807) (lf 8707691955289546227748) (lf 925807) (lf 925807))) (node (node (lf 14161207443) (lf 13691543628) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 7896026214343152943150) (lf 101716973740197) (lf 101716973740197)) (node (lf 778333) (lf 639585919246123016) (lf 778333) (lf 778333)) (node (lf 9372058511608756486326) (lf 15570108496) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10478020865789331144716) (lf 94567664025616) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1007679) (lf 963882476215304256) (lf 1007679) (lf 1007679)) (node (lf 15101321433) (lf 6789140486433576091660) (lf 15101321433) (lf 15101321433)) (lf 3440925))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (node (lf 3825541157) (lf 98966650126366) (lf 3825541157) (lf 3825541157)) (node (lf 99135754527527676485877768) (lf 1044920335097200652) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68727060930605) (lf 1107966880113098772) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7527046280383705464964) (lf 1144021519011135528) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 855780147877691534) (lf 8855337967672552390696) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771155) (lf 101163324801080) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175186156) (lf 9076843009546522525732) (lf 16175186156) (lf 16175186156))) (node (node (lf 810733704834072708) (lf 15033172035) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857884217955877012) (lf 117659421818926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728715) (lf 90169080578056) (lf 1728715) (lf 1728715)) (node (lf 1139548160517701820) (lf 1108016358136594502) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10671595665) (lf 7896107262643771342864) (lf 10671595665) (lf 10671595665)) (node (lf 1548349) (lf 15033172032) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 118756651761676) (lf 1892515) (lf 1892515)) (lf 3227943))) (node (node (node (lf 4899282953) (lf 79169334018064) (lf 4899282953) (lf 4899282953)) (node (lf 101716168319113) (lf 112160789856286) (lf 101716168319113) (lf 101716168319113)) (node (lf 59929625501773) (lf 16845537300) (lf 59929625501773) (lf 59929625501773)) (node (lf 139104127393965) (lf 828744799506333718) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938927759) (lf 98966985769012) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362444841) (lf 9372080988917983051816) (lf 4362444841) (lf 4362444841)) (node (lf 103367511432038939215151126) (lf 16846225512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 64328208916533) (lf 1071947978161913894) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 118208171532423) (lf 17046683715) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802505339063) (lf 109963242962996) (lf 135802505339063) (lf 135802505339063)) (node (lf 8389369885) (lf 9076626821371245559816) (lf 8389369885) (lf 8389369885)) (lf 8389533793)) (node (node (lf 1351717) (lf 756690503600504860) (lf 1351717) (lf 1351717)) (node (lf 1135011022027194524) (lf 117661435084876) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 15906676901) (lf 666610815545278478) (lf 15906676901) (lf 15906676901)) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 7822320292945868685340) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 532543) (lf 138553498501216) (lf 532543) (lf 532543)) (node (lf 13282160193960349040712) (lf 6789077440436839301140) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11476787339) (lf 900827138327379996) (lf 11476787339) (lf 11476787339)) (node (lf 7315234829) (lf 783718698434543656) (lf 7315234829) (lf 7315234829)) (node (lf 62127843418185) (lf 1130534358420930582) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718443) (lf 8781713111068560949270) (lf 17114718443) (lf 17114718443))) (node (node (lf 79724190736521) (lf 918844288233209928) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282388627) (lf 112161729380396) (lf 12282388627) (lf 12282388627)) (node (lf 5973401673) (lf 1130538762373087342) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421719) (lf 8707836081472738623544) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1261056277933637652) (lf 756683906530738192) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 3825655849) (lf 8855401025763917086774) (lf 3825655849) (lf 3825655849)) (node (lf 17114603743) (lf 5534689831825006821388) (lf 17114603743) (lf 17114603743)) (lf 3293453))) (node (node (node (lf 10000375941) (lf 3228009) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 6346436652957855711262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 137997836746760) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080992019110232232) (lf 7969822183543728963604) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 86321394720901) (lf 10603749406) (lf 86321394720901) (lf 86321394720901)) (node (lf 3154468879) (lf 100066832859176) (lf 3154468879) (lf 3154468879)) (node (lf 16309215443) (lf 137999849930790) (lf 16309215443) (lf 16309215443)) (node (lf 7584194665) (lf 11006509092) (lf 7584194665) (lf 7584194665))) (node (node (lf 1946329107) (lf 14228414548) (lf 1946329107) (lf 1946329107)) (node (lf 103916265447589) (lf 918829986595995694) (lf 103916265447589) (lf 103916265447589)) (node (lf 778315) (lf 666607517010395144) (lf 778315) (lf 778315)) (node (lf 2089211) (lf 16509747280) (lf 2089211) (lf 2089211))) (node (node (lf 10537312397) (lf 95667175669776) (lf 10537312397) (lf 10537312397)) (node (lf 1548459) (lf 1144026463994478656) (lf 1548459) (lf 1548459)) (node (lf 876647) (lf 8560027917512914272268) (lf 876647) (lf 876647)) (lf 3359007))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 8855256897381701435422) (lf 57728185999397) (lf 57728185999397)) (node (lf 14497161352) (lf 1130504671069667342) (lf 14497161352) (lf 14497161352)) (node (lf 132507057873101) (lf 90170020102166) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171471) (lf 1080958479508570156) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 112161460944936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771093) (lf 1062950675384467512) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913395) (lf 8707691956389057855526) (lf 7986913395) (lf 7986913395))) (node (node (lf 954862087519248516) (lf 16107462768) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 65424767508519) (lf 138550143057966) (lf 65424767508519) (lf 65424767508519)) (node (lf 1663131) (lf 91268592222216) (lf 1663131) (lf 1663131)) (node (lf 115457101795695841518534718) (lf 1108013059601662032) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10604478608) (lf 117657408552976) (lf 10604478608) (lf 10604478608)) (node (lf 8389140541) (lf 16912449600) (lf 8389140541) (lf 8389140541)) (node (lf 1990851) (lf 76971183226892) (lf 1990851) (lf 1990851)) (lf 3211569))) (node (node (node (lf 110512261111943) (lf 1008895936393117712) (lf 110512261111943) (lf 110512261111943)) (node (lf 828755251310133384) (lf 117658348077086) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12249052440094493458444) (lf 1044920335634071572) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 9298240007368015970476) (lf 8781478923887937257494) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10671480971) (lf 100060054945846) (lf 10671480971) (lf 10671480971)) (node (lf 7583834157) (lf 810742495222071340) (lf 7583834157) (lf 7583834157)) (node (lf 119311441748119) (lf 16846274670) (lf 119311441748119) (lf 119311441748119)) (node (lf 134706483601589) (lf 12348686392) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 963857191810515078) (lf 6198808649475800924176) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 100617327796375) (lf 116560312827956) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 127552476479496) (lf 15101304989) (lf 15101304989)) (lf 1729450434148171840)) (node (node (lf 88255274414894044026257412) (lf 9371702679952213475356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592287) (lf 139651667968076) (lf 4362592287) (lf 4362592287)) (node (lf 7047274567) (lf 6789140487533087719438) (lf 7047274567) (lf 7047274567)) (lf 3227975)))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 96218610196615) (lf 9298077833243826683932) (lf 96218610196615) (lf 96218610196615)) (node (lf 581699) (lf 139654889193596) (lf 581699) (lf 581699)) (node (lf 13282160193960348811304) (lf 6125057704176870785044) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1155085) (lf 10940022812) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 8855220874082240544808) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418129) (lf 11007123492) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773452463) (lf 7969741127546529169444) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 79724123619464) (lf 963880284506996808) (lf 79724123619464) (lf 79724123619464)) (node (lf 1482805) (lf 117659287601196) (lf 1482805) (lf 1482805)) (node (lf 123709622509781) (lf 76974940848136) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310323383) (lf 655430) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 253979) (lf 92368640737296) (lf 253979) (lf 253979)) (node (lf 11511056563710617616424) (lf 131953610063926) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 14967038111) (lf 8559955859918876213260) (lf 14967038111) (lf 14967038111)) (lf 3326223))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 7822176178857304195102) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964745) (lf 1130538755527983112) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726091) (lf 9002839851673342902292) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479126669) (lf 774711505823563816) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243471) (lf 963862685005905960) (lf 4228243471) (lf 4228243471)) (node (lf 1744981) (lf 1071947981182058534) (lf 1744981) (lf 1744981)) (node (lf 7584161873) (lf 130852890460196) (lf 7584161873) (lf 7584161873))) (node (node (lf 46732801187861) (lf 1080981569252753494) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 1080959575597252654) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810643) (lf 6789077433839769534472) (lf 1810643) (lf 1810643)) (node (lf 8389566573) (lf 134155988795496) (lf 8389566573) (lf 8389566573))) (node (node (lf 10551960965571011592206) (lf 7379517363785671557136) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564843) (lf 14227767360) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 828739302619283468) (lf 1892581) (lf 1892581)) (lf 3522847))) (node (node (node (lf 747680011046158471) (lf 3506559) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 7046766601) (lf 963857187447767070) (lf 7046766601) (lf 7046766601)) (node (lf 1663051) (lf 85221681266702) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 8707601875600417259542) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9961448974183116652550) (lf 1144021519279570988) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3154485265) (lf 117659019165736) (lf 3154485265) (lf 3154485265)) (node (lf 1098999269653364884) (lf 1269830) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662515) (lf 127554489745446) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838725143) (lf 1135039060579942512) (lf 5838725143) (lf 5838725143)) (node (lf 93696104730989123407855638) (lf 900818886352961588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321741) (lf 8781397851398063046664) (lf 6510321741) (lf 6510321741)) (lf 1148555359906676926)) (node (node (lf 15033663632) (lf 139647641436176) (lf 15033663632) (lf 15033663632)) (node (lf 8389107757) (lf 116561655005256) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 1062926485121794060) (lf 7852597349) (lf 7852597349)) (lf 3424565))) (node (node (node (lf 110512261177481) (lf 10939924496) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044936279962452104) (lf 9372026940224896368670) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 120960038027404) (lf 828744803063103510) (lf 120960038027404) (lf 120960038027404)) (node (lf 69826572574767) (lf 10066984982) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745222791) (lf 109964249595968) (lf 11745222791) (lf 11745222791)) (node (lf 7583637521) (lf 8264961094718503436332) (lf 7583637521) (lf 7583637521)) (node (lf 1108007568621101266) (lf 10402529350) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 134705544077493) (lf 130854232637496) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1543675913) (lf 7822122127965194256400) (lf 1543675913) (lf 1543675913)) (node (lf 135802505322663) (lf 131953475846196) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980353229) (lf 135249057988616) (lf 16980353229) (lf 16980353229)) (lf 3219847)) (node (node (lf 99517145063557) (lf 810733699129049116) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341879) (lf 9372026969911710318676) (lf 8523341879) (lf 8523341879)) (node (lf 7986798663) (lf 8560027918612425900046) (lf 7986798663) (lf 7986798663)) (lf 3408201))))) (node (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 8412526040113757855906) (lf 900805692213428252) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292319) (lf 131955757547606) (lf 12819292319) (lf 12819292319)) (node (lf 15638257831) (lf 9076626824669780443150) (lf 15638257831) (lf 15638257831))) (node (node (lf 900812294115631238) (lf 1143993478645571600) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11745452171) (lf 774711499179786280) (lf 11745452171) (lf 11745452171)) (node (lf 15973728458) (lf 137998776188950) (lf 15973728458) (lf 15973728458)) (node (lf 132507192090799) (lf 972859988790345750) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 44531361898509) (lf 1335360) (lf 44531361898509) (lf 44531361898509)) (node (lf 11216124835160998084624) (lf 1008900880973955116) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 1108007568553951382) (lf 135250333057094) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1135041811574325428) (lf 1107986671322316856) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5973155863) (lf 6715326490739862650896) (lf 5973155863) (lf 5973155863)) (node (lf 9076626847213796245654) (lf 1008906378532094006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523620447) (lf 1062924286098538504) (lf 8523620447) (lf 8523620447)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 100617059360903) (lf 117658213859356) (lf 100617059360903) (lf 100617059360903)) (node (lf 56630687899719) (lf 747682759421771784) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789388489) (lf 6789149498030877360148) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42334217805837) (lf 86865915412510) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062952877763674276) (lf 7379508369780556333096) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12396716473473078722576) (lf 1044925281758674980) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584211053) (lf 828752496087728164) (lf 7584211053) (lf 7584211053))) (node (node (lf 12013707411) (lf 1135017065582231619) (lf 12013707411) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 8264952088618760306734) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311374647496) (lf 6124958618387998687240) (lf 119311374647496) (lf 119311374647496)) (node (lf 1144050111280234678) (lf 16375513158) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1269899) (lf 774698305040252944) (lf 1269899) (lf 1269899)) (node (lf 12416614568) (lf 13422362688) (lf 12416614568) (lf 12416614568)) (node (lf 6510338129) (lf 675616915288408076) (lf 6510338129) (lf 6510338129)) (lf 3522841))) (node (node (node (lf 2617368583) (lf 3342711) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174537) (lf 783713200876404766) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745161) (lf 85221546967052) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 972858889278717972) (lf 1941613) (lf 1941613))) (node (node (lf 112711552966797) (lf 11275624488) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015105872015) (lf 7822320299542938452008) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726248130400632852) (lf 101165472202808) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507124990184) (lf 8560262117887677497380) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117108525670533) (lf 1080987066810892384) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759972) (lf 116559910174766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827019) (lf 8707538817509052563464) (lf 1827019) (lf 1827019)) (node (lf 1139548161054703836) (lf 134148203872326) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14966579351) (lf 9664200720) (lf 14966579351) (lf 14966579351)) (node (lf 1400987) (lf 1135024762163740736) (lf 1400987) (lf 1400987)) (node (lf 1925351) (lf 9076626823570268815372) (lf 1925351) (lf 1925351)) (lf 3309861))) (node (node (node (lf 4899020805) (lf 774708755769425936) (lf 4899020805) (lf 4899020805)) (node (lf 101716168335497) (lf 1144001175226941470) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663115) (lf 1130538755930636302) (lf 1663115) (lf 1663115)) (node (lf 132507057627309) (lf 8707610882799672016918) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 87420906365063) (lf 11677491246) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362461201) (lf 9298239969427482083368) (lf 4362461201) (lf 4362461201)) (node (lf 65427317907527) (lf 14496522328) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007157) (lf 972868784883367974) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 16912449603) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669491) (lf 12080119860) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241820701) (lf 8560117987306438590472) (lf 6241820701) (lf 6241820701)) (lf 8523751521)) (node (node (lf 1368227) (lf 6346436651858344083484) (lf 1368227) (lf 1368227)) (node (lf 12684992669) (lf 139651399532616) (lf 12684992669) (lf 12684992669)) (node (lf 16443580645) (lf 6051198666989325418510) (lf 16443580645) (lf 16443580645)) (lf 3359035)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 1080949679992602652) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325151) (lf 139652339056726) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365787996326) (lf 129751902421006) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 9597722763) (lf 85766403784732) (lf 9597722763) (lf 9597722763)) (node (lf 3020251173) (lf 8855211866882985787432) (lf 3020251173) (lf 3020251173)) (node (lf 15973728398) (lf 1130531059885998102) (lf 15973728398) (lf 15973728398)) (node (lf 17114734831) (lf 8707836062781040951318) (lf 17114734831) (lf 17114734831))) (node (node (lf 44531361882121) (lf 138551552344128) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282405043) (lf 1144008871808335916) (lf 12282405043) (lf 12282405043)) (node (lf 5973401685) (lf 138004682096720) (lf 5973401685) (lf 5973401685)) (node (lf 69826975162423) (lf 1071957873766563896) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 5973155849) (lf 86871082516496) (lf 5973155849) (lf 5973155849)) (node (lf 35737953558581) (lf 7896125297933001785398) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523603999) (lf 78074720927756) (lf 8523603999) (lf 8523603999)) (lf 3293449))) (node (node (node (lf 9463472261) (lf 3309923) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707362447522) (lf 138548935098396) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 16845438984) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110461640) (lf 101165002326036) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112709673787531) (lf 1080953531370700830) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062952877763625100) (lf 819747495453573160) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430150867) (lf 11141341222) (lf 14430150867) (lf 14430150867)) (node (lf 7584211025) (lf 8781478931584518651940) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161436819) (lf 13690830915) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025331) (lf 100067235512366) (lf 134702591025331) (lf 134702591025331)) (node (lf 761939) (lf 5534689829625983565832) (lf 761939) (lf 761939)) (node (lf 1024123) (lf 15838576720) (lf 1024123) (lf 1024123))) (node (node (lf 10478164980977407000588) (lf 783705504295010320) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 94905178124558540946620442) (lf 1080976068271767616) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305049) (lf 90169349013516) (lf 15101305049) (lf 15101305049)) (lf 3473693))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 2751766537) (lf 819741997895434270) (lf 2751766537) (lf 2751766537)) (node (lf 12101532535098593320968) (lf 1071941932861472780) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 62129722466349) (lf 9003074038853966594068) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7527046286980976582794) (lf 783720904101576748) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1071961176664260774) (lf 109962437656616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530389) (lf 138001057972280) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175186152) (lf 101166210285606) (lf 16175186152) (lf 16175186152))) (node (node (lf 954848892909928580) (lf 15033983072) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857885867424645268) (lf 8855446057362144362542) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056403) (lf 8560027915313891016712) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 1108004263508508752) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15100797085) (lf 109960827043856) (lf 15100797085) (lf 15100797085)) (node (lf 4362575925) (lf 1144037459110920256) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 127552744914956) (lf 1990891) (lf 1990891)) (lf 3309863))) (node (node (node (lf 79791760605864921497911300) (lf 900809545336029200) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521160357) (lf 116558836432926) (lf 128105521160357) (lf 128105521160357)) (node (lf 51132727140365) (lf 85222083837972) (lf 51132727140365) (lf 51132727140365)) (node (lf 9298240007368016167116) (lf 828744800177422358) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671497359) (lf 954862087988478004) (lf 10671497359) (lf 10671497359)) (node (lf 3020234769) (lf 783720897457799212) (lf 3020234769) (lf 3020234769)) (node (lf 103367511405016791359471638) (lf 15838961772) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13724904574675183108148) (lf 1107976775717748774) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118209782210711) (lf 17047249022) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107859607) (lf 7822338320538517733428) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 9127378952) (lf 15101305045) (lf 15101305045)) (lf 8389533761)) (node (node (lf 88253503491431971867082756) (lf 7527028272577902870556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 123158993305676) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 82472901722126) (lf 16443547813) (lf 16443547813)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 109961632350236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575929) (lf 139653010145376) (lf 4362575929) (lf 4362575929)) (node (lf 13282160193960349040680) (lf 675621313334919188) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624270987) (lf 954852741669879836) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 7379481348182792060968) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388905489) (lf 1130538756467507222) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773485231) (lf 6789149506826970382372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9731956877) (lf 954873077803057219) (lf 9731956877) (lf 9731956877)) (node (lf 16308953267) (lf 116559775957036) (lf 16308953267) (lf 16308953267)) (node (lf 6510288981) (lf 5239505895649074839560) (lf 6510288981) (lf 6510288981)) (node (lf 140204310421687) (lf 8781623057767711047736) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1261056277933637640) (lf 7379454313390888255504) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4362543157) (lf 117659958689846) (lf 4362543157) (lf 4362543157)) (node (lf 15101321375) (lf 81373255860236) (lf 15101321375) (lf 15101321375)) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 6420223629252828135454) (lf 1384489) (lf 1384489)) (node (lf 57729796874311) (lf 1130531058946473992) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080992018976014504) (lf 8560117993903508357140) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 95117487743109) (lf 13087522846) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228243495) (lf 900812289283194920) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 91269867634726) (lf 14430134419) (lf 14430134419)) (node (lf 7584194641) (lf 118758262374436) (lf 7584194641) (lf 7584194641))) (node (node (lf 3557007381) (lf 14227767363) (lf 3557007381) (lf 3557007381)) (node (lf 134702859493557) (lf 954858784151830574) (lf 134702859493557) (lf 134702859493557)) (node (lf 680011) (lf 7969660047360073564168) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 127557845188696) (lf 2056435) (lf 2056435))) (node (node (lf 8117414155484147122316) (lf 9297942718657935556624) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548443) (lf 963886874261880896) (lf 1548443) (lf 1548443)) (node (lf 843843) (lf 91268860657676) (lf 843843) (lf 843843)) (lf 3408159))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (node (lf 57727112224777) (lf 100066161770526) (lf 57727112224777) (lf 57727112224777)) (node (lf 15570903176) (lf 10403037198) (lf 15570903176) (lf 15570903176)) (node (lf 132507057873069) (lf 738672806958759958) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 25840603766799) (lf 11544059948) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959233624260750) (lf 9298077839840896450600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269854716114) (lf 1071957876786708536) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7852679219) (lf 9076626837863919976486) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (node (lf 65424767508503) (lf 139649654702126) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956932425629850) (lf 747672309632122888) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1148555360443678942) (lf 1099008059235991632) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 123155906789520) (lf 123154966773776) (lf 123155906789520) (lf 123155906789520)) (node (lf 4094074925) (lf 17046683712) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 1044912086343794700) (lf 1990819) (lf 1990819)) (lf 3244337))) (node (node (node (lf 92918464454789) (lf 1080953530431176720) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044936279962468516) (lf 123155906297886) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344827939109294114947084) (lf 1071941933398343700) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 9002839852772854530070) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745222795) (lf 12215148598) (lf 11745222795) (lf 11745222795)) (node (lf 7583670289) (lf 7822230229749414133804) (lf 7583670289) (lf 7583670289)) (node (lf 122610110881943) (lf 16375832692) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664461525) (lf 118759604551736) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 963870386419851410) (lf 6641530507245635469328) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135801968418983) (lf 117659824472116) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832804045) (lf 129751499767816) (lf 14832804045) (lf 14832804045)) (lf 3162371)) (node (node (lf 99517413531813) (lf 94568469331996) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523358271) (lf 117661971955796) (lf 8523358271) (lf 8523358271)) (node (lf 7047274535) (lf 90169483231246) (lf 7047274535) (lf 7047274535)) (lf 3293511)))) (node (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 9371864809538799108124) (lf 127005338443943) (lf 127005338443943)) (node (lf 614467) (lf 698134917183275016) (lf 614467) (lf 614467)) (node (lf 13282160193960214593576) (lf 90169885884436) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 42333143932939) (lf 10469531676) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915460010125) (lf 95668786282536) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843385361) (lf 90170355925028) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040911023) (lf 8560036937906308562980) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 1080973869248479299) (lf 1204243) (lf 1204243)) (node (lf 64325255864371) (lf 123156845821996) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441764553) (lf 630578719320277000) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310192311) (lf 14496235590) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 221203) (lf 9297915697060171284496) (lf 221203) (lf 221203)) (node (lf 101717107974313) (lf 138550679928886) (lf 101717107974313) (lf 101717107974313)) (node (lf 2089183) (lf 8707529812508821061644) (lf 2089183) (lf 2089183)) (lf 3424531))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (node (lf 57727112241189) (lf 92369580261406) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 698136016963354636) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 9932685332) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552868493) (lf 878296496611885096) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468943) (lf 1008898681950699560) (lf 7449468943) (lf 7449468943)) (node (lf 64327403610195) (lf 1130534359494672422) (lf 64327403610195) (lf 64327403610195)) (node (lf 925801) (lf 135250937036836) (lf 925801) (lf 925801))) (node (node (lf 99516339626131) (lf 1080981565829988419) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702859460773) (lf 11677466670) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810635) (lf 82472499068936) (lf 1810635) (lf 1810635)) (node (lf 8389566525) (lf 135255500439656) (lf 8389566525) (lf 8389566525))) (node (node (lf 10551960982613777399830) (lf 100065222246416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564827) (lf 1135023662652096576) (lf 1564827) (lf 1564827)) (node (lf 1925349) (lf 7969822179145682452492) (lf 1925349) (lf 1925349)) (lf 3178789))) (node (node (node (lf 1122313) (lf 3211649) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 1008893184392560670) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679563) (lf 1044920335231418382) (lf 1679563) (lf 1679563)) (node (lf 132507057823949) (lf 6789149499130388987926) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961448981879765196806) (lf 95662008434734) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 7583686701) (lf 9371909852132142661672) (lf 7583686701) (lf 7583686701)) (node (lf 1761367) (lf 2056262) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 129753513033766) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838921751) (lf 1144046257687216240) (lf 5838921751) (lf 5838921751)) (node (lf 93696104703966975552176150) (lf 918833285130879028) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8389402717) (lf 101164197019656) (lf 8389402717) (lf 8389402717)) (lf 9408965512754617893054)) (node (node (lf 303139) (lf 711654507326717980) (lf 303139) (lf 303139)) (node (lf 8389107741) (lf 117661166649416) (lf 8389107741) (lf 8389107741)) (node (lf 7047258149) (lf 1071933684510752780) (lf 7047258149) (lf 7047258149)) (lf 3359031))) (node (node (node (lf 756683911430455428) (lf 9664225296) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3154485291) (lf 138549069316126) (lf 3154485291) (lf 3154485291)) (node (lf 129756131049612) (lf 1130504671606538262) (lf 129756131049612) (lf 129756131049612)) (node (lf 13503584177088541573166) (lf 127553416003606) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 11745353871) (lf 112155286855744) (lf 11745353871) (lf 11745353871)) (node (lf 7583834129) (lf 100067101294636) (lf 7583834129) (lf 7583834129)) (node (lf 999917878962176150) (lf 16844980294) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1135041812513980628) (lf 134152767569976) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3825393685) (lf 85771570872336) (lf 3825393685) (lf 3825393685)) (node (lf 135801968320663) (lf 9298239976024551850036) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832738461) (lf 74772159971336) (lf 14832738461) (lf 14832738461)) (lf 3227907)) (node (node (lf 99517413499013) (lf 7379508363183486566428) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 138552693194836) (lf 4228243487) (lf 4228243487)) (node (lf 7986798631) (lf 101164599672846) (lf 7986798631) (lf 7986798631)) (lf 3457353))))))
set_option maxRecDepth 524288 in
private def p31292 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8b2869c4af09f94346070801ea19f06e406f42af86660f2a154c2a9076a0aba866c53f0919432e34986caa193022c06e50c78d261b3a862c63b0cdd3d9e0dc81da905710147b347b18f620ebc41587eaa1870464245423384ce01540f38fed0c160b0c1648232a183015413390568fa31fb43e84233846642fe1b183caa17b117c24050bb8c763d627d0c1e706fe3e8281ed03d0c3142e62a68506a16f0dc41d250b583ce0dc4306822ea167117c243505783ce415a406c853101942c67ea8557025a12ea10bc1e1042d42be1f283ca846b016c0f3837f046942b62fa842ca15703dc00f503b83c240ea826d04d1019415e3069056a1531cf460c48398f2220e430c50a78d423f0a852c68f0d99133e2678556891f117c2ab448b8916151c247479790961e5a41dc8451075428e3e483029fcf07847f350a18062021284fc1c302e9427608c8080a137167c7b547e790b21f9c1d7509987c20d32825c1e10486412a84bcfbb03b642562c985b0a1271b643915091897a149a847c5e50c761b14339508d80620202845d02b01b94226018807ea08b022c8225049809e41247fb508789be05da822d08320894216216908381ba42063cd87f4a0ff1814318507d8a9a151c27e507ba01e10141e182cca0f300bc08d807e9fcf085418287c99fce1f2283bc3b5059941d6017811b010141ce0e181d4a0e313e41b98176a0df0cf41d3506d86e60e927fbc1e11fed41ae19e8150a0d306d40ea50678cce1b32821d0430fed41960e18176a0c716642ab5049a0921f42830c5f90859417e0da80350195417636e83caa0b7079c11948439096210a7fbc5ff1fed416631d8672a0af0dc411950558c021fc2829c7ab0f6d414614483caa09f078430082169f83181c7e0504d90a620a42d5504b85720852824c7ed0ff22102823c1b5006a1d72822c41d0bfa13842175043904a1f3a820c5cf0d4513de27b84f50aad40fe216903d9fba20c281dc2bb042914162e786fe8857107421545038a0615142825039806a06d47ff503786b2409281ac5fd09d210ba819c1c720191e3e412878e8713014c0424387870e0eec1c45031805e0454395502f8bce18ca816c6ff062619e2812c1e1204940ae3e6879b908a1e6a814c009000a05ca813c00502e940962fb804b042d0d3e1398451010d0d2e1a783b30695408e2cc84fca043167c34787569f1710347c5501f8a8214ec204875a82f700bc03f800f019905de0bd801102ed40760f280370409406e1cd8b66a033117c2444707824a0532381c6eb144919e638385c10e0519d633c85bf0ce9025e2478487012e040280bc37f202b0dcc13b50138c761a8a808c36d06ce0f2a807c405070140360928174a01716f42df86a290731fb441c5009824a054a803c1490691401631d8676a007023c080472b811e0332393c7270b921caa800c1e7046b183411a485b86ba216c3f1c8490fc53ffe04780ca9ffb069c0d080ca9ff712c43724ff983d20a0c00f47f180861fc27fbc355042d3fd600985d890831804216c41d085907c601381f0907b1074027842e8f8b1f1441e88409fe7079c30585d89fe320b43c44fef8b2612227f6c2670c16015411841f183be10e411e804103e23fae03787c18f8221343c54fe9906a1f5e42287d69fcf212c3e94fe59fba20123f8c41d085a01bc3f8884b0f11203e424880e9fc704042444fe18c0618c27efc02b1b2d10a620e84289fbb212c3f84fdb8a86155423e4fd983be07c27ebc05301013f5639b86db0aad3f4e37d874a8ebb04940a740d38b46103c3ae40cf819e001c0694fd18aee11f27e7c7350b361c7c3ad4fcd833a0fec0ad81be9f971bdc37885d89f9313b47e3c7850f711d362be874c9f8b119439c859f0d2a1d741de864482ab1ccc3a5874d0db217ac2ec415182a200240aa408983ca00cc2f7833b04da082a043c089000a021a3bec053010d1dee001877d0ef51e9642487a49f8710343af4fc183ce0dbc13482328d571aac2f9861c9f7f10243ac4fbd89aa14927ddc1db0aea07527dcc31707953ede18783829f6b070c080801702e93ece1f283e904193ec60508a1b014a27da3afc7350ebd31962bb855698c7319463185569f5f3eac4194fad838605cc00b81009f5721343e04fa9824e0f2a7d3c12500720d0c0a9409b834e026a7d2c5711f2b117c23e47b59f2a1ed27d1c7350eb93e8630682329f3f079c11a4f9d825605ca7cdc12502e53e6622f848c9f2f03fc1694f9590b2209a7c9c1470282007a7c8c0ff1f1f0a041694f8d8aee13627c5c7350b3e1a843ae4f898db21bfa7c3c57108f9218642288609f0b15cc7c1c3e51f031ccc3a6481390b2204a40bc7ab1051116e316845a8f0b1e1440b4f7f8fba21243d647598e6a1d627bec63b0ce13dee14082ce9ef3181431746378b7a1c9231ac6350b7a18da7bbc6090e493dd61c583c305ad3dce0f481eb07953dc614082aa8f57214c3d54f6f83ee3db61f082a48fb7214c3ed4f6b884610942ab486f90e221bc00f4f69895a13b27b3c30f1ecb0a041f083ca9ec7066c2b681b0905b212c3e447798ef220b42dd44db895e136a428c85310a13d8642c87b48f7720ac3dd485790b2215a3c3c7870f6102860508b15014626b2050c0a1014e27427afc19d0b120fd40df4f5d88c211ea7adc645078e155a7acc465090d) (ReplayFast.packedGroup 6 0xc06e491b8482246a3cec79d01b93946349848a860b3ad474c810b21b609cc7528eb5005208dc86d82730609246e75a8029060b246c022835305721b0c20d83049237395c7298e510092180408582b90d86246a7dac08b1eb53dd62fb86011d813d6e15c9034994f042c6534e9d8c0a18ca3cec4a50f3a202272dcea71cae3a6c1a9810b057226f483d89b09c4339440238e571cb609148254e1d8126032a6fcc605212537d618a81308c3f3ed475582451d2d000e3cd80028c3b187c2d9861c99432f7c0b18b8c993f0c640984acb8b46072a448c5950b61212e64f8ca10aad21162028f74857b0f0c1c5402980a60af40048029108a05d40dc884b010e040c7598df70092388c74c8fa10c0e08c415880df0f361fd421685fd1d7d212e014826b057a08dc029800902f20d444228031005e3ad44488df91b62041c710484580a600a415e802f00123ad47ad8175037221148708086908b37dc029823704d6042c4258e990c02329a014cdf7108a021c0818053057a00240bc835102ea06e475a802f21aa00c424588590b42074480c8df51f420dbc305823105621a4c5658e1d009200a406f85f50f361fd42164e1d9c3a3a9a565cacb158a12645664df59bea37f474c8e23809221043fa879b0572037a6fecec1048a3a6a6fac84b1123328c74c48459bee3ad402982bd005e00240ba81b902f2435403b8031108a042c42c823700a60d4486a8ca300923a641bf80290bea10b43fa879b01b6022c6d748459b62041c4e742bd80a602140298845057a3ad411b826b04e63a5c6fa8ea70c020ae4023810b042a1f343cd80dd0116020408d8dac908b0af40298eb501020214081811b046e224442282671d561af47534845846e212c42286bd1bf9211686c88452096439c74f489180a6021411b80810236040c15e8eb51d3a388c425843721b23a7c4488db4909b011c15c85f70429211642686c11d3e1804653884519453a8e3f584a69d3b099c75584371d4d388e6fe84371bf137ee2fa86c1085a379e7f284a6994f011c15c82152056037a651c841166b410c827491b88363f9a182c3050f920842448c2b90116180481a484b9bf236c40458e9b0572011c71080dd024a1e6c0bc87cd06a2084215ec053010a014c59a82bd04d6020408d889121c6040c245860321be216411b8eb51c4214a486c85a50b5a0744244817702ea108c2328351003a149c42586a50c52129c2ec880509ba20b47ee86d9209e10b42fe8ea29123040c86f8859112204948069033034607140e684890eba1c1c211855308ce007c7b9834109ad224611b8e211bce063486c8dfb20963a723c1c0492095139e7e98840857b0e34029827703ce43740298eb5046e2cd4040810320ea122c1c6827710b23acc87286bd005310740ab8dfd1946329c7668db51c4601242fe808b005210b43fa87f90f36037406d82b5057a06e40ba811f0f06078c48d84e7037e1edc3bf83cd035606dc44846bd8d7a439e2fa861d10623f7421680491bed43961bf82350d421c9a59ac0532162020459a90e3a01a43860e88528966b014c86d90df0916180c1358eb5216241d429485ad2032212c36286931d7637dc74c8daf08e20ae420d8b34a1bf15142a684889c4337e474d8e211b62078415c80470052022c06e87990f361f34108821506a216dc0bc811f0ef5437609290330912108c233801ea1b73ad486aceb3086e3ae2858cf5b1d69422e362862e9c3b096c7604de7a1b2379c70e904b9082180415c8fd2a06b037481582149fa71fe43e882149f6b096c1208e9e9f5b182c1184f5b9d6e10d475948598a7620ba429d08b043121363608ec0909718bc29385290bce15bc26e48498b264062422c1b9107f0d440bb482f8a7e1222412cf6b2161208e02d90d49043015c7d6481f80ae3ed240ec7391eb5201e020904a8fdf107481a47ed8e663f4a0d8c19b036106ee0ce81ba838306740e047418e5e1d020fac1df03e907be0ef81ee83e7077c0f941b3833606ca0d6c19b035906be0cd81ae837f06740df41bd833a06f210cc1e1043108460f08210885f1074217421583c20852109c1e104251d5639887548863107421847bd8fde1ef23d9c7ef0f651e9e3f787a68f071fb43c1479d8fda1e723c8c7ed0f211e0641287808fef20943fb4795904a1e52401c83f10051ffe41f87fe8247212409147dd90921f723cfc8530f3d1dfe429877e9003214c40047d990b21f623efc8590fbd1fae4228806861b2134186477790961dda2ddc82f0b7514e641185388fd3208429c47d9903a14e23cfc81f0a710ebe3f583ae8eff1fa41d7430d8fb20c32091c79f0245000e3bf80028eef1ddc00147818f02000a3c1c783000541860249060a09f013c8274fed83ce3fb27fdc7371ff5408639a90209083013c4204fdf805a3f7a3a6c7330e993ece0f28fb28263069409846e58e6e1b92145c1e905151d5e39a87568eb71cd43ad423183ce08c2117c1e7045d06de0d081b6841b0794106420b83ca082a103c1e5040d08260f28208845b079c11646458e7219123a5c7330e951d2639987488e8f1ccc3a3431b83d60c6a25dc425097508160f282048397068c0e5474f8e661d3a7d0c05b1f41429e2cf90a69f83016c7e04fcf88123f3a069c73501a54366024804f1be5435e1e183bd070543560f3817701da)) (q (ReplayFast.packedGroup 6 0x45e63489172a2ef086c86b82cea2eb16548b9c40d1f4545c6306822ea2df12dc098516d80b208b28b5c467013545a62f68208a21717ac8858672a083172482051678dbe12ea8b2c28f064d443e370910e840f17b410347e18efe1f841ad516384360b3a8b0c5ef0bda1d3a8afc3eb1f0141662f59058a2bb119c072809aa2b71c5c38e91598cc2195c2ec515783ee0c441a2513d8ae60fa42ca84091f021d6c7d1865b227945061f49140a29f02dc8a75155850203c4350840d05a5454e0fb8344a2a3181c317514f815a007a8a6c1f704e9452e1878348a293151c240514787d245162b9874aa2871f8c3dc51418ae644ba89fc60b045d44f63048154a2770c542598130a2731ecc4085137854a44d62f6820aa26707dc1a35131895e13fa897c6651f0144b63048722a2573f5438251298e22301a893c137036144961a6912387860a9a890c4cd0aad447e18587e6a237446c23a511d81da0b4a88dc8030f5d44662f78206a22f06640d88e638f561e8a6a0c2a5050a19ba69dc21b0599012e2f48206807f00fc025804f009a34ea025c03f1aae012c6a0403f807e01040218e62a22b17a4889c0330411444630082149fd743940868feaa21f049c18d4df780b237da886c5950eb5273626f83511399133e02c84cea217173c382478f8f9e10cc3c7806ea1e300e48785109806e0472883c2650415441636e831aa207167c3ad510180b60dbc82d50ff807217bc1a1820aa1fb1b0430e50fb8bbe4392840c78f210120e62fa843f004e177c41c50f985160f2a321c643051543de2cf90f2a1eb1a9430e50f388121d6a2dfc5cf0b7e1c1241cc83900dd1aa619c814c8be717cc3544ebf84ca3afa81dc5fb207543c613785e90d030ce4105467f864643c22dac67f0b6a1a02878c5e303e5043e2fc8023021e1fc2230c4610c8943be1878384a1db01bc7f88214a1d7016c75f50e98b4a0772873c6330c061b327adc0471eb5439601582911fb1438e228803304e20e22870c4df086143760258353042d3d6e04581051eb51fa640787e8a1b317bc10550d5861e10141c24fe99fd21872868c0330109433e1f08f70a193015404250858bd20822841cfab10661862840c8370c3941162579062a06b09cc042502b809e180481d4fa1808e0ae42fb8fe69d9b00bc0404ecb8066020275fc6070bd2416c118820b1056082275ec3bd05553ade019807e89070144040447f88fe14fc2414e558c02013c15d84e69bef0b2c6dac60b1f3d134e09290d12019133e1658fac885712e437081308373134c26740df83720762014cdf71d6a042c06f8db504d6015483c860704620ac4014845108663acc75b80491caa40d4840842a9d6f3acc02480df1b6a09ac02a90790c0e08c4158802908a210cc7d08eb71b663b2c04585fd21093ade0248daf208a3afa251c6c30945395675b84e31ca936d606f8055005210cc75a8eb30092420c13390c120f23af47668db50bfa041c045842d0fea1e6c06e82b11fda122a75eceb502163acc0248029086617d421687f50f36420c06f805504ce41e48158ebd1fda0ac481a4ebd9b5e022c8308ebc81230a7431f8090a1073ad401484331d663ae402485f5085a3f7441886c10c3a096c75250618092418415f9082a0f70c3c1a2504b8c1a08c281ec3171ff540d672a8daf008a4322819c2890bb140ae1b7822d02ee0ac48674e998a961554244483f8b8e19ba3fcc5a103950866321809181220a2a06fcdf71d323acc024802908663ad442087f90fa2180415c821902161fd43cd80df02b63acc024802908663ad442087f90fa2180415c810b0fea1e6c72a883f01bd3ed60dc8f758b4a076241fc1b9107e0862763c6030bca1b143184ec18bca18c2753c5e720fd3a8e2b885b09d37117c23d4e5b88120f2a72bc05300fd388e2b987469c43216484a4dfd9f7616c40ed4a3b8ade13624dec1b502a11aa621686a92079262e7ee88408d7b15c423d43058aee3e52014cdf7137a0154014826b0c0e08c431a86330bca1a4c3664029937a015418280291d6a395402286bd010e021408180311d66262c51d8eb89b431b0c7f284a29317387c0c08eb68d7b3ad40148305137a395411b82671d66042c4c586bd0a5207445ef815d14d11af66d086bd1d5536860c386bd1d8d2b260a181309563177430d49bd9bee3a6475980491d6a00a418289bd1592021c081860110821fe43e88da11c46056c5584da190821fd43cd8049010e040c15c80dd0116046c6d04ac9846e2b243c18e98959309cc72b8e9b1cb6042c15c8045046e09cc753835304221f343cd80dd0116046c6d849bd937a37da4e6c217208610ba4dec305005227347108087020626f46fe8e99008a3dd44208e230ff2056c3e88ab1857208624e6c30500523ad40858e21008a08dc4c5811b139a3a64651815b1c4528ee2fa86c1085a14a43fa85a51d4527367608e9b1b6217dc7da49bd937a246c564815d147526f6564815f1561262e4e6815f02ba26f44c5891b8b42101c0e5479d85720852182cdf7216200a475a830500aa436c1358607010e02141188103005e0ac472a80450a5218d431985a50d4a17946d78ebb011611c43ce430580520c140438103023639540228eb312360e941a88daf01163a64429c6010572214a7e9c3b10715246e74c8305010e040c48d8ea48007) (ReplayFast.packedGroup 6 0x341c67e85ff022643b2273c60109cd25de6778023235a1b14301800b0bca003431d8005021e25dc1db854302a931ae8df8cdc989b002c00685e5076e150c31d86c50d4632344bbc66f018a19c241cc13b027225da011c05f00464764675403d83ca00dc00f402399d6008c6288cef007a0004010802519ba17d467081130d8220e463582a3232e33dc623d03f156100f6670811318a2469a011c10f1d3201644258c75007a34046268cb9004627ba01ecc5118ea212c01e85f523be1fc201ecc51021e00f44258cfd0d8234046238cfd00461114840806e994b0edc2a18c8d82aa152c1df875a900f18044034c7598ea10fc21c8d0a98eb34042228cfc98a333bc621c237135231d46468da1021e310c02c8c50991b09741278ca498a331d42aa854b18a2124263accc7185931464d482371886182c628910104ba093c6468ca50bda3684087800504160ce40be8c7498a309746284da1806e36826fdc60723b936862f682a30411330e0398cc299e704540874cc7998e3396002802f021d335e0d281a70ba2174c00f4cc7996608dc03f8cc38236043a659c5550a9632a2655c5550a96043c654c0510911326e018814e9903040c04345b7854e15540d0854308f6033a0b0c23d00dd03660f08797105a085410880d90b6e05843bb4c798b1e0702637c9d718bb27743b589c6814302844bf4c49886e37ea621c24304ba32e261fc84b1339307e87d89cb8faa0c0a4d5c0eb023926a62aa854b046e3b1c24349998576428c81d497b8bca180c8454975834222f60d181d49097212c45e91bb183d22f64258111021a30ca437c6010861212e0878051109630fc0888c5c909704140858c4889033374675843b19c9043e670810f0902310c425823704d6098c67586c110de337464e85f521f6177c841486f886e3372425c481235a133c74c4481821e0f1c1df81a703463a6424082cf2399120674c886f076e0f1c63c82a519c2069c0d18c6f0202311c4258693022226ac24086c11a01212e2aa854b0a8615446238291109521be2aa854b091232041db83c718f20a94670810f0aaa150c62191ad090211f4437843719d521be8d48111034221bc45e8119139625ec05389a8917b01ec03c89751332029c4c8486fa35204440d281a7003e21bc64d8291117a01f44334c9b8222069c0d18ca50d820464080869310ed21be0d281a7023221ba240c481076e0f1c63c82a519ad320674c85d1076e0f1c63c82a50902170c2aa854308fa19cc08783bf1902321634982ce9903069c0d191cc98f315542a5848919c2043c62181a7034a0794019801f0aaa152c0d181110232040424386930d8621ea637c10f162715542a588bf8232122245ec1a5034e22f445f801e821f338424091d519d617942aa83c7076e152c0878469185a46ec8ef848709121b1484782a523ae230c66e8aa9995e27be1219054821f043c61648c384ca133a251c0f10239043e087843919b9043e62191d519d612042aa83c7076e150c25181ed049e0a9423e8cdd211e043c67944a3998e475467584810aaa0f1c1db854b0a86154425182a51096230c11b8c2519363f0482b8c790a0e32ac2748fdb1625230e0878ca88947331c01191bb23aa33ac2aa854308fa3204461823704ca32cc020806f09461e32461c1a7034a07940d08c85151627bc461801f007207fc6378137155132161218259190a32ca640d1bb1b423202251c7eb094532068dd91d519d6320412c8cc304ca4182661c5550a8611f44cc811d0aaa152c4208487099e32ba640ccc3190241864208cae990343c47e08c6b02fa3202663c48123aa331c6754ca99952335e7ed908e998f0a342aa854b0a8611f48478486990b331c7e090f1190a05f46374c779952335c8788c7699a305f464446a9834a068401c86a898a309646684c41988232f4659906118a1477e0118c429937093c12c8c9aa3bb09a431851db8bca19cc2e3862ea3af10cc67586030c5d475661691d723a9476661691d7888a10fc67e51d598864754616483999ba20e464e51d5804646ec12e91a7a34e33728e9c5cf0ced20e60218838a0c3022c0829060a1f7094487d51d1808610ba8e7c63b1fe5473608c8100a39707fc15251c98b8e19da8e3cb81238b1d945c151c38f9e1fdc2184481890233ba8e0c5e70c5d12062408c42a37f10e46704481a34a0a541db83c7055615542a18481162946f639e8a928fab3eac3ea51bb8226043462451b986de40a28dbc7d7236b106c18351b38c0e08c28d8c6070d9546be15d85fb00820c0c3e48214a35b15542a58486a35746ac15f82b9197946ae2aa854b0a86154462882bb18c5326611c8eb4984f01f422b4c25984a08e41278c26984b32641218c24a35346a41288245193146a665282391971469e2fa87f0a34b310c2388ce0837b05740de47ed8af20f943f651a3814e06ca32ac6550cbe17628d0c5eb09ad467e07f8e50a33b1ce48cdc6410aad46662b0912682cf059c0b6801ea32f0d0c8bf5195850e0b4a8c9c42308f5464632e86530bb1463e37986f90bb146362c285871791462e2e485bd0e0942e62cc90b9092146262c3858914cd461e10d82d0a30b03ac245518387d61d2a8c0c4ad0a1e131a8afc58122bd40b68168344a2ff17bc10642d58a6e1312168c2d5077a0b428bec0f10d260b4a8bdc66308f5))) (q (q (ReplayFast.packedGroup 6 0x310291cc0531cae00240bc523780aa416a6dac0551b6948d6099834ca3e347c43e252338fbe1e82918c15713dd48be08181daa45b40a472b4f978502102c7cb522b81820a927b4c50f1ed148a60ad835ca44f1a3c36751f1a3e23052912c51917f1420e2bd9082a4471664204871f0ebd47c63b291f0a43744fc90d52218b1e3f3285cc05b2171487e063857f2179487686f84fea3e3040c8f8521ba2da122a909c10303b9422e09992128f8b422c60a46ef8f8a1bba90cc3c306991d7e347875ea42f0e6c5714f978d263e5a90ac3e523fd484e04e81aca4231da4609520f8cca3132906c7090cf61d52905c1f70551482634f8f65091546b68d684fea40f19948af52059ed605528d5d0a72356183416752038e124082900c59f1f3147fe331874c95530f4c55451fd8b3e47ee3478486a3f307ac8ea51f78e720a141e551bf818e46fa8fac40923e7167c7d151dd81f64772855c3ff03813d9607e90aa81f306941888f6481e703e407951f1a0aa305a8f7c27700aa09f28f6d003000a1caa8f5c40923d3167c3478fa2a3cf016c11851e58a1e2fe28f1c13f028a007a8f0c6ff0695477e1c98b9aa00f0f8c80351dd81ea007a5c9c3c3076a0f1c81940f381e6007a529cb9302ba294a8ecc3130dc925261a38349007208224a3c947129217628ebc4650c894756188801ea39b21443a051bf8afe06da830c71d20c146ee10e80f905a12a3617c82f3151946b62a68486a3570b3c8d382d2a0673dcc81983ca95e30b9c1798af0a35300dc84251a780b2416a8d1c68f0b3e10248ad875ea32f10347c7518386260f2a899c5c10b7a1ca2893c3cb1ee60a142ec51238846121a88acf6b1ff1444600b8178a20f0be41738a9aa2031b7c2ec50f38b3e1d5a876c055045943ae04a828aa14707fc154509f865a0f2a845c76f1825420e0a481b6a1031a742ec50618e2e176282acc4f03b540fe25884d6a0730f9c06382aaa01f1a5c2305001880e0f2a7fac1f7189a0d127f5c1631fb716340df4fc987c207dc626834c9f4334943644f5f8d0a1a2c2ec4d3b83ee09f2693c281054d3496343868d0bb1214e0278852859710dc1654c4982163122298c53105a9342e1228fa09a0f099487544818bc612020dec58d037934061ec91268f3b0f84899430d80ae427a0cfc0470f39048e0cf812283c7078c1864cb987b632e267ec5931f3133de2c98ea297470f7c5d14cf3809e4442675c053201932962f49106909b091442647ef809a1fba4bdc5a1194921ee2f6897a86670ccc43d4cdd8b02460a661c271222932f6206869d043e3dea65cc56b234532ce0a381b6995f159409c83df036132ae10d900e995316548794aa98ad62aa2652c40b01fe072a64ec15b1ebd324e34880d2991b05bc48d4c779f9206fa63ac3bd07620a9a62fc58d02ba06fa62bc4051a7531462d1840f0eb5313e34780d2989b0f0c1d981f7054d31061f09123068d2e8e2b681b2940f281c0518ba2987f01648004b138cda1d32565c5a503b52aa605181b2953f1034348875893df103c565497b806e0a8c106497784c2415a1d5c5eb239d0d8608b903886bf0d841d5835e90f7049c88248658aee117c82246719a4e08e469245f382ba057c52b4551953e0b9c561403d834a069c01e4481864a07ca165c04f0be5008e0118c2d1626339462881a5034e21ec087848103ce007c16589ef04d619c4432448190f6043c240843318a2068c61f84810866154243dc48108660154028855198a221ea240cce519660202165ccef189e15444bb8c5109020b2c675497792ee008c616497792ee15542a58ca920ea043a4bbc97718a215542a58433155225ec6728c411a02315c6268cb9091227be2aa854b19e627bc2434c4d98ae069c0d1804f0f06317c6798c4d0201315e02a805119721e0c62f4c419882330c62b4c4f8342069c6274c5799de06840d38cab189f0a8c0644c41995610cc62885550a96046c65482ca90f73374657878318ad0b2e0d381a51882007c2aa854b034633746708c9d0bea1b042ef861910f620c4338898b200632bc16584869883068c0f38e99187f400c1588cdd195e139e02784e6955325ec5548c51021e01cc03a8c3e955333bc017811b0aa125ee22b8977804632f42288c2c8fe309c4152467199c2042c62b45518342069c06486670195008e67780230aa210cc4bd455199ba15448ef8551004e3274677802312ee31440d081a7054619c40648caf0f06045c62b45518aa246b2338c2651b4115462a88cef004617942a5863b0d8a1fc43378671017e40644f78aa9022633824f7c1a703460b2c02c81008fe325dc2a88cef0fe215542a58c8c8fe306840d380cb0cda03222dcc0151fe915466778023021e005400985510c761b1430185b918ea18ec65245b999de008c2a885e50c761b147ed866e8aa3010c628884b00de1e24416878b021e107401185550a96150c2a889ef1882016c3f885b30b7217e46278c6319263fac045877b0242060c63b4cbd99de25ee4bd91ac988331048d5911093df212c087805913de1fc42fc8cbc98eb15542a58c750d45323608b848898eb03f42444c4d8562139a4bbd1ad004625dc3038005021e33bc2aa854b189a0b2c244497792ee32ba635c54b077e3e8a4bbc041000a043c0108cef0046314463591ad0c063134158897709ce) (ReplayFast.packedGroup 6 0x4bb282ccf8b26d2304a80eccdd20b2457a103c207203a11fa9b6c5791f961d2a9b5c2290d3e0b429b4cb5105be2c7a9b3c15d256e317a9b2c21b01e20b329b1c1a126c54d760ae925e94e34d749174a5394e2294a9b1c581240948a61fd92289efb17947be53538bde1c02993d32726a61762923c051248e02029b0c5ed04194d7e9aa929ea6bb484c94c92c50c8548ae0fc922aa58b103c0d0873507d64b129adc43319450de61b983a282570de40955359841600442e0831aa6af166c7d15355802e004408051019ed644042ab53538b72006c080535187621d2a88cd119040e1d1a961c1a30e6a3dcc961412b82564d3e370831aa69b0c2c8a1c3fb228546fe1f391be996715ec1f380c119653e7602d8f9ca69706dc87f82a4a5930ff49644a21826e2882844d089006200440a952ad87fa163c0ad92ad037d4b8e18592e286530f3c194534980720a929a3c87b04f94cce3db813326654d1625a8556a687087c98253418af641121add2dd1d990ace159835aa67f086c968533d902613aa99dc13b230148a63dc87e324514ce63339038a4530c2c1c89228a66f017c0cb53358b7a17b495353338fb60ca2998c39106514cbe06081b6a65b0fa41e5532b80b2400a994c2a50c7617b433752e387b24b8c97653278032004c0805257881e1cd40d18f7324ae3e02992c6a126450d761c8835ca4af196c92b4f7f9efe3402974c3d9026e4ba468050cd8a764332991c21b264310147bd531f89721b9242dc3fd25921c440af885a8e571cac5cd531d8e6e0c641e552c98b164b22510c13b14412c4e1f48b12a63707940f38276a5c704f49715319805e032a98bc31507094c563318746a62718b4368530584ee4c1413d53118db21c92987c57d0cc642f2986c57d0cc63a6a985c6d923161c92984cc57078632aa95ac693230d0b1695a87ac812b0b1404a53078f521eb43f387dd22c94c16019917ea6070a3c1d75301854a4bd62f692f4a5ff089c16652fd86ea0b3297dc31507954be601b92f78bd2082a97ac03304154bce8298c78a5e317a415452ef8ada34028d3c607234d4bb61ec8567027a06c27f5c3fb1fd54bae2de8700a307102c8c152e98f5a1f74193514382c616341ae9143037d4b9e3ee87b8a5cb179c38052e39efe0ca2969c009002201fa952c2ab054e4a4601b90d8a3e3006400580caa10300dc01a83449f33305c395c711180907f634b9080828b47c495292d32426040c0ed9291028a06841f2873308163dcc66e915f0b021bcc37c80ff0b423dac34c8f9925c219ca0a2ccdd0df21bcc1f2915f020647fc4a781a107ca1ccc2058f730b024644692821f0c46051416881b720621cac0fe8278a5c318f424852df800a053a96ec00f000a03327ccc5a11f314b6e00d800d01914b662c78403037d31e62018c78a5af188422b5225a44a2f828efd1df17994b562f485e7069548762cc921ca5a74a947c592bea5a303fc9684a7182be056c53852d18d260b42967c5cf0b8e1ca2948d29105de2b8a8cac2ef157d080e101834a828b4b3c0a2813f01e64654168822b003d4b3e0f481e7059d4b362329044a5670d149598208a597087c16852c98e221d52828c73920a11a6634c869f0bb14b1e0b58165003d460e07f897b05a6016c16647c58e6e460a169c2d3059a182c82d46438f8a2f3204ac0950c854afe95f8c14a58b3dcc2c081a122be495c31d80d2a58715f43a6865924ad4b0622f868f09194afe60b876517994af68449259036d4aee25784dca57312dc2ab4c7d98fa1dfa95bc7b9256b1e940ca52b3868a17bc1a452b18b3e209634790b2838f071c41252af88ca19da943c45f250d4a86187900095e32bc49508b3aa4cb16342879264a55b1ee43d28190a55721743aa52a98a32130c29b8472a54f09dc13e80551f3d4a965a891f125414a8e31f8672a5430b9c16e8b06a53f015c0b9529d80a201fa94dc59d03954a669468bcca52f15dc23d52958f5a4a4e3d28192a52347c458f528f8c1a1c92944c5eb0bce1b1a12acd531a9209546ad5287891a1a2c32a847a8f6309fc3d851ef816247bc00f51f1a3e2484c2c081a10e660f8408192890cb64a1c0ed840f1ee6495a943cbcd250e4a369088c16a517168c7b55289a3e2457c9095287a3e2481c9094c778b1a31da938c69524e1398e7318198a507159c9414fffa00600147ff5115838e05ac0b29114a50b159c1e99283827206c2940d16b0d3e007c11582d6a4ff014402a82cca4fb0f0c19882a6a4af1ccc62880d30b4618249025217a42e2f32883d10724ad496e1f08343054606da196c3e1065a496a93dc6650d9949e609c9180a4ef0f840ff922aa47b0f840ff923ca4eb182c35152738b3e3e8c3ad869520c149c634d918ea4df0f8437c866b0e91491630292450e4949b6058809aa4d7096412e82431da549a61208d54a4bf497c3dc4f6387be3d8a933d15923ae1762932c4ad18ed498e2cd9172a4c30c3c1c0525f8f4a065a8f8d1f1179949762f386d0a4b70a6c1e55259805e01fa92bcb3b05c62afa92ad1dd0ff149361f0924ca4a7014c0b952518b32121a927c3c3054946b62cc91aca49b08042f38346a4970144923807ea49318143925247800e04024a9c76112a549162e08630a4871f7c3d45241901a460291fc05302f148f601782a4a4771c243aa4c418402)) (q (ReplayFast.packedGroup 6 0xf0416783c5070232b463f8cc919b20d642748b2c991f0d543998735190f2e24633cb9f18c71d945d04c6183ca0f141e08381042a09ec2f48c550e721cdc2ec83c507820e046588cfb11f60d541ac8c7e98b733a4617843d19bd315639b873524912cb615d8b2c98a70e4c5e84b2b96422d4c16d8bd0917f0d54273c2bb165d0856273821519be10dc67144e7842a139c219803300a6154c2a488bf0101139e138826d19a6106c1388263197609b46698c8f06a60f041e48033042a10cc1e2838109ce0b3463082b91655139e028909c842b09c410a8d03042a09c42738263131632ea10ac4e71fba20b41368237042a314c62a8841190d31562fb90dd10823322629c263042a139c7ee8c7b21ea32d4026842c842b098c87a823709ce20b46298d09109a085410b82b118aa3f7411b882d2076085c1a88215056221342a987370a92150439a854f18b61cb430486ab18c5316e26f842f0d56316a62ac35104da319c3558c5498cf08dc273882d1fee1aac6334d0998a6098c2738fdd085a32d2629cc53009e337a629c2631a1209c42738fdd07920f0468782cf196a012462980530066046404086090e6e1cd42298d1189f21c8a687ccb50092314c08c8d13103d3426131826d09ce3f744168d091a1e32d40248c529a1f21340278c5a9a13343c11b8d1105624124027821306aa3422824c3c507820e0c65a81c302ee344e26f84289a230f141e083830d55343e664804f19591aae08c882089cf20c4136826304e208dc3558cd31976340c824827104c608dc13688310d5632ec68184e704e2344c6818263197608dc39b87350576344465183511eed1aae3558d0f056232c42738cde9a1f343c66250f58bea17dc65a4d0f8e721cd4687860921ea1a8a687ccb119f60d546518cde8d571aac87e8d0ea7a3177467c4fd985263f626d9c2931b65020e02a803304c6020a9e7c6030c1609e230dc5f70c354f3602684e908614bf61e192fca79704e41629282a793056c7e68391256d319622f8c64a78f00b42f181f4a5230cec94853c580a642820b0c02702c120f6300883ca78716349d953c19dfe1cf477d53bf8ade135c9dec5450b614eee02a8230a5bf004496f53b98c9e2a4a9dbc8170b5541362ad8585209a46029dac575036d136e2b7851d09b54ece7b19053037d4ec6680905318bd4ebe206875888c3196423053ad8cd21bdc3a753ab87b206c29d4c059236548463b59210989301246244b0d87a62c32807c289201d12060168480a74f179c6fd519987b2466298fc319263d4e961e380230c8e0edc15553a3804e3ad206cc04501b14e862cc848889a7015c269539f87fa2caa9cec25104723ba298ec1a5263931062f38c40a7374e6c0684b3187ee0fcc1f88b30a737005c0a7539987b606ca6a7c25b04b209346a7539787620e12586c3db16194e56007800501a149a69348ecf0486357a934c25924d14e4e2a48488a7230fd462f538f80b64032855c0d7215534860848105021634829c6c59909fd345e08981111a2d4e2e00780050191499e2ec828524cd4e261ed81b0a70f0f943a7538585ba2c3a9c1d13f0462101c0b587f8a703005c00480cc825304a40a7537f8472093c6ac537583ca4dd29bec5810e9d4dee2a48553090d2c361ef8b0ca1070f8c8414ac989662b224e0c31313814de61278eb4a543068c950526b857649aa9bbc3d303654dd60f482a6a6e717b433b4ddd85260a446ee45058bd6141433b53718bce17a41a3527d82ae13fa935c5fb1fcd2efe2af855b177d487e3888bc4a3ab205c52051d387a60f444fb51c98a2e144c5db51a59a3604446b1512787c249f2285cc0f0a163002892c3e5231e1d3a4dbc53b136d356e9358d5b048a096c6a94d5ba4d6356c1208d66a24315f423d5113829e4aca84fc5c123a540b61f191f906920d1c0f291e2931307944c44e9f919e21a416d8866919f0bcc17388ce817302e400f4ac986222b22599c5ed22252a862de91c8952f2a8416d8a9293831bd47fd49b1800e001408044d189a244824cbc99713620be41718b329363270417089b0932f265c54b82e7156d396e1a5834907c208225d9c3e1224d29065d88b0b197228424fcc1f70ced26260f3827487ab4694677425f87c2449212bc3e1205909561dd83b10699094e4d18a4084970f4c1e883d513f109263da81be848f0cd484f423f8e6a0c3c72d423d847a0924123823f04ae0952124c23d04be092412a42479a96092c74b423d848e08f411d825304a908f6769823d1acd091e7558e9f048e353a4c1c98313112bbe1e183b50699269e02b805924c126464c889a6950b157c2ae8bb2946b3dcc8ea83ca9313290c52382dd1311269e54289a7146a2a1a542caef152a0bbc4d74991950a264251cc5c90b7a1bfa51bc667243d26de29f8486930b26dc170899e9303260451c82e705f228da4c0c98513120b844c04a39948e0b8c51c4a419472291c16c8a4293074dc452082e713054dc616d82f313094dbe2c481c0a6d3145c5de4a3585b20b744ca49a3934628dc16d8a3493470b841768a409327144c28b8bf6932326444d182ed13252a1617982e705f22a12961c51317894446007911093230b6c1708990934f0b8c16c89a69f8b103c9614eb18af2167c7e287471f023f2c1d8869b1f453abe75787531d614c1e0cd813d260e) (q (ReplayFast.packedGroup 6 0x10cc00a800d01020c040cf861704d63b6411b8119023638247ad8dc88603067c30b826b1db209c48588237117e10cc2d987790206046408d8e091b920ae414887d521c9067e10a8617086a23141358edb0c02085421a8617118a09ac76d8271216210cc00a800d010208dc45f86170206046408d8e0b1b960ae40cf82910f920c02482c425147523ee2f08fd8917f085430b88c5119a09cc20d88be919b233479084411e39233621d84351e5922fe77a84351de5085630b88c51e3e22fc13982151ded232e2b988c98b2216c23eac7d50601231630b8433002a003404248c18522378a45fcf2b086e3cda420c5fd279920f641b89050ed6258241bc773106d1fde2cd85568c2f185c3fb45d58ba2172c2e185d5107a251c4a98950907b20f43b3876312b920f64b0876d12e520de3b389129047172c31747f79ae63cac21c8f1e8fdf15c48c947e98b26448a30bc6171ade10d46b847cf87c207dc90c8f6e8f070c3c1f091528ef3005400680808e1b108c8fd46c18146446a340c4230b421a02359c7ad101e1312340c0ef0911192621189310932167c8fd89588c371cd42ca8f6a8c2f110c21e8f1c8c2b0da485f45f58b7a171c33945ef827604dc4f845db955604e44f54549849a3c2a2a0cf8122be15cc0ec447b8d6242a2214c1a903b10dce29185b086a7126c5f841e183c2337a10ac41b1215081608a925883c311ec39c8733040a33b42f481e10d0233c20f0d37b0f9e191c1028ced0bd2085439c83c90e6e0ee40f286030bb2003410482ab042a081467685e90e6e1ce430184cf196216e40f08243185e045475b420599c607841a985f5040a31641ab87f7106e0d4c12d825d0d823314617808927a21852102c5f519c607841a9821504b6097412286c1198a30bc658803300a2022482b93d119f618544188fdd08521fbc26f8c831cae0dbc41141e188f60d4c10a8ce303c231b487f837319da17d49e88205188a368467886b30c3220c47ee835706c231621abc0492159081604e8373042a078463690ff0072338c1a98111040a0ce41ab828d052a45a4678437388f60d4c10a87390e6607942f487e919e221043374357998a33e46718ced0bea1b0455891b710690786671847b06a6085439c873303ca07846788da10bda19dc3378c45051a0d5c4208ced08ae4dec08886a50e6e1ccc2a48373119615044cf454982221cdc39a88cd134215068e78cb10f06046462c43738eca3fa418343578e661cd45688ad30eca2ada0f0c13319c611ec1a982150e721cdc399873503ca191c3f48ced0bea176c359861910620d5c4608ad1158a2b343288a890d960dcc30d8ff319f60784658437386a608542a087330a9e17bc10084dd0c2e33e21abc7e906a6114c22b86490b7a152467d837306ae32c21b9d0c106e633140bf8c828a931fa467685db0bea0d4c67186b30c3220c423d82150aa61524399873503c24dec65884cf091119263f48ced0bb617d41a98ce30d661864418864708f6085439c87370e661cd44628cfb26f6078465888bf1fe507867ee882d083a0784827883d0e1a1c443bc8aed0c922b62462c7e919da176c67187390e6e079446285d90c1a182465882cb19e923163f48ced19c61acc3238215117f1b4446247e986a608540f285e90fd21ce439b88c10bb2180c9bd47e98bd2338c10a87390e6e079435d87e915c9213639b87330dfd210639c8737159e1fa631088c90bb11a0633786c526f519f625687e92301186e7ee87390e6e23042ec860d108232c230bcad1158e1bac55345f780721a021a9c35319be30bc21c8ce288f708542a9854108fa368423d45dd9b421b321a9c35300a21f3a1a9c433042a4342102c21507920ee4102820b0bda0aaa10accdf042a30bc1a9826519da0d4c13085dd19890dce27c83728bbb177467c818f0312060c6748c6d190613547d345dd846e10fc2fa8043188d0dce39b87350c1a1c8a1a9ccb10cfa085430d8353046e17dc2ee8831105a213461086171fba0dcc61e9037184630c402790e1117d185e8278c3086e7185c1a88373204a308a30bc7370e6a3ddc618902b1871177630d821506a619f42fb823711f6185c2ee89cd187523ee3608c348c3719f430d8445087e33fa30dc3530e6e1ccc47d867d0c3620c44c58cde8f671ecc0d7461ba7a208dc30d49cd8e6e1ccc47dc33b26a522fe1a890648f9f154c9c9467d86a609bc67643578e6e1cd4391872509be0d44273435386a6085413d4353998a0d4c302835686b32e341c98ba686af0f141e083831962323c67d435383ca17a41ab8cc506a6085439c87370bb20d6466f44e7966a20f21acc2370e6e1cd4658860106b233ec391872509be13e41a88c5b209e410c8e8435986b232c21abc357198a0d4c10a81e5186e17a42738c2907920f041e286050c060e0c61e82cf117e30e2273cc3118521ce439b87350bb2139c61e867d1a22316a33ec601009e08dc39b87350e46273439244e798520d661e083c50e120d541c188fa86af0854308827a86a70f141e08381042a08dc1e485490a9e09ec62a8c610be2188c30182cf0a0e0d5c66d8cc1192e34541a984e686af00fc1e083c507020d641ab83c907820b3c65a88bf1a090d5e1e483c1059e1cd43e78c7b197e0d5c2748b2f173219f45ca47cf9fee0d543e787f7279a139c64a43598792) (ReplayFast.packedGroup 6 0x33a638d8c7e99c70e3c9714cdf84363eda66dcd211a2e34b40868d9099b333646a18e6f0312385a66cccd91a6a060c7194cd982fe05f46b14cd3801e00140654cc58b324062660c66d207132fe39785650f3d32ee2b5813911ba1ebc3d68803101e0b5616a847488c31edc3d5928485130a242304cb58ac64aa2658c5e71f1132b638d87150bb1325e91f80091fad32562c490aa98ab460462a8c5e907b0a0441e4c8f85023e3c41ec2cd1ee220f41524c83850202c407b916a98ff166c3ab4c7b87ea31b695b81be98c30f943a54c5b8b2a15cc3ad8c451f4523362b3813d119931660ae926498ab203c3dc46958d361a542ec42a185360a841e548438c0a1b842ec467f8cfe1b543df88430e2521d65388874988f090c81d4c458c123e0431d815488fb030c23e448d8b22434a124c589049216aa19fc59f08ca1a54246429f806e0a7c19f917e801b00348164bb3801a2eca61ec00d24cd30ee0069124987300348fc4a35801a28d261bc00d26d930c600691e2985f00347584c29801a4b1a34cc00d0d3107f600681fc984700349384c21801a4a1a60fc00d25012e660068f5e9727003492a4b35801a47ba597c00d24e52cb60068f6495db00348ee4ad9801a4822079c00d01e52b4e006903295a300345c94acd801a4182563c00d22b52b1600691a2956f00348e743ab801a0eaa558c00d22b12aae0068d24954f00347d04167801a059a51dc00d23211956006865493e300348c749eb801a3e4a4e6c00d229d25be006913c89a700342694969801a3fe24aec00d1fe525660068fca82ab00340aa45d9801a176200fc00d003d254e21b8de706ad253e01c8ebe842b00cc10a49198232070c9234913a0960e14116490f821603720b0c04102c1242e0408031036d075e0eb8d0c91030414440490580623f5a474c5bd0e45135e257851d09ad237609c81ae916f00342028281061e20ac07c81a7274a420400f89a725fd22861e183b5068922061288291183d02e600680af017117be55683971585176e2f785da907b00342f691ce807b003401e810e906f0024813482397ea1dac5d847ef9e7237342388f2a8b973d849c8400d801a172c4a747e9881644722e5c5cb13991f562048fa28cdf02ec152464987b64a0a30fc61f1d5a09646a8461f849a093c6b4461b8806317a30bc61f0ba3093412882391da5170e08b848a85830b0430a41d783c20a4c75a419f886e11146b7400d801a1fa200dd37f1d6900362e8894f001a185c00d873b0c91006e2e8894f001a067c00d85ad1045006e2e8894f001a185c337400d83ae00342e8894f0fde170c2b886470046186c00d466f8cde243a324c6490cde244a324c7651215006e337890a801b242c324800d0cdd00561dc83c903c20a92006c5d1129e067c2d685af03ae0054006801b0e6645047b580d1021d1c3674b82431a95192634781d68bab313c0ea4531895a04e429887d88ba3075c2e5c91912161dac4b7442389d2350a0ebc42303ae1cd42ea85cb0afa448432389528b97172c2e845d583ae172c2ea8649129d1a060ae899e8ba317444a745d583ae17542cf8617129e208c2e8c6810ba22572340c76d12b117562ea868103ae1a840eb85cb13d6253c284870d114222dc2b085890b551c362cf8423091203544138f6111d222dc1ff936e8bab22040eb86a111d20bac4ac45d18eda25a22e5c1d713d6172c2d789048b9716542118489002a1c3408b85af021e186a212c0bf1f49075e4ac81d7084a164c2b887ef0c8e008c7b586c319c510964a78767084a040c0eb85d514760bdc46e44258b9617443518423110203c42448593106e253a0ebc42503ae164c41e894e83af172c2e886a30846122407887330faa3dac2b9882313e2075a544c1e107920ee41534a3b884615fc063847c93e3108c2d080ff091127ae0cf89cd129d175621185d50afa2c4c96d847c939b242c3b989589343062470c48178ac2205a4cfc3d32795262e18792b2887f10fc6b84973a50604e473149618a261ed49c849538046426a4a8c3e91f0124160d189048a9309442a4494782ba3a12498c62d010124a609d93c8902f16ac40b91988f6b1ed42d5492187fe4ec248ec1370329246621191fc922b13540db49058e6a4a2a47ec66322bd23861f486650e91236e1f4912e8b8715f42e148cda5da44e426348c5a722057495b48bf817a420a455c6651a4d22562bf80bd036d22161f581b690471ccc0d085811ed51de6626879c8e1b0054211801b0b3e3e2c7f1419f9216067c3bc85950e191de62d9866f92de1d944b445c3884645ea2d9c57321290856138820a833f067c2c982150ba2170c00a800d00361de422a8cf70b6215cc2ba866f019601fc13882a90b66257444282f711b516ce4ac876f121510962d9895d084a25ca3bcc5c3104608520cfc593033e17442e5842309121fa407886a30f92046422a8779124121c62b593b08fab00540068ffd021d1f262b988908ef324a43b788fc8c2f06842ba861a884b1d844b4421588a6067c47e8593042a15d42d84215833e108c2c98489112a085443881d5038625ec17388e0842b0f4c06a8593033e10940e8811711563e941fa89150ad608543d48f61272206ec93e891c842b067c0d89283026608522d9c9590ec225ba180c59109fd08564828918833f085446688c50c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x174c2e685c50bae3b4c00993271ebf1a3c2454f398372149a4a5c3e50e09004e0e9801291df241c477894a9b47368c483487d90fa241a1b9c56f06e53b4e0e780129d7f1a3c9004eb1881622ba74fc1fb1a4d3a5e2b790949d0b44fc8b887569caf1b3c31d86d09ca707fc61c4de784f600cc13b437b86f60dd41e54de3824201143bb4003808a022c0014dc3862a45ba4e5c8fb0526272a0b0c11302c23fc44214d958a8e15147e8908b1f1931962588c649acb216441084fe9aa7165c0ea4d2d8af2343a692c3eb26f9343e2f385e50e8d342619d90d882f3002400281789a0f00cc864436386de0d8c0984d0595d22b0c3b78ae48a93152475a4c8f880a0a0416682270e660fa464789cd034a4bea647c3e90e66101414093a51f72323a67fce3502fa3592150c1e1054111f62bf847c91bb159c46e494f83c2253a67ac3bb25f92506267894099bf10149b24c4783c2341a620c1e11d7d30f62b78de29087010462341eb83d6210a60fc6c51ef9123628e848c89af15bc26b4357886e0d5a5d1c57d27592cd619293c691cb0ef447242158bd20852597c3db260d2b660608b3495a31ccc90249898e664d8a4b5c5cd183d25961e3911492bf17a46fd495587ce4d2a4a0c60b270524f65cc8c3c9243179499a432d83c20cb2488c5cd15b1240e2f28c40848f078412348f187d2495a475c409165d23961e48ad08513166c7e182891959238e2cd8cad0eb5235618b86e4919f12bc28f938c917b43fc15448b3a14e1a841448acc912f0a0499c487787d2225a434c86905ce0ba443b48af8e664cb2455c40d079519be1f3866e8e1b1c3411c824f1aa50ca61c7830b0651225e332937490eb0fa44554019915e225c1f48019020607a40f288750cca0ab48af8d0e915f225c1f48c85020600640ed4875915e040c43a48af92be24443b38902803300648a088968033241c00c8d09115e103444548af920e0bfc17388e290cf0cf41d14019920e00648a088670762040c46a4867803245040818733117a3dcc08181d50816233a00cc1030017002c00c88af10ce349406548af83d2079443383e90549222e4b5876912a91c7e1e9856b0361136e4578c5f127900761f08344802722cc00984db003a1c7c43e401d8b8a002c00e85d703ca053c8f044db802622cc26d88eb1f9e21f226dc5c5001600742eb8701029a136c696888a802722cc43e8fcf074622cc43e8fcf001600744728d15029e262400983a491cb17142eb8d150dfd22ce44e887d12ca22cc6278da29167368c681856d03d207944a088b311ca4e4449087b711e21eac5d1809d05b63db446b488b911638f24c4c1eb03ca426249ac4ad1199172e2e587a891ef0e7c66f48d591aa3a7a43eccff12d51c7e2b7851d112105ce43e801303a6252c009817319ea17142eb87010e3e0e8c68484091bce241a0b9c173120d2346316922682e721f400981d302e626222a0c5891f9905ce46b81e703ca21f438f8cf5066e004c19e8581036e046c13c8117039a22542e985c522be19cc2a088d0802721f467a871f0016004c00e80191a0a241c46b889d1ca60e7c19e83370df623dc49a813905ea0b6c4aa88e523fe370c068892d116605cc053815b1b29394e483838d0746394c44e88f1026e241c0f488b303b20fd472b894105ea0b6c9d888c512aa23942b58509125a315c08b8d0c9a0b241c46b89650ee234144a54c858346321272bc5c50bae3454382487d912e21f267accf5120e225c46b887d1ca7370c4684e198afa4c5267ac907112e1c7c46b887d19ea34144b2857303ce07a40f287470e960ec41f283a305ea0b6c4aa88e518ae0b3c08c86c504f1345628e8d149a0b34143b2896b1a06234267ac94b03b2337467a4dc383ce07a42058dc292bf1dcc3b5895e9bcf1dac4b54da392ca34163b7895499f30f8c9da4c858e6a103c7b9498999ea252a477c77312a9225e4c489069117222c44b88ee93130bcc46b492399f2252a476c40d11ab079c0f48c848e3f241c38f898911aa01f449148d593124c6c0058013010221f431688d48e3f235c4c4800b002610cc040811903ce07a438f890711da071416688d091db262400580130866020408c81e9003a05cc62b88d185b6239238fc9890016004c21980810232046c38f88d1120d22162c088848a83079c0f482d1059a1b141d8854091a3079c1c381e903ca23dc1c982db11a223940ad82cd081622ca38fc9890016004c21980810232046c2e6931b0b8a18bc0f381eb11da0e04682871f0762101c483896b0eca25942a088f38d8a122a476c5cd0bae1c944f7890703ca22cc47b839302b6234672982911b45219e46888d510ce0bd443b48d190d6240c17b88d091d723b4475839711e5378e29190949a5b259469688f09b8703b41664d919d5a0a446e14d2d8dd624d2692c66d07d24dd244bc137112d235617982ff11a9348638891429a2f1c441ae4d158ade2322445c1390276222a689cd331c7e10e47204d118a3225ca687c00b0032032458991f09a1b15cc7518663229123b61c8839311d934260d0873307d63dca682c5cd03ce175c0f58381070e10243914d038b2a45e267fc76512c933ee1d8838099f3241c67ac77112c90d76185835c99e30e3c9a646458ca633c47d1853b0a8e3e041da864499e30ec41de8f810a7e1912676cacd1f7d) (ReplayFast.packedGroup 6 0x35ca2c1c449035215642c181cf03a214644958d530ae61d944934583889214e62ac8917039e074444c86c110e51126452873107ee11242c188ad0b1e14e43fd88728a730674210841f03a622642b587d90a721ea40c0871e8ff7156448b81a90d82006444c4583917615643fd858f0b06146444947fb8a3222a22c1c3d30336158c3988421083e1f643d49282889322941fb87311146160c49988b10b1e3b4c2b18421083e06743ec880b098a1fec2ac891f083a074c29c817d10f2125c2244583914a06a42c188ad11a622642ac891703a621cc24b841d1e85234e2c7819d0e62108420f856b0fb21ea465c88d322821d9449c45838ac622940d488b51ed6160c3b28966914b24ec45d88a51eca156428c892a917715d444dc1a92129160e2ba819d0842107c66e86e70986339c40587d90b0616c20d4c509185e239c0d489451136316c45d489b835230bc6a488e7185e06a44a2855912561424360888718b6074445d41a991ce14244a18c5b0352313c45a41a991461424473893f0ab2247c0d4889b0d8221e40e88c5b11611b0624b86c099db10740358448835306a447385091286316c67648e7985e25b47c6859122f23db443f82e711cd3e3e66e915f0bd6194c56290209f1b228c4ab4f6d8a3a24dc7b681d3113d3db62848f649ed73dac44f4ed39f1a226a431ced310c530be7b68c2e9f1b3d944994f899eca224a617c559116a24940e8887f092e1b046174f6d8e6214242c787651eda24dc28e8c5b12853db60ce85091146108420f85630fb21ea440584c30dce255c4b3914119ba236465c889e91471da43b7896712da228c1f58df305d2239a451cf6d113e228c2848c5b128614747b54c5b8b1a316c7e393909edb3db445a81cf03a20bfc4314f6d916a3db40e8887e91471dbc3b488a312d93df6053911b1971228e2ac85950f92249c2d8856f127214644514df3881a2aaa451c8a31eca24e26a4c1cf114915666f98d490ab23df42d988b89efb165c6f98f731a92259a7b9c5730b613db624e86c09aa7354c2d84df3921214242918df31ed724dc7b2c4210d653b4e21088730d67159c09c86b3250937ce2ac8cec9a93156445a89091a921dbc4ab8c4f12d935263b2890899db22d4617c1cf113d2056617881509d5331e4018478997f44e49414c8f87d62aaa360c41f155215ac36045598ab215cc66345598ab2259c61e8943126e16340ce8421083e143c65f8d488ab3323c4b3872f0b2216c429e8559271a055c67684030b1e14e2676cc8f19da34546f9893a99db16442d8885919da046422a4df3991e16442d8885901aa14f49c681570aea259c44f8caf0f523d840dd83ff11ce3e2c4b64539833a108420f85390f7a06fa6b2c58f0ea9352640a8c5a99db42547c58fcf0a7a3592663cc8f212932b6210841d02c613ac40d87bd1fd5323e29085090842323c40689430b1a316c40d87bd272232b46638ced12da352444785671b4704e42624d498b1a316c40d87bd07d62aac683c3ef18bd33b62c68c5b10361ef430d4cc78a42148c4a185090b1a316c40d87bd27222402656c5210a46323c4a185090b1a316c40d87bd272224040ce8421083e32fc4864c8f8a42323c2c68942991f20542848c5b128532162048aaa98b7108420e815d09d5132e034839903311326264852f099531160da934902a51d7e2cf875e8ec74afc3b18c3b8ee21dac60e4763a57e1d8c5ea42478532091a079c0f303951d8e3b18bd6986f0a041d98315054e3dc401b801e986315ec2eb84dc86bb3404921835c985f107c210879e985310148bb4c2587220e4c5b34c2396f62fe43758c14984308ec7fb4b998bca18ca272c68f24f5138627284e11cd92e4e01c92f696d710347bd4b2d8b2642ca50ace6d1cf2138473849ff93fe04dc09d8a1493ff27fc09c8b6a95db18ec97042118572011c1084ad9864a1bbe37781f295a3098c6834acd8bd618f40f4400b8016323a471c00b11c50a2600582889167002c4594ac7801633b234ac00b0d292b160058cac9563002c6224aab8016316a45bc00b116d02e600580b8927b002c49e4aa7801630ea51dc00b220127c60058c3693d7002c6184989801626224e6c00b185d25be0058c288d33002c34c41fd801607f24acc00b184524b60058c209247002c5cc490780162e4a477c00b15b123ae00588ea91db002c59648d780162bb2079c00b01e5231e0058acc913b002c563488b80162b4243ec00b158921de0058ab090d7002c555486980162a9a0b3c00b02cd19c60058a3a8cab002c32a45d9801627c22ebc00b13d5174e00589cc8b9b002c4b744d38016134a2e2c00b12b10556005815483d3002c2ec401f8016007a0f3c2a10411079682e874a8027046c152400b920e174c009800b046e17342e281e703d207943188617074e0e9444583e5047e331c61245d3802621dc46b800b05da241a26dc6710486093c6f94173848209346a440198aea4252005c8c702e6004c399801910ee0fa447793750c8e008c7b985d3081a002c0e9886910d5002e463817300260fa443b85d3190a07940f482a5013a4dd43238b13125a079c005811b022e136c13c45d39116241a26dc5cd0b8a18bc39980231ee60fbc47785950f921484244845d120e22742b593770f521ebc7b0880309b61b0c23b4013924621f46d1890711da)) (q (ReplayFast.packedGroup 6 0x4f44fd50258b4a1d8c7fecfc9189e2b2a7fcc30b026e4cc2223c4471ae13fde28d8248913f145c44f4ff5838a48727e4cfc9138e3fce3b989d88edb1db47f8c7730ee230627f4c69b19d13f267e48fcb1f163f8e5e88fd985d62cfa3b6cbd10eda2f527e5cbd70ece2f424acc95919ba457c674865b0bb13f2656587710ed61dcc2d281dd18324b1460d4fc381a6314438a86949f73166c8bc4fa7924642ca7d0c3e11fe93e4e30284589f232b1463f4a9d85fe0b9c17c8a9c9f1b1a0c5624aa78afa2a9a445c1fd0511205640a888a9f130fa429e84b50e962ddc7c04f7d8bd218ba758c2811d613db65d880a31421331e66389d29373069495c497d8e0a1b6c27e4839907225f409b89b8850b0a1415548ab8e6a0a044554ed19ac6090c76847d98afe1f627b5c68f136d3d9686f85069e87196c2df8d2492b316041f389590d3634944868ab110d9354e6a98c25171125964b28a6e86a712841a94ed385fe3a5e1738b529aa730946a9417182e205a400f4de38d1e4084674871510ee24f4364c6290d91354e1cb8b5a9a930e4c5cf4ced96ce2f543758bbc99cf128424d8bae998f276c37589ba99830c3c1c545b98e421c642dc42cb8bbe0b2a21fcf2d087e3c7265dc3f7195b10049cf40f3881603ca5d1c2811745316e0188884986f054c00f80b111090ab614282ac985f12d43724ba387ce48aa493c0b1124d2dde3358704967319947b849718a2e30024b6c315115d259e14082a492cb1bac526495b93a212644ec49578c0a05524a6c011000a054a4a2c68b0d9d250e00b812721f124fe4c98c0492771be437986711273248c471c6210d9d22ce5e288bb11c622cc8a089d505e62c7249bc6050d9d24ce37985d912464b5c245903100a2121c442846713d52116422822915a5238e4718c0691f32ac416b48e3978a23e43b488e2925f0e7c393492d8ed2303a47cc8f913a922ce4598c049203117c7ea892c916724040ee88bb13aa2f143b588e30b02236c459492b862a0e2a493c0c1003d249618a801e923f3e2c59c49178276065236fc6df025a12ea486c66b0cb607a2484d2c503b524064ea8a711202229645287730ed6302a480c1db03ba4b1445d48ff880a458a47cc8f916720bfc5a548f985ce0bac5e148f58aae1b8c25d45bb8f0216ea473c40d23d122ee45d8c0c847b021c11e48e39f16303a46fc39716ed236639b8fb8917722ec5e28f8b1191234e3bb87be917722ec5e240c38186378a001c0c300051dde06187768b77030c2dd478181861e023bdc0c30ef523263b28c0e91772d3417389d491731dbc3b28c0a916b1dbc60348b3963a0b745a648b18d262cb2456c0a3092e146465d48a987f6056c453c13927650f2620387f9114e25bc2a983c924d9229e4b7896508ce49b2452cbc90ece2f0a451d0532331227e0ad82489137056c5cb489990ee30da159c7b70f721dfc3f182b291270fa45554891a4523f32447c40b1f212236470866524de1bcc491893d0c421b1a444c2811981221e55884fc8ab3166c1d883b71f46467447144e58b3612bc2bc87330e8e3e0437b83b1076e238c8cd8fa288931c2488144218c4e1b42061c90901861564224876b23d225b220fc5790b8a1d1a061c55908921a941d889090ee21dac4b3896d0842103c204892f116a23e42c480c30b5232b43228942818715643b5896d0ee2259c0618561083e13947be88d88c8b1a3c8108ce90c8a26dc0aa4883814e21fe66387ae90f319c43664873a6a247a2436c4b523b1218e39a8fa318d60ec44458557102b18f47c041a98d061912061c1a901862532405c45f24a11fee0e1848a8fb316740d0845f198a155c23e84b711ad11d61f380bb036d030e061889e875b18142af863081870eb423a87fa816702cc061801e8abf179c2f28d2488eb0eb423a87d90a26259c4b6855f12851fee28b8936875b0eb42ac87d98ed624223dec4af0af61bec0a484dc8d83055c28345838e4217121d6c3ad0ab113ae2c092ba875b227c27583ad12ce25b448487731f1e255a2afc44922be337432985c50a731a2467443ad875a250a275c55908eb1dc448440e181ce038400f444992121dcc4ab441d912a076a1d6c89f0ab210741d64421a3fe255a1d6c559075a05740d481db0206229c3b8842111710eb629c8559113e06a41d6810303b6107648487710ee61dac20e92c512d910764ad8c4f12e10eb61d6889f083a108623a876b116a07349628886883b10743b88474883b22e40e68882875b1074210858509d6206c3de819d18b606fc7f583ad089215742af888f120206fc1ff92d912da243447a88df11fe0fac5d188b28ab306a44a64539897a137c20e8f1f0352149223ac8a7039a21b2107c20f06bd11ce83a908d110906a60d489088893108420e8814835306a428484490ab224940e881d3116a11cc68a8f6a835311240d4892f0ae2156449281d1116a2324239c94308e6316a224c1a9125e11249868967165a1a3c3b2896c889321fc17f8956835306a422484750aea224223ac4750ade226a23ac8a308ea156448f89330a323b4a23ac4490352165434789b70b6111260d48e97089111ce28a8942889311242c181a90ab2108420f81cf03a214e443185631f121b0424b806b19da1ff4400880d08e611d426184c50c8e02943738133027622244468fc9010e) (ReplayFast.packedGroup 6 0x4cc5fd9285027628b45be8cdd22be22144ac86f30bea2b3408b93a0986310041ae84990936169461886ab0ed630c46278c5d16ae03bc44fc859113d30c63b58ff31862306a656c3f307ea2922618cc510b3203bc24489ef08ce13e40b3807908a92e960d483e50f7a176429e87490cba19c456291d8950b1dc45f9440197620d742008493174d100620085a50ec6166420088870ed9233e4f58117036d226620188988f631db42d286ab989e1d8a28dc137276513962cc8f6488031394411835d09262e9c1ae85a9150a13943d8851b174a457c329858119ba068432e8933219215342cc9189167e298c20088990f4230c4467851f0b8a408c34587211f261aac2454c318b02236c5858b67167e457c32e8cdd177a1c1409d86d90a0e055c16c81931586017c5d7c62d08ad2e962728bd69267457c329865d0b02236c66e859912652a163d88f74913316647b08857038206fc06a81570916437c33d923b0a0d1ec6272882306ba139424d8c5d01de32340e684e50a3616740d188590916437c46d919d0d161ef45eb8731195a2cfc5c48a1116ce2c2c520819b0f611ef61f285d90e95146e7e584e58a3622641ae84e517a1146e627835d081e339c62884e5175e27142498ba501de1fe47e1885909f2343c22944e589322ec21aec4e50a361dc45aa851b0ed613945ab851b0ee613941ae85a5105e2d4a28dcb3f09cb0d742d287bd09ca1d8c272877114fe3f3c2cd83f30ee21db45f98b9f0aba056c124851b17ca221e34790211eb22b14313922689cb1dcc3b584e515021dcc3b588231836221c4b8c579113f236c7fe48878aba1dac2c483f3180225c412485ab02ae209c4148f610f56070494280d5146215662c083eb2245139644383f3113e12bc2bc84e50fda2a140d4865d0ab240942e489f0950b16247e7859b17e22e745be855d02b6224412487090a1213f244fc5a5110e3f3c1f99081105e2e7444f8bfa910f16944178a788f7b1ef4542835d0b4a298c3b1876d07fe3f3c88d81a11712056c124851b26d22e9c257857b0fee1a3c81088cf2086119c674848b0e2a07a49af80eb251230c23dec35d223a1ef45eb83ff10463f2c2cc8f750b020fac66e915f0ca644ac284851b26d22e9c25785c5110e238a895c3eb0b0215742c482490b56055c4138f6118f2035489151258d161712891c5990916437c5588506a23f32e458747bd976244741ff855d224606842c08cdd22be17ac3de855d1f9e0ffc2c48b8916ce056c44890c904921c24284907c8f7b3f3c3de9369223d448e7e7858922464da45c48a110fda3f344518b66a24715747e783ff223f09240ad8b88a23b0d74531511b86ba3dd288ac6f90de6248c24548998b4a20be34781a90b3631fc9ab8ce9076226240ec435d8b4a0d743b18c4f0ed9160e0778f5e86bb160c1ae882f0ed62d5a417c58306ba169444c876b01de20bc7fec2db164920be3b58773105e306a1aec583189e0d74666c77316a50d7688a80ef13de055c64681cd189e160c1f987731f8631445168b9d0e121584595835d24de2df22c1cb3f0b0644542d288999ffa31ba2c1c58301de0734646889910461574508819b22361fb46a983a315ea33343d4911f08022e24585911d16cd447e0cd8b8b161e2da41fc911d84fe0f6c88f511b904615749b48bd70b0e47542d5489981de07347e18c5101a627bc5d884f909f6157488d88990af246844e64899991a0e8c6a989ef18a213e49b488991c05446e1f288591561160e7e480ef0b063f2c417c85911b5160e7e480ef0b3a20bc47844eb8b0212bc2eb90430a0e160c2755115a58a43a257accb91a022bd244cc70901aa27bc0ab84f91132145c78447b187b20c2c3d8510187ca1be43a450fd82722d827fecfc91ffa43e658590f585ba2cfa872c5a50ec53ff67fe876b05ce2d5a870c7730ed6306a484c5a50eda24240ee50dda70a2d02869c9eb110943461068039006e221262dc02f18b543262cc904522553b2e13b8ecb04f50c5e140831685a74d6416950bfa0ea1b4285ac0330062228491e422d845a166485a836f0a0d42e69ce8eb4a0871ce4966503b8c1240ea142c1e9121a0a122afc55f0c5d40de8df80c7206d33ce8218cf2a1571ccc8af8581215508be117913f236142c63339312a15b492c245505d8bf210c48218842a0571c64390902a8a07417428150ab83ca2432854c62903d1427631d86030d8a1a8a84dc5eb069942661ec897289b7042c26d508b8146372a44cca2517222dd45a383f906b90c5e1138317007a0f2a18bc31704522262822c733208940ae1b3902aa08b15e482247f78e6a1fda840c55d0ab62faa83ac5e525e138061e1813112d1041670081051b7918de2e08636a0cb38040848d62a0c34c7c49e505d896a1c927bec1f711423dba46ac4b511a9370e49381b502d305a46e148d58e322352768c27b1efa09d2120ced104b2090282bc60324a1412602c805104f520fe2de883e9f5306947d44d419a820aa264accd31d9908b68b6913f045a45c485c47b58b121ed464a424184823562743c1b519b136167238d8502fa3a1a81dd19d0d4540e6301848aa06f0a9481885f6a0674d544d88152a0630aac2f682a4a05b007c493809aa05747dc0f450278ee2276a812c1a9158a07a43448c7e9f9340947e4866522be43a209ecb29168e))) (q (q (ReplayFast.packedGroup 6 0x409c81086970e1231645ff44998aba30343608a7e867f30ec0ca42d9832a30ec124cc4f1ee908d61cb891c832b06541248235149e4b147e54235832a07045278937046a1d9c24c82d9142212642ae891f0b0a144c2d588290f56203457a8cb91b461fb458142d98aba22948c693b7163108d649b8a4f049206542ae81c1141e2f0c58485850a2632e43d487ab102620a42d5849b138a03bc7e580d318a23e2c19f89ef0e1208d459e81571ed22eec4e6908f0ce60b6489985ed202a2b0249bca4f049206540e08b05093228442ae8fcb11e215e48e48bc50b0a16ac414880d1b462ef2413c75d069914c64098f688667274c1758b4685af1ea429887ac8493298c0ca89371eea293c8af8cdd0bd6191c1f5858103421cd42ae81c10b122ea4339863f0c7a18ec6328499178a144c0ae85ab0492209c41483ef07fe3d8440988010eb20f2c0de870901aa13b429b8477013a2214199837705ae2cfa632c7351786144c0ae859f23e61d5c2ab83ef0e1212ac63b4ba9926e3dd4527855d03822c1424c915f0cb633742f583eb03424b0c5e2815d04920fbc1ff83fb167e2e241408ac70d3a42aa582c19517a1293e0ca876c923f2c1416f891e92731fb458b4937832a3f2a48bc1370589229628988a490fb034c344868318a21994470912b083e1b6492e8704832b0654627887c919f07dc91a48cd81a61a0c6498c51081e068c39a86d90dc223841e5828b21d6444243ec5a503b606547ba887d07c61a3c24589b701ca03ac46741b793d606da43ec1c1032a23348f5858516ce2e2443e8a62919b29745b1858923d62e1443ed203112120460af815d149d161e0af87111ed114c6407819b0a6111ae9198916832b11ac0e090e5032a20448c68d172586457c3238cdd0b0206842ae85a50b0e0734637849b014a16ac41482ef10022bac23b845d0b423f5433890dd043e4b422c3cd17178a4b0c8af864719ba16040d087330aba16942c381cd18de126c05285ab104e20a43ef880108ee11742d085571faa21f43f688b78976005c008938121a521f65b383fd1712447c87a481197ae0704872819519ba1b9c1f585810aba3e745e2815d0806186c63287b7174e20343d9893b22711ece8af86530cba1ecc66e419597ae3dd40e0846b21ca15743988587178a144c5208a110b421ea43d687ab03361f7c3d2880f105216ac249849b174e271c07781950fda14c45de419596ce04dc1fe8b89080e072c0ab819503260e347c4805f158618b408e93470da11ece37889390b8919f6375933a88d707045e290e511b615e44c988e10dce19948af846b14262f042568139119a22dc5b48493111a2ea2235c5850aba1cc45088bbd033604e433e88b7230211ac3d9881090bb1eec42e92c886bf0e4c1af475f87d6160434788731f02408436c89370ce11b2e204887d0ebe1a3c365871d0e2e41d449e513da59e4eba89dc2f71615444688889eea2732d9c060d33b1779001e00380050182434a4c3c15f02ba261a897c0ef13dd44ae47081a918a2034c30485d89b4712b46d149fb81760e7c0fb8f6f11420a0c4f58071044245324f9c9f311de27ea891c1f712cd1a5e2bd80bb07ce1a5a88fcb0b05de4cfc561511d9f52054a1e4ccb30af60f240e180fb01ea235c2eb913aa2370e3499b5081a43e2e2234bccb3036e050434b85d712d2457234bc0eb00e604721aec35d176107060e0869720bb3e2c7e5504d8d0e107a48bc391122d40de3278bd28d2f1a5c8cf81c0a05b00e413c46978d2e2b2a346c68d2595345e592876b16151a5e0e085a51eea345c2cd840d1f72498c3ad86430d2e1a742d448e38d1a238a68bcd171f9508ae11582d0a04b0a04337501b8726295a15ec21b057a315a7fec58122be17d43de492581c603a4492431783c20c5a7fcc0bb12653fde65c8b209f9716947e592110ee6306a7ceca810ed6298a58cd11f14252c3e65c8b0f250a2c627c9c0f1256917be2f78f898732406a28bc5890a2d002e078800a9ecb002c08b89329a2f0704673c0f11ca132b665c8493276d327649186cc98f70f6c4b945178a2e24a2632c4931fed317605280a313ed30c604a8f5921d524ee7c0893b0e952ce630591e68a3f047402e85d284071bf40a5820282df05bc0b4890688034e5408e41c18382100428f8a849313010c82e497187ce40da4b5c9692059256e2578f8886a70d4c4ad41e78bda079a0e0c46903811b2633086c892c30f647fc495987c2455a417c73718c90ff61fe882e8c871db4321437586ea3e72499c3e916710816028820491ef0a0462b48ef880a23da45bc5132099227e476896a910f0a8c477482f82be345a38dc3e1116d1b062c689608b530fac4c444eb8e66068c9a084670b3205bc64680fb09d5169e05d88848a3f07042d285a70a3e208a2d3c1c108020d763b98bf083830d7424c8493080216943b5877103822f9c5f28be30a3f313c41741c1986210041ae85a90b4e126424d85990b4a147c0e088870ec507061ae8401093612642d385a91862147c656876b0b4a20bc5408b5712e2166460081c114620fac4998cdd22be2e0c2df918b0ce20e5c09d89890db61b0463d41c1a50a1ea47b081c101aa227a28fc76b0b321db47f98a7918363f3c5ce839302b6327463d87b70f562564257851f0af2273481191a10e361c5434a886292b3) (ReplayFast.packedGroup 6 0xca65a482e9180505ae8af809501be073405d8885129a3e6c7a1858107460e5c1f4928d19ba462c0aa8095039a0ca45298525142a05aa194c66b158a1664283854d096a1a54928416b94a6149449f8e7081bf0ca406f80950cca0fa453b840701de34840b581650ba60aa4155811d006625a206fc32901be481c04a432986522f32248c09507d2222a194cc1305d22d4216bc0bf0cda15f485e4095960a0ca41f291ff01290b4609c856718a9025604a8b1e8323162c2c34095979a0b441948b0507a21fb424d809523be2fe40e68a2b156e0bb409c87a90f5a0b6c57188130f4a2d44076840b05ae4a6c0ab93cb03221424912805f08b50b5e5cd872b180a162c248409589360b4419483e5160a1ccc0e692a117de28ac65c82d7191a03b487580950ca61b3216bc3290fda2fe42b58731180a162c28782d689370ca41688b050936305c1f280d30a621a242d5449b86522c1424d8c1685a32f34194887905a22d145cd87ed0d192d1616d8b511f16305a168c2db0b020ca45828b5101e20b4243cc1d905b60ca45828cdd0de62d4407888788eb3198c0d491ff083e0ec434487590c0a1b1a593c5790e8e1b3437b86f110d528861d98cfa928b16644dc80b8918f414c96c468d94562adc3d48f61244229da235c62312890ca658f8b7b179a231c1948b990d1a2c121fec3fd02be143c235468d874628845cd83f1164e03b451582ed168a1cc41938bef15c6198c3468d40968b2c9c6498c16964f0b6c5a84a21872e05445108c6917360fc41858a2b165e2fe2463c32903b11f6e1eb87db22ca1dfa194cb1f06523b045e6432996f62c145cc83a3039a2c9c1948cdd22be1bdc378865303d2188c9a14329918e33743738c17179a29dc5fc8b9b027648849738328918f0fac4634b27968a2d9416d8b26968b2c145cc83a3168a33748af86f70de2194c0f48623175a4c146da86ce968b2c145d28b9923be0e8c66e915f23164a9c31686c5244a14ac7548f17052236fc0da81171c6a380c09d82bf16892e665e68b1f17323b0229cc1a908ee14e2760c2ed15c5368e2018f6110ae31e496c80d502ae461c90682bc9a8341343664b9997323e4c5824d2181de1fe25cccb991799338e22f912097d317d47604ab78c9232e45f44aa780220014889488b8b0231ca297c7a10a5e4cf2436c3e515623e0455b8fb685130a2432c866911162b14379886c851315f49c3900f154e1be434e828898ef166c2be873308be31dc4dc8ca981d602e47ca4c778b364062639c74b1f0217ac4754c65817a3e52161c3cb05860e2a193c19b07a204dc1934c4b8a1e4f2a5d6c3a3174a09f25d4cab10eb50af620282bc974b0fac2c0916121a12e665a882db163d2dbe5cd8ce317f1231e66e918b03522a7c8bc853b02a921e69b5869310f114e60d4841f0b8a197446386708a6314e45d2449b835214c480f871d09352c66075801e864f15ac05393990f5a1f743c3838f06164c0c1934a9b85f60ba454d4b0f8506457240ec46510392c1682c9298918f231c81e4af5873e0d1a576c6030abd2b665508b98950b174c154485d90ba3faa528c6610da1293e4638ca89133163c44c4a198de619c2500c30b1a410b461f2874b1f021be4379886b0ce21b3c30382d0939b1c44678496d92461b3a49dc74b1f0217ac5768672926f148422a491fa24e4a9248ec281043a0b2498e85d28e9f0fa433585e70e9d245e1f4866b1d3d2336140840512d90f0e6a083c3213522960d083e71155223647b8ba311d920a61f091228f671d9c124875f0d8306543604767832a0d747ba8c4f0491052e0a5803a8d832a145d8469782ba169a2d5cc51119a1ca22d3c9171a0116862f18ad88abb057c0ae8a508a6306a43de84778b7a11da276d38125ba05d224dc717118e19c488044998926280409d8a18892704dc09c8b6e88ef1a245634353a0a6192219fc19503822eb216cc5310f51092641181958b4a065412490e105b20cfc9628642867f0b640e08195049243843b98c070a261dcc2ae85a50c8629e48af8cdd0d8217ac1a9905d11d62d4c5ce8393118a0b6c09985a716410b660ca824921c21dcc2ae8f7505b211dc19f449182be3da223bc5130b0a314438487730b4a190c51687ed17f612b494287a90f56204c41484ed0b56055c8978352867f144c2c28a2d16fa466440b87ad06a61e94077923104690b660e0819504921dcc603424985b20cfc3af8249067f0b64249915f0c8e160446d833f032a1dac0e085a5181e345c289869708ee126c24c44778b0a1dac2ae85ab1052200416d847716ae11742d0869301fe124234bc0a5093307346374493867e0b640ca876b0aba07042d28a31181e1614289849909262f9c34b8d17014e32e43d687a50ece2e0c3f68c010a4a04e416b8c73189600d49cd4767846a0b6c0ab897b16ad1a5e46d88e1111a15e43738b83126a300224cc5ab102e20a45c187ab0fda4a14600433f85b2126466e86e707d616040ca876b0aba07046078a81067e4e4424987b717ce20343d98c01267624ec5c1449983820b640ca849909261dac2ae8a31181e2a045f383f527224ec43db8b830f561fb44468b0e893307040ca876b0aba0cfe60786c115010b6619f8c4f038206543b8833f05b2126434b877116463e2c16d8b548d2f1dc46068a7f0936124c1fa877117ca)) (q (ReplayFast.packedGroup 6 0x11de2e38476904f06944664091863a0242250c31d09410c6e097831a815b02b458742b387f20aca412cc4502a120562cc850690270db481547e98a7e20523f0c1a512851bbe43187568b43178c37741e58e6e0792016c02d0b411f6e6ee8eb48f6b1ed414a8db28f6b230476447018bd61c023d8c651206d0b56400880d05a91d66347874c8eab100c1ff8b408c8b47a41d886448e9b198c3664749814e2692050cfb101411c7617689e88d830b6c17089e68d3b1c445024463834a12cc077434181e20d02207c58122be194c3de43418d424332115c2f904550b4e78184e91e250abe9b88632850f0d04157422b85da26b2057c0af063a024411587b3032908ae2d28b130ec6239c32140af815e1ecc0579215063a02442d288e70ec5038e3d59388815f02bc36080af063a02441f2824901c60c3c20682d320a23ff43b340e3815e09240e0831d01221d9c7fe901d227902be2d28643063a02441f2874d0afa19643de80e3015e0a1c05e8fcb21a61a74074822a850f103c7ba40e38b4a103c0ed40af850e038c23180af01351a36038821d00b91a1e21c8f4a8c7f0bcc5474503a6e2252227fc033221101fe02a807e891f189431581e8838f068c0e3441d8a0613fa1aec28107c2472a1a1c577195108fe4d08d4481df1cd42cf848e81230244250868701de0d0c2d281d9047e1ecc90a85130b4a0d7409988c50ee216943b181cb1a910d0e1a1868d0f650d0e11f83ff0f6648545de8c590e120d0a1aec3e308390d0e2d290210ec508fe38e87b281231db40488b130329024607780911eea1b042d280f903b502467e580ef0b4a07641f284a10d0e03bc0d085810e8633748af86f90de60d0c204823f012218fc4428ac7067a21b21a1c4df0fda337456583e502ee0ffc1a18195832a0d721a1c895017a04cc1a184df0b4a14944c9858502ba31b46d48e5908360a44585474394f21dcc53144a1894206543a184a117d91d0e25081c08e571a3c8108fe90d9a1c5443b44a18e5612843a18771242a30323a1cbc50e57128490a85a50ec6166c412471da42a1b8e531877114fd1a362d2868d03b1128634380ef0942301c2adc7731789128625081c10b4a190c63b8fca894312847e48b210ab60b747f9455b9f922c8416e89c48943169432187ed1f961dcc53184a118ee0702250cbbd0ab6271c25093690f691a1e3438b288d1b22fc0ed46878d0e333459f46878f664854337cb3f0ee22d52336c5c925d50c6e371831a81df103c0778b668b4709ec6f38fd68a6309dc6f39360881f14c42d181cd0b4a1d9c627840f0c850b6616c92828b4714c462789088a871c444df45318a624392205c57f216503be2a180ef0ee2102c0ca8b7281df19b42a180ef0ee62df4189cc510afa38643ac86630db21c1468786d081df19b42a183130ee61dc45bf85a301de4b02336c5430ed62e0a2bfc68b08be20bc32a92968a8715fc2a145ab85d20b84572457f8afe0f947e2840a8b0f1dbc516457f989e3fc22a1cc3b0a633f2c1f291ff0815111e3b88b80881f0f947e2440b8ece4b1412443138f6243a496283099f9623f412442cf8ee228ba15ac19d02b60acc0dd82b9056a1f82155c0bf0cce11fa141c58f0e620ffc13f83d719721ea47b088570fce4b6463c830902ae0e1438482bf0ea908be38e87170caa11fa112c8e5059d07c6185873124421f6c3db41cb881247a432140f98afe3192079c0e11ae503b6003876281cf0ecc7e940e181c2111c79640e18882110c6ba40df80f201cc00f40958bc207c2003c09507d21ccc06f80070346038414087e901da102c75887c5107a0b3407c80b70ba6182c10e805b121a03cc48f853b270d03861128095000e073406f83e90e66485c3f685310cca21f447088db224e14f429d854b01ce0e941178313081e072c1de82ab015a059c09885d301c2046c02e41cb834622bc0e5828302cd103e2078b9a839704c407081ca862743fc3ae82a705520ef42a140e78a964a84141831301cd152e05b90a281cf0a0c203853b0a7a25bc70080e703950c4e20390ff055202dc4b783128a630894298440f8e4e3e6429283291e310c4e187833d029e43bc2a58380844b025406f81f7000e068c1f4926f044a1994470920f241631d437991f70b0e07a2112c0df012a001c94c87ed24de07dc0e683e9044a103c47880d31a4223ac7e187430d2a05e418988268b0f188c08d93cf0d9d150e08b81ca800f025406f80070502076405d858119ba3dbc4aa400783b2001c04a858111b614c2248c3d312e5089693781f707d23e043a48c4d18ea14ec2a186f323ee3e8c3ad813f8c1207a2003c09501be12440ec81f701762214003915f19ba04fc337865b10ce17644b48071044a45322a5c011209514c62a58a9b169e0b845704491892214c40ec454b96762f2c1728abe8a63037c04a92990cca02ec44289fb117a3372248c49103b10b4e2a1854b175231aa0b5c0050299037e04a80df02d63fe40ec893310ea00dc7b2828107d2068c3f480ed08163ac434382cd05a6247448b895c82d7037c94c91550129037e5e68b7b01be02540b5920711c2236c373857916de28aa0b5c16b251a02540ec88f101de2162194d1e5127d05ae0e68a77012a037c0b5928d22be337432d85c51fd2167c34d83290eae163438488911735126e33586f71a49) (q (ReplayFast.packedGroup 6 0x40ba389c3bd23d119fe7f0848a86ab0ecc927400186aa1b5433f87130002211c3e88c20914f01ac1ed8d10812316340ae88a6800f024400349a58122308a4a9c09112a526860488a52933702448ef49938122441a4c6c091189125a604889b292cb024460a495d8122270a254c0910951129e04884a68eeb02443ba495581222e1a4a4c091173525160488bb892870244602493f8122297a499c0911319247e0488af8923b02445b2491781222bf2484c091163d23ae0488a2a91cb02444cd44a581221292470c091182523360488bce88e7122c0288472883b107434591ac918327949c88a28917b190c8ba857c9147014c22b489996ce2e043b78b7c90c703c40ea408f811e4c8c436889910c5124e2498a1f14121d9450e489991ee0f9c14080ff19be075244aca2f10fb1d9451842a782a205a4293408f91ee023c43e81a107ce22544328e9f054d2256992857c90fb23dc08b887c91173e2c2be45878b0e28ba43ec8f701fe075243cc08f022a4c62436c69326452196323866100460a9a431c28126523dc2411c6d10d1618ca40bc09b01bd202e3dd858f25551fa62f290c48f6729943b08a608ee72f1c3b08bc28e731cdc39c81e88ee30574625476d9cbe090c69e476b85ca0b844e2476787623af2343cd9105260a546d640ed812203b22bbc57722762f42079c0911519038607980e10ece1a1c7964767888a3caa3acc09117991d0e0488af08def0244583919513851b8e0488be08d8f419408581131a511a261f38969124e0a92337c09115c519664b28a7e8c8b02445a845a5812229da2c4c5810ab702442ad45858d2603f4245457d8afa16143b78765183516165e8876117ad15f660c8c1d0ed22f522bbc2ff05e62c822b0c5930aad156e46d8a708a8b02445bd4145812205122a1c765180115063b7876514f9145e2a189dc8a2702444eb44d98c9a192c58044cb812229c2250c07504f1111e0518bf4867f171481e431788be418a189c3e703420c4a153c281080a236443582a68627320c34982a78502101446c8f7b04520c5c43b82a68613166448042498d4210348d54091812209247e542cf8c0e0e1a147c6931015092604882490b4a4c343b142898d3a289a117d38b1d9907363d687a50995070629d8545172613620cac05302e902460e085a50c860654962809103b90706627819581222b2a07cc7310e5e307205ec4850aad02be08c8028812302442d280af0aee1d8c07c876b181e02f407c876b015e02440e08c0e81f302bc2d285770ec602445e28447017b15f4399930f08be20bc4a240af8122169405e8643015e1dcc6038195039a03e45be41cd815e02f43b985a50c8606545898b2107a202446038fcf173a0fc42cd831d06160e3c0e68a2d033615841d1868923324ba4206878705260a3c3ad83af059e33520e6c0bd015e1dcc0488c071f9e2e741c7830b0b4a190c0ca8b1316420f440e683eb19ba1d0c44a86e70b124ccc7e640f985121282057c0f9012202bc5b340f9812202f41178fcf01f20c243a18589171228444518fcc8613169405e8643032a02441178c5119c60b3e3348659158903e607c8195817a0652117c55b178502f605e87590f6502f605e8771012230347dc866f059e0aac11742cf817a1dc404881c1181902f604882cf0626191405e42cf81220b3c3ac833e859f02445e28fcf1712144c16791990f523d842a083088a27111c0488bc51f9e2e2439a81a1039a1b8c28b88651779111e048833e8627111c5e28fb9094102f65b180af9f161282048c5a5015e15dc7c580bd06261dcc50880910b0a144c5b386c3102d0c4e18980af0d1306545898b2a8a2312cc8ce450b87664e5a189c76d015f02bc344850b0626198c4318e188627142c34483130ece02f43b58a310af2208c3f486f111b6345c2c286f70a221b1c5f347e991b6345c3b5886c8def15e446d8d170ed61fa45f3886d0de21b1e363867105b6238c5ab46c78dee1bc449185791f021b1c1da862123ae1712436c74b07620ed48be82db16ad142e3b380bd06261dac5188b830d12137c600850b10f11d9e3448313017a16142898a1110fa1d9c2bc86630e8e21b45d38f5d0b8a1884368487d96ce02f45088689177a144c43cc9350dce38643b34875856643f2436c57911b6345c3f488230cc61d1c431c6f10dee32723f4c56119591d7e3f48bd68d130c4c87242b3826e04ec50541639fd6058c0ce83cf071e0c2c1594447888e2d9a1ebc6550d990c4e18980bd1f690c4e05e83090b4a1d9c18981d88613313c37140bd87ae16942bb830901220f5c05e8cdd07d6160426f85a5258a31cc3a1819502ee354c1d1851302ba22547de8e7087af02f447e82490ebe02f2060c6890d9d02f63b685a50ec60c243d980bd039a19bc04882ab01821dc4117c2db1645030637183ff18be1edc406815d09be2d9c585827f07ae03047e8854710c61024117875a90c72d9c371819d02ee2e246a983a3061631f2060cb6719da2efc06043099f160c222b2c80d0ac90c262d283090ec51a7634e8a3087f332ec5a083f91715216644c87a8907b02b458c42cf859e28423f4c4df21011a362a387e881d303a4346467d8ace49e2189d21506250ca64c983288acb159433e416f880e05ba2bbcfcb2531118e2bb84628eab0fd43aa435d816e0d72417c0eb1989) (ReplayFast.packedGroup 6 0x3b6c78e89891ae103d60b381cf03a20d9c07a83b507662cb40d184df0916070c8d680d30a420d64249812b0b3a22bc06780a11b9504ae165812b05350b2e1da83b307ca22bc0a880cf0596366c159c875056627f2165cc5d0596281a249c9c7076a0ecc2ce83e5115e054441c80cf0142366a1acc48b038603d40d18167235a148406980ff039e07441b38b2d09be124c27389cf06b2271a2cec3590535139e1da83b3115e273c09589ad05b626d2249c48b038603d40d18167235a148407f81cf03a20d9c1da83b3165a124c45784e7092e1672165cb0116be2eac50482cb114d167609582f31629139e5a182e7174d124e0b3848b038646b429080d30536122c0e180f50b3a121c2a6881502ce2cb41b381cf1eb2034c8d6852109261c8438c81e90d921b3c2f286cc892718dc24983e10cee1b342be449382a20e8c6a9849305350dde09b813b14490d9e0b3859d0a3a1fec89841cd96fa04dc51140f58ff603d40b38b2d0b3a068c69087f9039e034c24391ad0a9a20540e686050d1a345429084df053604ac1acc35910fa150c3b289dd115a2fd21acc9f513b62fcc4568a2e85372e9c11ecbe50eca2f9a0e6c6cf136e1674243854d102a059c8d685211a2a25ec6188f5901a603ec596857d1f02055414d860d039a021c0cf8996839b0a1c765805f071a073411e43338ed22772143c27904fa0dc461f41cd839a04ac769841912fe25cc4e941cd8a320ccc5fd40f5a6f603d2000c5ff000105be31190a881eb03d40d183cb0b3a122c24380d30386153440a86e102de0d9c0e6416f83460f2c0b382870916070c2ce84870a9a205437080d30a3a148428481cf03a203d40b792a1039b1c9430286cf0af905be370848b01f6034c0a8816f269e354c39280090c0a02040cf89ff1c5d05be0a886e101a616747ac8167165a137c1a8816f0e420ddc0f4857d039a26ec1ac91c716b90d660a883590bde18a436743598cf2124c7888325a38e33b20e6c67902a20b2c1ac81cd00d6124c6b18e331e22021c01983250c52436a0e6c15113fe38c471384e7142e07345f24493892e124c71743598cf2054441c8cc71c790b2e1cb8ba702572ec409589c6850f122c0e191ac847b273c5d382ff17c504ae50888ad177903d60d183cb02561f14950816715562cb42ce81d10b7e450424584871eb203d407d81c30a9a394c8d68815145249bc290928f03d60a1c197823d059615641ac86430d93125c24f8bf08c8739040bf8e7c85973be47798ef51dfa3a941658ece847b08dc11e45bf82ce073c59681d1019e068c1e583110f8a4a8455585730b3a16c424584871eb228a429081c311ae153437c8287065e0cc440a803b251e07ac13b80868ab3271c1c989be8257059c2b981a30796167409584870e963e040f28acc8a571d2c7c081e516ed04ae2ce8167025615cc8c5874a82571474246812b226113de1f3932e89d71d4c6be416782ce068c27b904508ce190c27583eb0e6615ec82187d90b06040c4b4859d0996337446d89f10d16122c07d80ff186207242eb83cb110a4e0488244f78b061aac26541678b062c3c0b3416d8a9a1194562881482cf160c26587630a5615640b6919f0c86160439981a3038613dc245846702ce316c22b909d22bd15662c184cb0a56467c081855908ae18b447245598ab2160c32184cb0ec6467c2c083eb0e66040c4b4859d18b6235c94e84b713722054232848519ba4c2c36c840702de1c1436487e08ab3190c2ac876282db190c2c083eb0b06040c22a845318b618b495e929d02da4872295c6430ec616042c184cb12d216740d1852b19ba457c8c585bf0cba16a483e90c88fb3190c3ec87350e661d8a597d2f70da12c7e32f8fa68c87484c2c1c5131632190c2c187629633001c289496992d2282e003884692d3190c62780ed108d25765d580a3141523964c9895d12d20b844724b0f989e132a1e1c3e105520f0c1524783873e1e0a583c6a514392c163ac81d3142127d66068d1517fd27b64f6876913e92bf60ae8bc495f31da45754a838ed22a0a578c76f17e52b8e1cd8bd095c316340ae93b295971f547424ac78e6a15f255fc15d24be317a53ec7691461279e4f38be294bf29f45614a338ed228ca270c4e11e0d10fe41b8388833f297c0cf843e941b05745064ab78a4e02148c28e9921be40ec2724a9ba49a41fa546c39b072a2e22535c55d02b629aa53ec39b07262ad253bc3a50689296e508809117890ffe59b83ff14b529c62a08a7a94cb29e43b78a7e94bf10fc6ba84391e410ab61f4865b05590cfe19f81e894ab11c46e7446188c24e42529c1031473276450e89d91457074c5164a2396fa04ec511438f871e0c2c59744af895e12dc0a94845880a2112514c57318c1287e2e9907492df25bc98b801e943b001c32149fba1021d7c5e449e98ede2f924f3c76917cd271628789c4839b04dc0e68f6293cb163c20189d7a4be06fa4e2c397027623124e1cb21164a1d8459149b38dce473211fc5711d35063e0c78e1b1ce606246a3418f831e38e40be8d68831f060c0bf8d38831b26cc11f818f031a34ba4d9cd3d1ce2062c70a45b782ba057c52a43c799a231c201ec10f007a0f1c1db80230c8e16da4cdc3c503c20d12423c1450a25118e23183431d7d072e3ac899b072e15140a28513000e072c07647d19472)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29840ae8bc29123001c2c9859d0b62142437d87bd033e181c3028f010eae1a341c3815717a210649e58bfa90db16741f48f810cd6196c00391410cfe2df43de884703ee34ec3128642908f2b8c572418782fe061c0c18d36902b24dc3f0c45701191a565be867f872e2f422e9c75526cd0dee5f88a530e3e2f42188c2710c69053e2388ef481d30e2455b400b8b3a0fa47c0800b0cb6001c2c981d30b3a0fa42d8874b0236045c26a884680170a8c0a7829d0cb60fa408d811701d2002c40a89f083cb1b0c35f8f0a8017001c0e883e90b3a1d2c2c985b100160fa48c581e50cfe149a0f2c31102d2122c9e78a768017001c0e883e90b3a1d2c2c985b10c8e008c32d9141121a1ef40f2800b0a4221b2005c6db0dba04c43238023000e074c1f487330a4e05dc005837b06d609e46ad85ef0bb638ba074c59d000e045c08d83e90e96196c05691410ba61f8440a85c50cb60fa42ce874b0d2a001c0e8866b2282462c245819f0c6203a480985cd10730e8c0bb87fb8d863362074c8f702ee03a234ac59d1071122604682a70746354c22b414f813a053c08d866b107a16741f4874b0cb612243de86f31222122c0cf869521391f863f0886c8913001c8a08b7d0b260b5c5f8864714a604dc244845d035d053e0a787fa90ff12cc26e48759a2602323fdc59d07d21d2c08d81170ff6001c8a0886d833e216e81c91c08ff7001c2ce81d107d21d2c49b867f833e002e335865b000e450433f90df0916123c36e813102ee1734005909c829f196c00381d30b3a0fa40a7811b022e1fec61e884782a220e63de88158916180c0cf47fb8b2616c43a584d50a4d053e09980070b26074c2ce87331a2a053c4dc845d000e0b5c8a08bf10c8e02740e98a2d035f15ac43f81ae8fc3037c49b47d98f3e2e7453c922118351e7e3cf8bf50ed22ec23cfc495196a30043b48bbc8eff16742b988468537457c14d474389962874289470f924243122bdc57b12291c1609b813915ed1bde7188de912a638da377c50f17791bb633c85db0ac238f2350c377238d195632f86a10ca91bae6b08e6d02fa38c2277c72709de27ec374c2f90dc70bcc54846a18e724d1231cc6391b620a4c6ec463985220a5476145bb9a0204dc73145899b8e0444789453d93b627743b289c689e3044c0868dbc89df3c4c0898d6c88b32a3452f44579dea357c21c8ef2820b041408581111b190f3e036808c81c31164070808c833f115c0cf808c861713c429984ee856b0c2c1fa8397079e0ad215fc3a304ed06de1f181b685373e0c0a8423da22a28a20f4c6a11659058e8af8cdd0bd6323c20485730b2a19cc2fa901d0dde1d5c27992ce82470f4c25f408d811a2f9c11e8ba6811b2e9c0b189cf011a1b8c0f48be50ae623c409141e983d21dbc5f141e9989e02320b1c29b011b2e9c15f8be5011a2c44371876f0a790236371808d142e16245f18d0316862e9c15f8be50e5e29a41fa868f23d647a481090a50e561b3c5c6913307760ec432b8bdf19421814319816303d216349d98b6d0db2233a046c6e303a602345d34589974e27a415fc6e30ae60afc58888db11262f8c20682e916850afe37182bf0a7b2f8c68182db16850afe16f8f8b16850a6e0e886e2847b08f414d8b42847b1b8c3a889e7047a450416d8b1085371b8c3a889e7047a4504588829b14d2074417989ce85371b8c3a889e7047a4504588853d0f52023414d8bdb19720afa14dc29b11fa198c5b68a17164e4bb45ee453d9ec2163c29e8fcd171914f6371875113ce163c11e91411622368c1768ace811b02344e744c18a1e04e494a9282897f057c1c98c4a8537485414d43998a7a4ef21cac399072a2d621fece411c8610dc71f43f388e2390215fc1d3142d09268af8e230fb1023604682491f162f9a124c75113ce1b8c14d914102470bcc588408d85ce2d0a032c2810491018667689a500c20fcc5ff406199da0afc1cb83f5079e06744d286eb0dd21bb409d896305ce2d5468180f9183a163c1fe8b9f06164884494815b255a22443db87b9097e1304091806100ca1c3c3bf879f011a18e42dd43fd857e1bac67682e716aa0bcc17c8b2310da2ba21f9c7651802340c1738b46864b150c5ff42bf9702269415f81d319da26ec1fe91c4857f280c44c8151064a19645c0873f16ea4a0c3d48f61027226942c9889919da47141f98f8b23d61a3c5948b5b0746354c71d815b057e06ea192cc4f06490ff67c582e716510fce1fb83f3170645e4594422596fa30643758bfa828b08944b28007028a24cc0ee8007258a31ba0a2c965000e089447081dd0b1205140b3c2f3121105160a28cdd22be24fc3a186530dee001c0798ba50fc2059c1858391258a233400383fd10b6251433d85c523760e8c10f87048fc32474179891e8fb3001c0ee472181320f2a37bc95505e6245a079c0f30ded1c1613a827718b624c22dfcf7f12c108962df8f6683fb10340fe82248df309cc31a468d983644a45ce464384fa454413a45618ac22ba22aeca6b0aba2e3a31bc5c111d117fe39c8ad28b7f001c4b2459d8ae6001a2b0cadb0dd62ab2273c24d04a23be2249cc2f263e05d21b3c57108be15821acc35906ce4ee456b43678c9a192c545435997e22a3c3288ae682cf059c45943338e662b1a07ac0f509150b2e4ec8333138d03d60e480f48257) (ReplayFast.packedGroup 6 0x16a43ab80cd15861b8c4ce40cd874e17bc0668d6d1ad608ac3a98b0b05de2722066c0690456093c75789c880db108c8af81d30ae6343c046852709be0d3c0668635010e3a7431986a50cca3e3c303812b08e62674036845688e701ac6b8412b93220ac40958457092e11cc54582f3157111ce17782f91601115e4ce822b139213ac6bc40cda2be0d3c0e9847301990d3e3628aec819b16b40e983eb039e108c046834f08ae149c2b98f5912ae4944245854d08ce141c02b80971852354c94f8f9b2052434c4ac80cc869f08dc2118cdd0a4e137c046915f07d6074c2d685730e660d3c1348489211e125435286530c4617640b785a9074612d436e8fd506a2141c1b583cb01320a2c15884bf025704ac21c8ed91e4a3ca42608842825704ac79844bf897e084e6ab8d811b0617ec10984c18ea61f3441d85b4897f35546bc85fb0426013c8e144958bea157a244c08d2282157c3018ce9059601ac3648d70884733748af83eb03a615cc68785ad0e661354268851d0fda148c37893b50c7a22cc0468acd10f61814301848b0eae0ff40b786731966120c32182cb074601ac36493231b1235fc40f842287fb02342f783a7010e115a1c0c2fd05c62cf21bdc07700e2007a0a6c01702990d56004801101090b5e22c882b0bdd0ab65298bf116fa1a542b58e63275506060c68cff0302061469842858de240fa056cd85015a06040c58d4283ff09d4151818e83f3181c0cf40e99ad639d40be8e3a800f074400340ad9c8e385c0c28d348017002c05b80e9015a01dc00381f9055207fc33582ad03a64504142803b033e054431285d8850b190c835803a83ff002c05b80ad03f201dc00385930b3a0fa401d874b0b3a001c26a85b081d30fa42ce874a815b0a1405685ef001600141f480e9236602b41c68007016e45040ff82a506aa116454d90d6850b067c056838d001642d42f740ad87d2002c16b8007016e0014087859303a645042ce85b11f021d2c28486470cd61b9c056805f00f200cc0188119011a0a941de889321be0a141d383a50df21fb429388130a0e0ff40ab81970f462004406879f06550a1600383e9001602dc0568033054a0ef444983550b3a046401880790e961b9c7c080e905ae074400281d3228242d41428d150c6a20dc05781e5122617445f88b7d14a60e04559856b0b7d0a16046848b213a0a12056c37b0fc20dec005859d07d23e0433580070b2616c43a580e903a2074c8a08c3d0a4220dc28480b7000a12240f291b31fc218c4753918b0eae0e1c0ff86fb007604cc056876907a6303c60084bf174112265298c0717f629e43408bd086f7002c05b859d07d21d2c1d3833b067a00ea168ca630ed22a02150c92d178907b60e682b305f6176a074c0b706ba3dc414093010945037e24a808c815b2f1453186ef0ba5002e00385930b3a16c400581ed023a03a403e80ad01be001c0e881d3228216741f485210a463e043a590df0916196c55882a1121a1ef436e815121b20e9c09882a502ee0a042e6927521ad0a861f4859d000e002c0f6874b0dce03a408e848b21be148c22885210a1201f405680df00e60b5c02f81d103a645048c5860b0d3630e4150838d20de02240988157032e1e843d18f610f5620341688a5317f604e41bd42d185a212244f6883d02722b0c9c88a3c85a30b44244c6c321710b464f6883d158619f44628a3c85430fa42ce8007001607b40748523023a122c3058ab108a2142403e82d700be074c8a082a102661d741c3845903321e8c3d581e506f50a86003914103a6002c0f6811d01d201f4228848b0a461a6c438810305422fec42381390dee38ca150c0ad001607b408e80e900e60fa42ce80070e96148c8c58c39274a3e041a282a107de437c06f813102ae45040e981d100fa1484228848b0d3e1a6c43886e700be0b4441e8ac307a613041748a9885a307941cd8bbd178a0b4453140e983da001c8a0859d07d203a442d874a81d3001c2c9859d0b62023400381d3228216741f48f810e96196c07487ed13e213543ec869b07fa21c409b848916f921c637d8a528fb307b4245417197e2294c5be856b0cfe169a074c59d07d2001c0f68f810cb61d2c0468593015a0b5c0e991410a4e4e842a680e9231605540a882850a0e05c41d140e9801616740f680070a4e4e842a683e90e961b9c7c0866b0cb6191c284808d05ae047402f81d10b2602b40e991410f7a1bcc7f4848b0d322ac4074850700e207dc0ab875d02e230e41a2838d032e1e843d18f61100220343ec428587fa12640e682b3092a106c77a41ed83da0a1436186ad1e6121b600d8d09048120f655e876915bd205600385930b3a16c23eeca6717922da45da875510e11bee53e8b0489132d9c162c769170507b60f68285823220f400593a5000e164c2ce83e90e6612140cf855720ea180c25c828483db001c08c883d0b26074c8a0859d07d216c43a5850903da0b1468a8937011a122419e8d1306572fec09c8a2c858b0e3416b800722822fc40e88a530ad60cac2d38b7d0df62fec09c82c506f50cae003914106560574603432b800e450453c41ed87d216743a586e71f02196c00385930b62142416b914117e2046406a800b03a221b440a8a530ad622445be81370b4e34041ec87a90f5a3d843ee832b03da0a941de889314f2057463c8c0a9133)) (q (ReplayFast.packedGroup 6 0x10762c9852108390e563fc85d924710d861b0919f23060a0431f43618e8e11641d2876b020607547dd83610c7e394407e8c3d0f3e0e5495e83eb07c619e42b08f10872b11641d2876b126e13ba1b0c747074a1dcc08181d507ce0a047dd8459074a1dac39780fd257a06346b1839506c238cc66c818b02ee1484784479f874a1dca3bfc66505f21d7a0c3c8ed06ce061c596477388b21dcc0888dbb021608146ff47738226357a3b5cc8105aa11641d28d5e8e8f03cc1409183245d0e564b880c703190e461ca8aaf07222a92397c2e31ca21c1e3838ae505f22f42383c2ff05fa2b0a2d4c5a9158506d60da8d428aa30e9422c86c685c7154417c82e3167d1bee12883588def199c74d46e39432125236fca4f0d061f5236ecb0b22822f42364c1030c7e340c4c845618ac20be467646b78b26406470e8fee8d3f1b84391469b9da63f8a115c103153a08aa339c22505fe33b231fc63f05f20bf41778b088c7f18fc17b82ff150d18fe31f8ac08ccb2ad43888aea8c4b189421646438c0a1b646fc91f50e5118c61cc83008c4b3f94253461d8bfa10b201dc03b003d138e74486b71d25138650a84e11e0a13a478c44e189c613820ddc61d0ee61da40dd461d982222e45e4435d861e0f849d2828106ba433c20281e7054918661e780870c3235c42388d768c330f3c0438d1c8c27163c45445fb82ee20dc806898a8bb3148471045d1817e0f3c4b9444f8a42232a1eec3df07ba27da09fc6d9027d0a76227829d0ff916fe79691db1e5d16d65168bd116fa301c09b88c48b532bac3b28ae88b3b301c28a8adc8b330ef4980876685d70bac51f4579921a0aa2278c4371e650bae28a8a78845715e4115899509e226ba115c22b05d62a522bccac104562762219cedd04723ae2037c43300dd157e2198618895310cc25444a78866129a217c433085d10b6219842c889b10cc30e408d889a0232225c44b0119113e227808c80cf019c04645158c26023224bc4970119127e24f808c80c7018c046444388860232286c51501191116286808c887b10f4046443b8876023221cc439011910de21b808c886b10d40464427884e0232220c44501190d3e220808c8477188c1a740018476000229ac40712dd14662cc8b1e81e7040c07944fba2e62b2a278c2e30ed50a162bc828489d71b143f443f996620fe2260c77f0f7912fe27d86de87730ee44cd44959452282a1f8c1d1160d0a0e0cd828285871014161432787e20c9a244c58f1b4511e639c8bb288e71ce451d445792be067a1fdcbf50eca2fca1f9c39b15a90f465ab876516a90ad61cd839707262a8a150ce4b07e6366a107c2a1180d06ee45c8c0882d700440b54191906e1c1a05fc519011901ae22b8b2b11c22f440358c190322115c5a983d1145a1cbc15a8b7d041e11cc3d487ab0fbe02fc0dd87092219083e5a985ab17a102fe1de8c1905ce27642b6872f056a2df43db8fcd0a6a16ac0fb847318ea3dbc3d78647013a02fc401847917e106ee60c872f056a2df41c9815b07f6083c1af8ae508e61ea47b082b9037511ce0fb8c190ada23842ca8735250a4ddc7b18bfb013a04cc9d283c30f9e117c2688cf688af3e2c0c843d197a206440f888e105ce074c4ec42b5856a07c67c58b52832315f4035cbd103e2115c60d83d11642002c4ec92210f721e141f287ed17f60644603806b08e50f4691087b70f56238417983d113b21fb45fd92831455115e0f883e517a223846f98457091107c65e881f118363e2c76984899656002c4ec41f196fa2f441c988e107f6067424489d90016074c5908a2d026e07c2244cb7d17a20e4c5008c0711c216442b9857707d201ac2d844738b66238222bc45711c101ae1c988e102b61424290808d00d6279460d84579be63a5a211cb7d0ef22c22207cf8112961d1a1c0c0570a0d0d3e65e857c85ab01ac046429d8ac60b520ffc1d11439061e25c86988303061c0c041b58216348a0c6c4f12349061e0c3818c8257180c2b98d0f0b5a148c31786c50e8e107c266919c819b271c036c3971375012e2118cdd22be073c0e985731a1e16b4284873300da10cc290845100960334312812b0ce6442c2e7863d116e155a095c1d31166457c3238cdd039e0fac2b9865b121a1ef436d86dd025637cc1408ba30a5610141d18d5302ee0b2c14e81b503fe04c410e8c36853b13c40b0c5f31a7904ae2b9915f0cb61ef40e988b3039e0fac09589d902c220e464282ca82c3074c2b9915f0cb61ef40e781332066122c35185cd1126354c1f79367131d04ae2b9915f0cb616a43de8237039e0fac0e9812b070215cc66e915f121a3f5432d85a90f7a073c1f581d3069e06d414e852b02c2122c35185cd0746354c36341619166121440f90030eae01642088351081e05846518e2d02fa39a20b0cf4d1e923b940b08ec4881f103c0898f1c881f328c2748e60825733748af83eb02560e06151834fa76a084e8198cda825704ac9d382131ac6106c7ec86948427044410982d78d861a52109c6c72656346a095c23704ea0e8c1a88c85213a35c4361812b1aba328c6c0412b8256355c15d8212825739546aa40cd91663f843188ea717d2462c3ab80cd059601a4095822b85f20e02095c2d710560e940bb8d611ada13a469e40cd95862bac3b48ae48097457c33286530c421b14316840f0096) (ReplayFast.packedGroup 6 0x10141f388d9039e14ac659849b04160a0483485448a5702ec1f38575034214aa1d6c0bb0a5210141f382810aea06841d684f7028e14aa2a2c89f0af10eb605d85292282074c1d38387075a0a0420283e70aea067c94e88f88a531014294888a8a8315043cf453b83fe1f644e845298d263dea289cfa50175132e14091371ee111d631a802d0c5d02ee05d874282e71c3412c817287af01547d6435f8766142c59c838282d33ab472e836f02d10aee6558925261107f63148a5083b336848d486d082d335441218ea0817702ec3ac40ed82a205a205dc0bb0996162439580ec8183188c06040ed8176132c81085830b4a250c9c887b90fc6057432282e10cde1624265868f0e12250c26585830d9a1b3c44e862d129205dc286852906be0aec74840bb8b0607642658a9f01da144c34886cf0c0a1b342f2870924c6250c8b9853b18d6160c2d280bb08ea07f445f83d70a8a33c44a4447596d6465c812847500b2253a0fec0ed1632242484f82ed03fa1ca410d866e8d5743b447192368b0703b42c144cb81da2c643b141dba752122a0a2d135165d03b608181db09961a9407681450e761aaa089c27d02061b1c0c690490546432c801410d80be04340898e871b4d042608481131bd91fa65d1821d003d1f7e25b83008fb3037c0ff89d88f6b1ed43f78b148e9319c471142cf8c663a741674443888610d46b74061998e018432c47138c6a00b47bc4701a5ca1c0436846d58ed227622a3c57108a201cc2d890790a8e3e1a2cfd2df2119166e8a080a08b031d244bc45618352055223bc50d11890f2614a8d18872305744f241dd9f8e0c2a0b3c521212903b62b080ed03ba1d640b383910c8a0f2423b439181da144c1c8933f0995156e3998cdd22be1bc456684d0872303b41c844299d9a242a0b3c7430852059c289800712c9059e08181668a4b143c2b38139095a186c3db880d09890ca6201809082cf1d640ee83290a261d8c2c0855b02ce144a214c73b0ec60ca605d9054839714141a540bba04247a436a873b01761a3c2cf859b08124b3c89990a5216619da05dc59b189e15844d08525065205dc0e58e7107460e9421488eb01761c4c7b74429989e10a236ac6a50ac205122cdc59b0eb245e43958588872303ec28942b5856a0e4233fc7d91e5d18ae33c8cc71dfd127e013824f00dd108e79d8f23086e3cba0ffc49f092e2fc2016c02d03fe3bd431485e70bca17a40ff802d0fbe388c75a841b0afa3e2c2118f5706462f445b38b3f12060b7c585442388360a4c35c867f08450a5e14b8b14887b20dc7eb4431973e2e243b78b9c83af2ef4031cbff0ede2fea027c6ad24d50106027886e805b09a413981ff0bd217942f3862b046e3ad438381d700c61c1479788fb0f7e20b47ee8d711db63c747208041209e0d4421884df22663cd436a90910059075e0ff82730c5606e67958d71087a3c72031c5e903fe09cc3838eb504d217943158237037214a426f8f2f11f61efc7ee80631ae106e63f485e903fe3ad411b82730e0e179479788fb0f7e20b431481d704d233846b88edb1e3a210c4038f311c16164c24281b88fd317a40ff8eb5046e09cc383862b0bca3cbc47d87bf1fba149c26f826904e607fc3f48d7f1ab2013c21847e989be18ac0ff826900c7018c2188f1c83af1cd43998a8903ae270a34dc69b138e26d417489d88ce719cc66347df8c521d0a26bc6bb0fb107fe31487430bca179c711862b03fe30643a1823f01be2bc45ea41ff8c5618a42f28743047e07fc06f876f176107fe314862b0bca1d0c2f3823f17e2125c4ec8e2303fe074c2be84d717f602fc53c87b30fbd135e3a184d7277e14243efca7917a201ac20d8b9d27820e7c2da47d99e4610e46bb44318862180476d47cd94ba056c5c247bd916a3022328cbd5161619445d8464f8ba22842220cef51abe110477c45bf8d4a2ec432780df0b7d1ece0358fcf17391ec60ae858d07b60b6432487090f5244347b08d068f5f0f3c0cb45418a822a0c538479f8f66299a3bfc1d313c51dce94187ad101e1d1c33e476b92722bea3a3c6e70929193e5e88b0b0c9e2ec2382c7051e651cbe31b8e9c8e431c842ab45bd8b9216f42fa840e8bc317847974707a74635c2382cf27087235ea376c39f069519963328adc8dd32fc40a7cefb029e36ea326c39315fd13665ea84d9161219343d88bf08d931c144fb46a18d420aca35bc4970a790fee1fd8bb08c7f4b5483d8633076209ac7db45898c8a11de16d890887af11dc7df871707ad158620491e90e85154607f886289df0a04202882b223910762908cf6872b0ec483b436184421282177c5f90d5e1892115c6e915860bbc58540fb84560be417780fb161508ae56182f3152203ee3838f9705c503ce0a886ec80cb040c07d80f30d920d842a8806504561a3c62783a508b2419c9af818d0ee63a1c7ff40f38206239403280f286c303ec364806501f6040c115868f189e42b207dc76b02060e9422c8361132608ac2b080fb245a492c20e88b30e4e1dfc703810b1e2503ee081856106c2264c3b580fb072a162427781cf005e1ada2c4c5211fe903ee2b0810306c226444c9876b01f6081475b84ef05521484229909d01e915861b0822b132611641d2876b020615443b98821083a22cc393877f1e2513be22c83a5020622cc393877f0b11))) (q (q (ReplayFast.packedGroup 6 0x173677b8ef5086a3bca2d9c00b07ca4aca2d8cf2b1e3e10dc79b40bb8e9202ea2a3c5470175166e2cd80ba8b5f1ec405d423f847e02ea2d6cf850175059e0b380ba8b4b18c405d45978dba02ea2cac6df0175164e45880ba889f113c05d45918bb202ea0c3c1870175107620e80ba8b0b16cc05d423d847a02ea0f4c1e9017504ae09580ba8097012c05d45838d7a02ea0b1c163017515d68a280ba8ae7388405d4399873202ea2b8c8cb017515be7f780ba86cf0d9c05d454593ea02ea212c425017514ae7b980ba8a5324dc05d4523912602ea290cc850175147659680ba8a03212405d437386e602ea27bd175017513be67c80ba89c3345405d44cb987a02ea257cd0d017512363e480ba88834efc05d4421a76a02ea206ccfd01750eb675180ba874333dc05d4375a28e02ea1b1d14101750c6e2e680ba8633164405d43018a3a02ea166c52301750b2629080ba858f164c05d42b58ade02ea152c59501750a162cb80ba839f073c05d42658b6202ea130c5af017508ee2ba80ba845315cc05d42278ae202ea10fc77f017508762fa800b107d07ee05d87d50c76293a0f2d2cf0ead074e22c83a503c907462d680ba822b02ec2b88f95022a21220c6cc1d0e222e7a0a3c0bb0ae219a474d412783a202ea089c1d30175031e71c80b1829e126203fc4971ae1006605d857503420a040e983e70032031c03f92bd02264ed40588927024e101446c8229062a209c2ff88a50796153c1b185ef1856333c0a384391991051e2be88650841050684a80ba822702ec06381d3039e0f9c1409069054a00e4265407f8176074c089894d018e006411382b50742016c03f83e7039e06840a0852307f90506459852b04761382089c0bb003201540e991bf00b6031c11383a107ce073c9da828503420ff40cf804b031901fe05d80c70032074c1f381cf0aea044c9da84f700fe0504113805b07420a1429083fc8283370c093c1f920b5044e05d80190226001402d894d095e147418041138226249c06383e70502132c0a388248227031c00c83e70342002400884b7024e0504092811301761644306850682270a0482d840511b213bc2ff83330cc22a22063c0bb00320f9c14081a10436031c6818113251e1cdc37083cb05920b1c24541138176044c00c821d04362e8c0e7821f03f602ec1f393b5124e12dc81141fb817616447cd81fa843f02ec08980c72282006410e8ba307ce14741ba8679263e249c0a993b4822702ec0e980c71a06006410d83e7039e0b3410f896704ca098413181771166354c089849a843f02ec00c80c7059a073c10d81d302ee08741f389270636087c1d18284843f086c0bb821f04c6349c43b84b9063241a4098431b8176450418d8375843e21dc69382651d3e21a218dc4b906321b9409884d50cf10b3605d8d0304361c9a142d0690301031e05d8019043e087410d8ba303a60f9c14081cf0342354c1d18f8b059a0a142a6854f07960b1c4b584b7025a12e439680c6850b02ec0e78f8b0032086c10f821d17460f9c2ba828526221d2c2be42858176074c1d18d53050a05dc2c884fd017614847eb8475033d0a1614280ba859b02ec7c5801904360e8c6a9821f043a0f9c14081cf07760f1418d8375059a3ea464187e8859b02ec5d181d307ce073c9da892706321c94142c0c70b221404290808108ea1102063c5291165006605d80c7003108ee88788aa83f712bc28040c7817607ec14283ad03a6073c6a983a3018e063411d82cd05aa357a166c0bb0a3a18aa11dc0bb237e074c0e7817719b208ec7c5853c8477043424b855c831b02ec1d18d530a42148c4598177041617cc086c10d1a79031e05d81d3075a0e8c6a981fb050a073c06385210a4622cc10590690319082e33c8177198e261c73b40c78176074c1d683a31aa607ec14283e70502073c1668897018e0a948188039041609ec11d8ed0859b110483480bb1ee2063427591750a7907ee05d858907ce15d40fd81d3010e148c84482850a4222cc95e8451075a073c91683a1050249fc2a2840d0c2e16a20fdc0bb0b120a141d681d307ce0a040e78ba3059a148429184511aa60e8c45981770cf209dc0f081fb0a8a160c0a98fa9081a1c9c24d931f0c1e24f42464583817607841428679039e0eb40e9817711660e8c6a983e7050215140a98fa9081a1c9c24d931f10d612322a2c0bb03a60e8c6a983e7276a0a8c36886790ce639dc7888f1b0d7616da166c0bb1746074c14084830102151416645799cfe3cfc2748f208a8b0a1420685850af90a1605d8285039e0eb444485450af20e8c2c18589803202ea2c1c0bb18b6074c1f381a10a3a14840408011129a4ed4025888722bd15e605d81d3010e48b4290895b0601151605d81d30746354c1f38df32282073c45981770e4e14a624d848d8e4e05dc2468e7910220bfc2db448d93f60bfc346428591120a1405d81a10096067a142c0bb03a60eb41d18d5307ce37cc0e785750a560384294874f174609d42a28579091a181414287248af302ec2c883e720124ed41518d25261625f22a2c0bb0b221f7c0c0913102a514ae45981770e4e1382294c0bb22821644070924512b613f224dc517130e39e21d6c529075a209c44643ad817614a4413840503420a0445783e7075a126c9da892700ae33d224dc0bb03a614a441381a10502) (ReplayFast.packedGroup 6 0xbec708804d1be10bee04f85f485df37546d28de109d21d22175c2cd0bca3a743198aa1247a42d41de874e85af037c18082cd00aa0aac06cc11b02321b4436686030c6617a40578dcb1c163b6c015823901b10aae0b8811901be23cc796417182e207c61d385ef1de905c630880df02e21fb491385a882e318440cf861103e20b340b8839b079e037c089812703a20c04284811b1cfa0aac53a8a6d13c617cc2b585bb149a1fb453f8765150245e436589a28557056c0ae8b9705da2c7400586cb0e9105c6308812706020b345318bc502ba07c430740df86020b3428480df02e22f44155851515850aae16680df0c6a3cb20f8c301059a110c0cf417183e2211c31a812702e23c2c1d383a50fda15f434690f720da0aac7444171908e1674175815d272205c43dc87ed0f4a1ebc68241f185f60bd4682800b1521037e16682d705de07c406f8af083e30b5c177857d0b5607c2177c2cd17a2037c5d842d7859a18d43f682c3874e17bc0c742ab82ba1ef214fc34906960f846614225a2663a720f6cd5508723b620e6c72713f61ec479f418f9df210dc77941698452343a0a2c67f0b5a1f443378704800302d40898151047e000424c8e3f087234ca000c0b50cfe11c42368527028a0c64000850904c205a437386792316179c0058f81081e11d41e683b70db61c647ea86cd0a0e12140ab811d053e063c4fb82931d6610e46a6418f83661eb4407818f08360acc2648bbc831f169c9e58b7482d31c1412488d5044a33b4366841b0d0a04b40b783a6828b02d41d18d53025b357c21c8ef2800302d400086b90cfd000635280b50d721b0c06386f90e2611d431a831104d63c347a0918b1d6a3bac7ab852709be0002063c6bf1ea102f629380b5816a02f403e8451018e0e9c2f786b50d763c2a063c0bd08a201cc03e907908fe0e9c2f786d10dd102f605a82c90a1202f409381130d721a542da8a78804f009c47d87c1093d02f605e82cd02264c4c1d385ef1dea1b4498981511c5e3bcc1598043018e053c97c85db049e3a92063c0250d4a040c25488090f2201bc176849905561b2205ed313074e17bc6af40b782ba196205ac2cd016a044c0a840b5818e0b2409380b5016e051205ac0c7016a07441308127023a05a467782c9031e05dc186812d0afa1cd405e87d4831f031c08982cd02d219e40e68d76816b0b340b48679018e02d40a2811303da063c1c682c3039b0b5c0e6817d0d863a2a0f6c0b5024e05140b482c902ee07b4204857c83db0b2405a812702ee07441308113028a05a40638cef059a0bbc2be87d50eb61c5c25f837f233a123c2f781ed1c71123e247827a85df02d40a2816906f2440c2be414582d2031c1668113262605141d385ef0c3e03ca05ac0c7059202d409380b7906e063c98983a6816b02dc05a82cd02d219e430e82d79c96393c361822482d30bbc0058229018e0b2416685090c623e041249313076a1b9c0b483a30c8a044c30e82d68c8b09bc0cf461d8566073417a86c885af392c71286c316fa2fec529893516362f0c14882db1b3e2d2c08b8c5682d30bbc9898249059a18c4093800b018e0b24081818f106e45fc13e81691c720b5c72542ef801608a406382cd074e17bc0898631223238e430f85da818f0b34039807d20f2044c23f83a70bde054406342c38cfe0b246c386c3059a2fec52981270a1204e44b98d3907be18c4322416982d235da0c5c269216d05a67918043004a19fc677818902fa062c164861d00de08dc093878d1d1639cc64882ef074a0e9c24f82431d2a0c3c0b48e67066a230c85b86150586047414c82188f1b33bc41b878d0c3e090c6238ed48f1b3f041218ede8c3b062c0be81890f1a1fac33f87df0c3a1f6474547df9e1a1f6636184a68c3b19fc09387891fba010c838861d1e81062e0c5817d0312010c012867f1e2a3a3c0938fc11de21804121806f0f1220b47ee904f085e0d44843478183be04d4053809f0f021f1c0fa46b78d6e0fea3e4ce43086e38fa3dacf3f1e6a1ec621b8f288f3f022c386479b9e6a1dfe6be84391e511d8e5eb861b14c51d660bb8ac907451d3e1d38cc107491d2e0938a628e932f143a1c8c918191cb64978e9c896712cc1b346af8d5e46ba395c4a32139103660f840c8e4b43ec75a47118eba1384675470d80920ae4429890f02be1e6c3fa8040860710ec0dc40d98572022c02386a50206036475a82911396266479786c51e61036615c8103198609c4019828d07120c0c73e80d90fa51bb67968edb1c160ae444046e5968e0b6c58b46e182b6298a36fc3df27962ef236ec99f1129151660087650a891af6068811c8d4f0ad40a046918c0611d2346ca6514c519ce0af815b13c119be39e8bd48c8b302453d88c517a918c6114829a89af135c79886a70cfd18be25985268c573b6c79888431ae1185e4e086ed0f0613445508acc89e313c479384371e79183e73e8e7b086e39fa12ac255074513c67a984f11e8d18361ca89668bff046c08c809b06f516c64db8140869f0d3c2d84443810e049c21f443b823215ca0dcc1b9088610ec6b94445888a3c7a21dc1b908723c7a064c2a90f69024e06480cf0126160a1a7c5ff069e10ea2ffcf2d086a3c8227bcdf709ed17d60618e7c887716c421d8f1c89fb13f423a854d20ad17664ec876f13b513f618c871309f9)) (q (ReplayFast.packedGroup 6 0x3ec0dd418f88361f820bcc17902ee073c3ae412d88362f52063c6c3018d048627186b11d15031e35c80c681f705742a040df9cfa34fc21c8e7a81bb0b3422040c3858e121a017c19f0186049c01740db81b642e2017c0df071200cc0618355000610fc92984f504c204647e7802f0586037406d91b9031e096c1268eb881bb0c642d4800b07ca08f449d402f887e0d549298389278a00cc08c811301b203742ed8fcf06323394017848b233a03ec673835d26d6130433a8359084503ee24580fb20821a8c805821d081e108c2a5835881f708f42d440df844e0e240178f9481bb42e48dc854881b70a5c21984371d6503663e48e4081871df40cf40938a4e000e00182cd018618d404983a701b2075484180db0bd2368487340db859a000c0438093074e03640ea83e302920e9418787ed018618d40e8834d0dfa40bc2ca81f90c0614f42d490b307f6125c64c8eda81b3024c1d387ed074a0b34061863503a2000c04380d922f216542f285e70cfe1c1439e80fb130a2f5206cc00301260e9c3f680fb0a79024e06182cd0006021c06c81f90fc240bc31985ef08b21c1469685e504064b54187867f0292493439e809317aa2ba423f861907e5036616680c30c6a0744001808706021f842f78459061e036c06c81d481b70b3431a9083200e05241f1902f068a180c2ee40d9880e3edc3978e9d22f249344c840c3859a000c043819e81570e6c4e3409f82ba263a042c18f1de9016e52982f513ed01161d2845905563bd2001c003060a000c08b81d1203100c61a181a50965008623882951629000e18082cd01be016c06c84430232046c0428005004200cc01880af03be011405580c3059a037c06c811b00b6011400183010886369404280311b2e05fc6dd83a70fda04646c78021006602bc0ef80ab0d4a040c6db82eb04720ae44e58dd080070b3406f805b01b20c042218119023602140108031006602bc0ef8045015600140018def0186398430082391eb5000e16680df00b6036418084430232046c0428021006200cc05781df008a02ac00280c3059a037c06c805b02360c040428005004200c401980af008a110c08c81df0156000c6f5817f1bfe0e9c3f6811302060bac154809e80070b340ef86a50206022c001870d1c52030e67391b28007022c02681210186000c3bd880505621e643f984a52366036c420847102ba010476f8ee10bca3a72055c43702061b3c15587c91cfe373c706835102420b3c0018edd05620f5a022c30101b2021401980af00620084166811b0232110c02d80ab0f92077c7908e7b1c123724022812121f6022c46940ab860203640428033015e077c0188021059a037c08d81190886017c02d81030a1218440fa812d1cf6112c7048dc91c7e01143fe808b024205fc42887770ef63bcc3c987bf0f320e9c05580a9166a0c74238846f035607bc06e874105c22f52096c28d0c7217940964253829e2c520fac7ed074e17bc7794085859a036408c805b010a1fb41d385ef031e34b416b408581b20b34042805501be0c0408d81190886016c0fa822504a60b5e81c8632859f022c429425382060aac36582531e423b7473f8dcf0f3e3832129c4371db209142d442258cc242fa0fac0d9059a021402a80df0602016c096825303ea08942f282ab874a11640c742538b821bf438042258602036416680df00b6021402a81f522d202bc09685e5023604642218113024e142414b8ad5044a0a44129429784a210ca129c3011b4a339c9138253048305743a4422580be0ad44fb856b161a489c86f863709ba0e1c099838d222d07d608d81190886044c08186d1210a02bc04f8dd11ba61cf467381f517a9027e1488225162a27dc04f8edf1d023c8c3868e0e844b11c414b41f187aa008c1498b14825b04b48028822825b1b3c56c86cc81b3016c06f8113024e074418082cd033e03640968e9d0c661dfc2e386030c0e43cc36685a90e9207c433b83cf17aa1d7c99084870a9a0894382866d24d207b419d82391a99089615a86e709ba298c50881330eaa2b82096c2cd00b6074406f819f01b217942f3867f0e0a1cf45ea841b025a0e9c1d281f122f243dc85b81f520da41d408b8ac90a3d07d654b82e105da2bca0f8c5a919ce05c617083d081b31fb41d385ef0259016e02d87ed03e1016e09380df01b20b34089819f03ea07c4112800f00b60e940b8906d06d63f0402b90f7023a16a406883cf003630cc1234171874a089416681d102e2165487b85e50bce17a485b867f0e0a3ad400d805d05261cf408b86cb1525016e06f80d9059a0744089819f044a003c0f8812703ea3bd422c805b02e20b3c2048903134e1af202dc00f00ae016c08e824101a216a44818594844b0b340f8812703a20c0415a82ab1dea11641128175201a21fc96a902f0b2a181c12085a88557049c0fa8301056a0e94112906d1f8205d480690f710fe21b42d44225859a07c40e88ac902e245e42ca91b30bca179c2f48a1f0cfe1c1475a801b044907d6180883703e21fb40fa8170844b0a4c8de41f586020b3481091eb044905c618082cd0e5e16a43a4879b079e350c2748d7e81b30b3418080df02360464221835502e2044c16b8085021e42840108033015e077c79682ab0d9a2a1406c87db0bc204ac1eb8b1513ee239c15081370e5e07d43df82ef0f02) (q (ReplayFast.packedGroup 6 0xb47d187d521e61b341d883bd02ee1574967867701be046c3f8416d86be0fec62783fb06be0f847af803f11ce491c9aa91e90d1e47ac810929f01be0eec1d880c30c0a15740b6802d074a0abc1fe440191ce00fc0cf8f5f189e491a1f0c35f244e0fea0a6c303008a141c0cf854d029a17fa1d9c2a50b2a43dc2f6901687333f3c8148fd7033d0e2636186bf1d110d7e5f88af117610d2e2f5813e862b2e843b48b8885f72be456142bb8e261a4487942b3945e1c0c50142ab8ad616ea14fd1ff0cc60edc366812b0da10a6e08988b284b335c41ad8dca842b34ac70584391c11081e25a84b10a4d070653f82ef14c5053625b862e820f30cc2d4824f0486096475a8cb719961aa47e083c68137149c1814095816213ac35382cd000600b404d8095193a1a3c39689c0812b1a9c001802d03a2026c1d1859504e6025416681270162037c3a4815d05f61d2a04dc09b012a1a9c00181d1016213ac33d8107005a01dc10a826b023605340d4c2a9040d053608981271aa60aec2ca83870e920604384874b0712103204dc0950d4e2b2404d814c83232c5421a814e829b1a9c04a80b109d6041a04dc603000600b439c81d100e209c408d811906f6043c0a688a10696026c37a864102dd053616684671e71041e166867f0fc204b4126873d09aa1c1204ac6a7000600b40e882cd0226049c05884eb106e05dc2ca8095020e06442698ceb201a13543bc8400820f02c427586a7059a000c01681d1024e05dc2ca80950c06041c7d0814d0cfe063c328414d861e438c155829e820f02c427586a7059a000c01681d1024e05dc2ca809502ae0ad40a6807121c609ac08d8195020e0aa418a887f027e0e0c37384050226049c1fd814f0302194420683e1142106061cb91c6829b044c33f818f0fc204b43a4874b0ca228442c6808f0eaa146c5b34095824e05dc089839f04e609bc13481910cfe025432880f310e902563a483fb02260a34047809501e62f543a58a110ad21d54098d3b116cd03ce8e38137112902560818e411c3e34cc71480951c7d02c630182290016423c2098007052a09247c0915f07660ec41da83b7053602c40988b270b8a04ac0d48641060614ac1cc90930c5a07042f7835f02ee03cc0a68206826302c4005908f0452104c3018295017a0502079c181026203ca058c29b0016423c11484131f020ec41d9915f0492180c14a816902ce15c427086330c62103c36c82b304d6046c1c18d53016238ba159c0011c82063c159429b8016423c11484131f020edc8af8603052a0e9c316827304de19fc181812b0536000475a8e4105261b22209c00b211e180c23a85850b5a02d2206c7dd1425094e7fb8bf084170b4453042078d0e094a0aac2c70aad053601a814d01a1041e41b817519ae1442079c11b0232205a030c0b700fa0754164807500f611441668509007e354c066806101e6041c6eb93130216364c0aa821b04c640cc40f93550a262214210868900ca142a0aacc25046e04369ad8db8820f02dc03e806102220332079c07d1166075411b805f007e1a94226883510c203cc1cb8413238e293462f888502ba1ee4099929281e71d8c5de8b670eea15943db4061816e01f416488b3184a3eec0ea8451059a01840798dca80c33d14083867900c23d4a083d15f19ba0fac3298885231633ac0aa8e8909d23d52079cf1d046e1a94226883310623eac416904f1db6098c39240b7859217bc07992d3032a0b3484488b308a2075444280b7218e492a05bc679007e39ac20680b71e223714083853c81e7114416682c9016a4bd40898119015e054427385db1c6238cc71b898d1bd103a603d902c80cb2a8484f8722807f043401f91eb074500fe468868f054a3e8c1d887d521e604342f7803f189e0dcc3678621087e123c4598065041500fe08690a5054a0dcc08992270c4218b436283a70bde43cc7d184fb0762123c01f8667040e151c0b980f2807f0a941b9810d0226489c313862d074e188485286c521e63e8c1d8848f02a2313c01f853f04c249441d882a50b2a05dc22581810236166201fc2a5244e18b485286c509f604342f783a70c4e16541b9811302a2040c62786a502ce09940bb845101d23364375803f0bf21892247c2290ac10436627810c88df28442d78a6288db2f14513899f17ed112e1528595213e2a84802872921e5043623682c911ce1a3c8f4902123d60eec1d881770886234422c83a522e239bc0868103244e0b0c2288503051a112a086d02111ce47ac4689171074a1164347846d0592110c0bb90ad03aa04343b6899c88db0a947b582648897397c73a8d3d0eda1aba221c5f3113629d2220c6e5177910fe7dd8166886b19345854425872e2ec2206c0611c090fce1cb8a0287c32f542b683df0e82213c42a8f610f0e4bbc5b1861b14950f3607384208713100c405861a86b34e4460843558b9e17147fd83b313e10d3653182e714910d266e68dcb086a37221a1c49721150c46163840a85f729fc177c76515010bae0f98faf0abd09d631b91eb226508361b18d0f052a083413a863285af336c29e42c3a0421a3c32142b188e23472155cdf90c7d0a5e3978df904d628842ba42958dc616b212dc23f0a26109408b840c849b1f8406f818302fe34ca0fac11503e9080e028850083eb3b3428941ab8b6e2e540ad8a7281f7) (ReplayFast.packedGroup 6 0x457c03f809f087a183a04fc04d006a1264024827304e206a415486cd0d1e1a4c92380290d6e06046ee8b0a80ff00d424c804902ba1b4413882a90d9a1a4c4c14067809200d40e782b5009a1264766805121be122c7af868b00ce424c83484dc80cf073c8348ecd00a2014c02a835b084e08dc36882731f420e1c6a98e6b09d205741698ed7194e381a026c035058e406402881f4806b067c01a82c721661b1411f4035833e01240dc8093005a22cc01a854d040e248c0614035833e012401a81a10aaa00f40618cd30d8a0f5442589d0806b0b1c0cf81b9012600b431187390a4e0ad4024855708ca05bc01a85c50db2408429e879b09d2037c16a8067009a067c0dc8049090a073c40f86cd095205da033c79b09d2037c024907305aa013610a810b1ae100d60dc8527056a0b1c0cf8093005a188c39c85570092137401a8011000a01340338cd319b6235c0ea406785aa0b1c0dc8527033e024c311855b031d0136002801108ca05bc0268149019a1f841d1903d06da0de4483809f01bd01360b587ed025900d60dc8527056a1374163819f012600b431187390aae119c02485d7006a032c00f814300ce03343f090f1009a0ad416387390aae06e40968363009d019e02482d500fe019c0b64035806a062416a818f80fe05b20c4c049025b075408fcc4f0a7900d60dc8527056a137401a82c7033e024c01686230e72155c232804906c6107c027806785aa166c68e404f8c8e274422e89ad255e012c4bf8cb90ad6220a026c11f055226b2024c049033e013410f80430092026c18180030c4608dc15a81030d4a049c0898067009e39040e68edb0c02062475a803921e23bd40c7820d030604b47f38a63178a284415b93c28313026c1818003046e040c35281890cfe1b344e581a50572045c10a418982061a943628f31091646bc08b82911b95013e10f80670092026c18181d10226049c0268ce10086000c01686230e7208dc081818902fa1f8406f826f04d205dc75a8edb06a216541cf904f0f963eac24088fb1e6619fc2688acd0d8a1bc479880f3009d087e02680491ae1077e14f825a839b049c04d8303000609a49c7818f01be03ae57e8a62809b012404d8303000612f40e8821f012a049c2458f5901d605bc36981df09aa403438280df009a10e424580eb1af208dc08181171a3a09340f6804f039a063c8788d4c849b30b411b894f04d235343f0802b064616820efc09b0606000c10f809503a210e40248f5902de0ad4061854d09ba1bd43788d3319ce049c6bc81df02ee47ac6fc8d7d022603cc3a9840c843f0c0c0e890b308720124616809b060607442bf41df809210e4616809b0606000c11b81d101be0934026826f04d235340f681cd0afe02520e6c43902061a946bc899909160a4408b8d1c826339940be8e2a823f19fc3ed843905260f22024c09b022a430c04a868f0606000c11b81030d4a046408d804904da2b44042841b043e109c08f81311db6342c70541319c26376c7ad8ee8823f10dc0e68dcf1c1a3b741a882ce8093026c1818003022a430c04a81190ade119c1bd811f0236049c3458ce7046e040c35280af03be0c9c1a88131086e373c706802b05220124167808b1dba1ddc13387d3236a0212098c09b022a430c04a80af0606000c08c856f08ce0dec08d868b0d1e339c03886a50262099c1a2c6ed1b9504c604d83030006025409383270226021413b841b043e0d143da813114210d16042837f21262b24278832316cd04c618180850836044c093809b000613a43078a63003a2ec480687551efa15ac09843278eb24a9a10fc41b17890696362847f012905ce10f80c1815600fc04d846301560f4c068868f02e6191c011803f01260304130809b054a142436790f30faa3e8c01692cf0e5211cc1d883bd13e2081c84f86d908ba05b426e856b026606c43d687a5034a3dbc04e81ae834b04cc1d18d530332017c3f04173807e026c36680950da102ae54082ef015629fa068c303007e298c540876514fe044c4f180ab824e1cc41b180ab148a29bc3f68a4d102a000c14f8a6d064e0b6c52b8f93149102ae1148141024e4a143d6880f027214240558a4d092a1b9c26440ab86c629141fb8731071e0b6c1768a5714923e4c51f401d94822f5c4638a62801f12bc0b981a5081e181c11b86c5099e1a4c347921b23ce08c44a085731d32003c001801d0226012c05585ef0d8e14f2055c30f07c60d1482f81a919b602aa00ec005001e4b7c0ea8cd913560344000830f003912be0b981a5081e08dc36689a903b616c424580c3234e1544254c5e50626012c95744a597f6294c4cf8bd0817b485425786630179127e1ef8bd28933024c1818086891f37946d584e91bad11de5ff8973145d115640887cc887f11641d2817703a606ac73543dd9ec21d8a125c3dd04962f52209c0e50239081611f82370a3a3b1c28082271f2a08140cf41a5846e104a05cc1a5021e02e401e440f9a9e103c6a5825d1d55104e28084cf0a39103e12782511acd0ff6270842517622fb44e28beb0226286c09b84cb08ed06e622a81b887c31a9435f86ad1bb61a446ef435f85921692157c2f7162905b61fd835f007e05b415783e10606429432384eb0bca008c63f83bb9f2213cc31e82610fed0abe1fd82a502da0d7c09383e1007e0c0c04d8003012a))))) (q (q (q (ReplayFast.packedGroup 6 0x30320cdc46102ba16345ea8a5b07be0fbc22482d88313161c50841598172002c0ac818907ca12543738113024e066c2908435034a2ef40d78bc4834b406c1c98b97140a16bc5c8419b871a040c065820f034a066c20b817f1472306c2928bfa82ff1da453e817f1801062605c869503122ef45e281af17ae0fc40658525160906be0058b0b0226049c23741898d2a002c46f83970ed22dd457d8b830226049c1f985af1499056600584590bde211c1f2852105f60e6c1788b0a8173062405c81590452002c0b381af108e0bec28a839b040a16fa0d7c38d0226062405c81590016049c06581a50836066e5eb8a11177a2c2c0cd83db2506035497941a5886a068c1c9815b17ae28445de835325b1068e18a8b9c83372f5c5088bbd17a22c2c32487a91ec24b640ab93090345056605c81890af902e60e68509034a049c1a886a50312044c05c8363261a339c20d873b17ae28445de8a630b2e1dd400e8a41167e1cc4201819b02720f6c42f81590f521eb413f880f0fce132436b831f03c5029e05381ae817306941018227063208fc289882f0a32045c05c890111a9080e0d28127022606240e6850902da080c2d4839b17ae28445de8a6317aa159c09c8caf0f521eb47b0880f18f2131426480d50a6e1b9c39e88d5035e02740538b0b09160894491420382da0e340d28113039a142420d8a11177a2f542b38139195e1eb440784c5099214dc3738ced0e7a0c3c0d7879d014e2c2a0e6c12703120c0c2b880d1039a0e6c2d481f580fa116a0e6c57102262f5c5088bbd17aa216465741a5824e354c22c81a508d60a520d2c1890226063c5eb8a1117122ef4531861317a9063e6a4839318c506267e7845903120c0c03e852883133f3c18c81890eae440c8538c51077e40840c7800b086a106c59581a385be2cfa0c7c2c905763f3c1c684590e6a10c43468c5302b6031c1c4870f09ea0d9a0c4c2c91f9e0e3422c83190e2a13e40c4818f02de1a0c7ac418f91ce3f3c72b86d112422b120c4c1270576183c20d86e1171106066288f8d01a505fe65f867c82e700fc24685270fda14e46a9416b8c5a188414a85ee82930f4459f41438d22147202dc63b069501363b48b67026e2842024c34f0a4e067c0158049009a10f4307805b116607540ae809f0151020e04186b68153298c53f840105dd016e0cf802b009a10f4307804900b622cc0ae868d01960a943ea84090a4640740ea405b805601340cf8c970886183a026c02b069e149c15a819f03460a1402d8c97006a1fb4026857d18a2034c4f79133259e182403fc48508e50136024834f0a4e016c01a87ed02da00ac459819f192e183c0af81cf192a00cc0268dc918ba160202dc02b069e149c15a819f0092073c64a805b00663724050804d805601340cf405b833e073c64a853b1b96016c5f889d9014628b202dc05b01420b2c47885d9138d016e0508f6d0ed2016c18d844714f9016e57880a30b0d01260158049033d00ae0cf8115069e067c08d8113024e04640818093046e01fc20d808504ce09b4057805b0c1e047c0a18a530ce600cc7048dc901160a4401580a90f261e5441687c7042243ec7714143833e0d3c08c811b012601fc20d808504da02bc08f805b0c1e049c284805f08860e7c0a18033018237247af815d05221d0c0058b1c82872fc41558b7c823f1afc085c6c31e59032e1688a7880b70d3c03f841b010a044c09380930a12067c02f815719d605dc838819701b20e7c87b87a101e63d84005805b026e29340cb87a11ec24e444f28b7880b7016c46092d902e501fe09380cb00fe13c2065c34f0a4e044c09384d501b2042c30780cb1421042e1a7809302fe019c042813701d60e7c22a40eb949605745b140cb869e149c093807f09e2135406c8137012605dc5b3834f099a13540cf80710236043c0e882b50fda1e0c1cf86fd0772155c95784230da2136203fc34f0a4e0ad40cf86e701d6183c675887f0329019e50689de809b00cc024836302da047c24b8f1c8093144c1018ecc806b354c1d1808480670124459804d006a1264024850d0066149c1a782710ae601447668141136e1b140644033858e00d424c8049056a019c85d8141006609cc13586c502de122c10380510906423400484dd061a1b6437a83871aa639ac2748f0080670ad40268141006a012401981cf087a183c041807f013f0d8c66e83eb06b615ea041c8e7248e3d7a03fc04d00ce012429e8033039e13a40ae87b50e4e0194189834c806700d4024804d192a019c16390bb093207540d18c4f013e03648cf80830196120c48c80330c1e05fc042826700fd032e15a90df0916449426e4083809a01240ea8c4f013e068c01a8c9501b200d424c8049019609b404180850b4605fc30740cb809a019c367868b056a050402486b701b20b1c01a849900fe3ad413380551f3e0214040817f06420024307830d202e15bc2a9861703022d9a04fc04d009207546278035211a24140b580510c1e246c3f684e90e4e1adc79a407f80ce1b3c34582b502820b1c85d807f0b8a19c410384dc80ff013403386cf0d160ad416390bb006a012435b8eb500fe2464242860f09d23cd413a847280ff1a941a24067806a019c24c86d104e2188c3668685083e1b3434780350092013464a82a901421adc6e54067806a01240e780672106) (ReplayFast.packedGroup 6 0x44c08c90710e2202ec03e800b0cc612542ba801d072a00ac06c84e10d920b6c09e40bb8876011c017807304da01c436883b304aa440a03ec00700be10ec2848157032e1e8c3d587a11ec2044c05789e517ae28c460e9391250a2324270854280e7011c0038084808b011c0038073093201140428fcf11aa04641d384950b5201c43688047000e021424c86cf19ce437c11689230bda036a039c0710d9e011c0038073092a15d401a802b010a235413380bb0c12039a039c071244e011c038807d0876149c18c8113022a05b436881190236001c042826d04ce183c26f80770d9e142402f8073015e0e7c0ad80bd0a0e05340948aee817b19ec3848f77213e18343e78755026606643d087a310ae1eac5028d651ec61c7c5ec40ab848202ba045ca1110fa11da039cced0566471c84c854480e3011c03882370932044c21d86350006001c02f808b0afa01cc7e781d2811701c411b804700160ccc31a8007008a02141d385ad092a0f946218b330bd6036c10292a30c2901c602380710d22430a038c07d00e210ec284800700be044c039800b01162fea039c509145a2fec03989728117022c8e989731459022e5078c7b161101ce1e9849e80e3011c0398071023d01f602384e1009101c60388077000e40d434886c30d5a3c3a039c047093218d457281d31f9e0bea023c11b08760b34164807d008e00fc03980bd040a16a2039c1270876114402386cf0d4a01cc0b6810b0d160a52023c43b024e011c16682c90a12001c02f86bf035901e605589e280e7049c039810d008e1afc045810f08760b341648509000e017c0d68079029e2f1402f80070876142416482cd008e1afc08981ad007e053c0c7811900fa2b0c128802901122ccc196849507de02bc5ea809102e5063e5378bb707222f020a7c05f000e10ec28482c9059a011c35f81ad082a10640a7897301822afc5fb414f807e044c03e889500160a5436089f711c61c7203cc10d029e0c3c045846908760b24228807900fa1424003803f0d9e063c304805b225a18dc14a8e5b0e6e427c3a480af02661c6c2e9418f887611443678079029e049c039810d0226022c23482cd00fa063c7d6860b21aa0d7414a871122d2072a0c7c03f061e01e4093811308760b34164807d0a12001c1c18387080a055c388846d0b6606bc0b885a8829f011c21d82c908a201f400383a5024e10fc01f86ab0e4e3c040bb866508860914730410d808e1afc234843b024e042e166807d0a12017c1d380b716fa2fec09d82ac818f177c17540af824e0702045c04708760b34228807d018e1b4405a85ad0226001c0a78469011602bc238847b1e66022415486fb1d6902be057833906563912057cebb055209441488a8e8117374423d8dd301120aa437d8dae808f10ec228811b0216011c23f86d117e23cb452a8f3a808f01cc08d810f011610ec164845100f201f408c83a7074a0d44187819d08d2011c399800b092a0f948b485eb0de602bc860836f07562114367821d277502be057807d08662a44148810d1bad011e0ce843b011601f41d383a5061e044c093810b00e6046c08782cd0592114403c850900be063c01f86cf0e9216a4023835d1fda10cc0f3836d06d615e2023c07d0b521d2423483a5023201e4081916900ca02bc11c857906de3cb40238db8833b067408a816c831f001c252818f11310676045807d08760e9c093810b059a0b242288509000e017c0ce81ad894a2fec52984911131067624a86f30bd625b20c7c4190b0e25cc5fd410b88761144085408b887611440038ef8808f1b0c2538e0d1dba2014045804705721e5c48741898a1e0c943774173912a28420b5c6010bfa3bba0acc21702be10ba09acc53173902e605c855681f314741b386910173081c491404d80a2067a018d35d0379001e00382b509c202e401882a504ca0b3415d8048806302e4003812709c2032c2be87330fda002c34a820f099600c41cb82c4806314340ae8113024e2f5c508876302d22d9c02683d90f6e1ee43d587a5035a064c04e805f0062047205cc007056a02e400181408173001c09384e1017200cc181850902b203e409a8749031e110c3af81dd0ec504d61c680f91aa6056400384e1026a489c8108463214a0b0c96781eb0f3a112a09ad133204103e68f58159000e02e4181850909c200cc08981270e92106c07c8351046e2f545eb8a6314221d8c2b6858b033a057420183df0f721eec9d993b10f0a04cc09a8b67073a0c2c3c187e50e121c2c58581e311de0ebc13f814882d3298c0ae801c82b30e3400380b906061a94089812709c212f41b187ed02e6354c14f815902d615d41248169076a0edc298812b11fd05ae05c8303053e1fb41b181d1056a1bc4266930502de02c4329881c82d30e342ba83b102d505661c680b906060a7c27081730fda0d8c3528113024e12f4111821b02b21b3c36681690ca60cfc1be816b82d60e5c3b582db165105ae5eb859714c62ec45088b3f05062d9a0acc4e1012a012205cc2cd03e9001e05c8159013606240b58c27071a026c0b586cf000e0d8c22c85ef061e044c14a83e50c12182c55385fb070d06260ac80b9013600fc3a481890b520e6c0d7cbbd17aa00fc5eb81270226298c1948a10831301f45d74159817205642be81d7022606240d2812703361a320d2cbc5116a)) (q (ReplayFast.packedGroup 6 0x1602f81b9024e00ac01280051e3a00bc01380371cfa0e941a883a700be41c41b590f7008e00ec12180430002040c00e403ba746338401d4047874e000465b803b00360bec2d48ae50c420a5201dc247235100de0008043020608dc13793a300de1e247ee8e7d20e205ac2164027800a00940158fc11912017c00081f904d23c740218103216e0e9c1d290f706d200dc75a824f004e0bec2d48ae50dc63a2a01bc457048e0762017c0010592017c08e8261008e00dc7e0826903f242dc01d8c8b19120e9c14a90f7005e16a419a9378806f0004164804700be047401b803f0c5a188431383a7052a0c3c2d4810700360cec02c9071106e015c1b5849308f2421202cc2431cc900de00082c9008e0b34284838d006e1292023c1771cf900ee13481f91bf6016426782311a1e22f201bce7d00be098400082c920e220dc87b857d0016343c01d82fb006e09bc9d1403b846e082400d403786a2017c021800102060bec037839f0f1202d4416872b209e1ab4776402b80be067a012c0071de9001600281831de900763c7904e800b055c02f8025046e093c1218eb503c20074002803909fe00dc087819f074a0e9c19a802b005f0b049d4401d800200bc1668025049e3ad4121825d046e055c0be8113074a00ec02f83c7005639246208ca5210a016400e8369048d00be012824f1d6a055c02f805a804b055c02f802f27460094023805b81c243c4056404780020b340898e4100770ce40a8402f80023c74021810300de1e247ee806700be0614023802f1e9e03840c58ee6805f000478e8043020601bc3c4804702fa3f74033878b1f56017c166803b023a044c02d802f02a1016e715805b1c99019e27485fd085d016e02c8001059242dc4bb837104d20a1c27b8726808f3f74416860102b100ee0be8f1d1c8200041668043020601bc3c58fab137a00be18e833d06723ad40f985e31e6500b6011865480430cec24a400180020114348848b023200040228691091603c423a8021043a00b400584d7165500b60008045057615f2010c0010286011200ec01302390006022802f0606008418084df00021b140238013000e1f841348113005a1a94284801d051a195c7c8803b02ae016c36e854480b7011c11b8103060e1f4c4168fdd0c5607b40208f25108635ba01dc3030002011c311801300421b1400e8877040e00b432b8f91005e00ec06f85070e32321c0ad80ae805f008400086c500160072010c0010d8a191c0238013000e1f840898623005a0c0c04d8127056a008400586630fda194c338848b0746171419f8ce7018621cc10380d520e2117426e80df026600bc03c815d163a0b6c5a6402f813603ac033840d005e0ff40ae8c790ad62c7407187b680430c0c00086c50026001c3f0803b0226142402d83a30faa02bc3a4817300422f542b6869716cd016e04d812700021b140238013000e1f84137839f0eb2170c04d811d135603940a5801e80030c0c36680010136077c04a40218a1203cc46240018d9a000411f80b0800342941818301002619fc02380070076044c016800117aa1cf438286ff1962081c28381571422142436f40018d4a011c311802d0e72004c00387e104de09a436683030602000418e805b0042045c10a8ce703da0ae41e840218cfe11fc154816d00420ac421c8dc880b7004c181830109be19fc01d8113008e08dc28481031db63ad4383829303de272c3e182b90fae0854183854504c2045c23f82a903e212144fb855709561aca000c0130606044c00081510d423902023c3030126004c0238117000e1f841d283a71f9e016c2d6867f08fe16a40b683cf056235c202dc3030026024c00387e1074a3f3c08980450c6a000c36285e50c66181c00e800b26421f442d4870502920b845ea8bbd14221cfc2e840478606004c08980450c6a024c26f80030a12001c3f083a5074e3f3c24586030d8a0a540a285a90a8a10641e785d101150116009819e80770744181402f80f2292c4ef8a4314b204dc053402b8262356200ec6cd0c8e008c2f2800709c20c0c00985c303a2044c24587e10826128c28e937b13563d649288c310cee153400e862304de0a541d18151054e00ea00ece9d074a0e9c283830f06d642ba009c047003a004c1148d0f005618cc30190c280570074009800b198601c4003827302360464479802e80270074003802b0236004c1398271005f11fc0d440138876046c089801d00e200ac36686030026011c00185a90c6641d434981710496001c32784408057046403888f30039004e00e8071008e0a9401785e50d8a00ac7d190f307620ef474e8271008a004c2254045803a00bc2f2843b00e21b14879864700460eea017d0a500e100ae03881191d7d007603886d1008e00742f5802b09c22134023843b003a00ac27081d104c204640898127000e021403886d10d9e016c3238023008a1d14272823d005e03b401a402f805e13d4929837b06d60d943904045808e10ec00e802b04c2046403886d10c8e008c184800700be10ec284801d008e00ac0e880710da21b3c02d84e10bd61bfc103850702ae065c3d1880d0f423d8433c8085005e0e7c3238023066e08cc044811902361b9c282860d1bc602bc1fc89e5037e14b429984c31801007600e804709e1007603886d1008e10ec0228157005e01dc0398267024e) (q (ReplayFast.packedGroup 6 0x89c37b400f80761a3c01385a90002018c017803b0d1e010401380130036479c9d48047001e17a431982c90085011e00093a921be08b4021c8bb0a7a000403481b502ba260200dc00100761a3c031909d005e000c01b80270026010c00782a918ea006c1d390690a7a1adc12f82c919621d3c40f84da8087000401b803b0d1e018c84e8a8903aa0f9c005802f0a12010401380130bd224f431982c91176016403392f905321f14934838d20220dac02d805d01aa010c000804680cf00042f483e708421d9c2fb8b9324c2207c16b40638026067a02dcc750ece4a441009061124d00ee00082c7007637f202cc001074a1164393817702c201a424d403b80761b3a023c0311301010e034853c80770004021848b000e00dc1f382c7012e015c0ed8027059222ec284803f008201142d480691302057401d4045800214f2021c03700821b3c31986610d990106009868b00860104367404380264b5a020c001058e1814243848b012e15341c08093037100de0008990804f00041b18990804b002c025401380020b1c043924b004e4064245868b00260d8c14a817b074e02da009c001010e00fc92582c7004e406401280131166017c228848b0ade119c34583d7006e4c640bd804307ce1424020803b800222cc3aa858d00760004459858d037e1ee43d28193032e04cc2f784592296424c1c3403b871a275a01bc0012496021c01280131166009c24583d708a2142401f8007006e04cc01d838d0ba6010201dc001004e492c012808709160f5c0038037007e004c09988b308a2142402f803b00870574020c001015100ee00088b3032639ac2d487a107360f7201bc001010e13bc01b83a5016d00de21084ef074e2882017c001212d009e000924b0ae5009600092d3010e16440ca401385924872005c00112e9001e00081d4800b01ec03a801e800300ec012802707ea0004009803f022600bc0028a25145e002c22789f7144e31644e282ed05b61c2434e89f314050016013802f004a0004009803f000e00145ff8525006e1d0a002c025000e163c01380010016113c00287a91ec24e447e68b1d172e0bb416d8add09122d32002c027000a4a1458b8cb917d5001e01383d3005e001c0008013007e009460e8c01089e1dc4607402f804a009c1fa8001002600fc089873b10fa150c04880370e91009e01b802717aa2f140058001002600fc0028113024e05a2013c007160a0004009803f0e760f7c3a480ab1896132c5de40138026044c50880130226009c53e80270026044c020802f0b0d0106009811300020b242468586804f294c009c027006e2f141638041000e009c012812702ba01140098c4b08060ffc7c58bc080270114002802502ba010c16380410026009c7ed87b70f564a0c5d5856b19724ec40d881b316062d84099809d00160f0c25181f7166e0b9455d4045804e0f7c1ed8bd500162c2a021c037058e01040038027004a049c5dd813911322f0c2c68c4b0a1e0ea46364037802614a40004027804e1dbc00080370592009c021848d02ce0ba41a08b54806f00dc021c0270ed215f400582f5164900de013802502260a94017804100b2018a017c2a5000a049c00082290016123416685bd005e05dc01b85ad098218ec0f240378026044c0a883a30ff500be00982a5000a1f54058819e804f00941fa800517e215ac017802716fa4ec4603402f804a1ecc0008167045215f2013c007005e0f4c0128027181605746258bfd0fda15f2013c127054a010401b848d07ca1424290802680830dcc000402f8ea2009400280010afa08a40058167041e172c1294025805e1d2c01281270002034416480c0805f00bc093868c805f00bc0938a790e9600940938001089e0302017c127005e1a94105868d0016290c16f8f8b148d00be352812714ca002c17a8a44804b044c09389e2800b01040938a6300b6010c020800517aa009401d802f0ea21d840dd8329177500be012805b008601040028bd507be049c0038045005e016c00280430082044c0cd8bc4808b01045de40258082000401f8bd7000200fc02d8043008200145ea83df0ada00943238113024e100c5e28a5b0ec62ef43db89b3008d0016000841d0076010c0208127000a2ef45e28a630a4a2f5a002c0450d86001202dc41d0001010e0898a11008301040008113004a198c01f80431129011e06e80008083010c0208a528087010402180250cc600ec000841d024e29e45fd92850f523d849c88c06808b0094331803b0cd2049c00082a5091a142416481fb004d010e02182270002059c00383d3015e1d24055939118961edc3d58325059a36541b94043844e00040b38041054a00fc1d682cd006d01061138113024e0004352804100860114023868d02ce01660cd81a4808f010c35281130b0d01160218113008a010c02080010d4a089c09392850f523d843b787690a82059c1ac40458ede28ca021c2270016010c000816705ea2c72021c00b0082001c17a850f0226049c4fb868114890106020800b00760bd458b40418082010c08d830480870004166825b01c1010635280628077132c000403787a6049c53c8bfb25061ea47b093910f7900be5e480fb189500961638025203100ae202892a804f04d40d584a4804b089c08b90bc800b004c002401d99e60102002c1b90002001402284511ae1) (ReplayFast.packedGroup 6 0x17c40cf80291fbe031c037848e80d300040198059001e00fc0338411039e033c02d800304f6379c03a803a80b30b1c007808700ce016c367802d04c200741b980690ff2000416387330c8e008c007805b0006075466e83eb00da14c413b827b0de60cc400284bb00b101b61f58cdd0e660e8c1978867079608644424069858e003c1b9805b0d9e019c043865d0e66191c0118e57005a098400e800321d612140cf804f00f60f2c7d983e5057d00ce033800f010e198c042803280cf024c0074063801e00fc00d4055800222cc007803f031a27ec2a1812318cd013e16383c511e9012e09980498ba60702019c001001e00fc29e814905ba019c592402d801e016c229401d86be003e163800b00c6098401986cf0da2003c399865d00da00040198049003a003c0ea8c8d047a00d2007c0010066003c00e81d50096012426f84e1030200b2025c001009600cc368801d0cbe19840cf8c9502da317424b8dca8097000400e812c8067018c005807700e61ce407c804b00d201542708033003a05b402782d5092e35fa027c0010259012e000806900aa13840198063003a002c1b1812b012e033c3668071009e055c025406981160154031800b00d204ac2454069800201542708033003a002c0348311025a05cc35b8c9502da028c6ea408b80e601dc39c8063001603e4045409782561d32045c2c7000200740ea81c300e601dc39c806304c2002c02786cd00db121405c404f800201542708033003a075436280d3009e05cc29e816d0d6e028c16a8dd5192a35fa027c2c7000200740ea86c501a60154270803300e601dc39c806304c2002c00183630ce2033c258808b0aae01b4139804f00e30b546bf81111a3d01b6000805509c21c9c00e8363019e01cc14a8033052e1f8406680a105aa347a02ac07300ee018c130801d0a4e0154000800f00ee00740ea80630a4e060426f802d261a0004039800f00ee00740ea80630a4e060426f802d052a32341d18d5309161b141b18003019e1f8413881a880c70b1c0008265056a0eb4295801d001e000c0dc808d192a09cc1a485cd025a106c4ae404b858e00042958509003a003c4e989c712fe0c043f6806d006622cc4dd85a7046a14b4297401d803a0004163804b039e37f429384df001e01a4016401d80960072016c5451779003e038806300e6025c130800f08be0b1c2c186470059003e04b826100e2018c0398077001e026c04f80558002002c02a409f800201c40318073001e0754646809f052a0e8c6a987e0813f0004034800f025a1adc16a8d7081370004034809700c6003c001805f04e609c464a80a509161b1400082a900e2018c039800f03aa06a4646809b0ab2354c14a809e814b0004130807100c601cc03b800f00a200f402ac1d501ea121402a40978002018c0078003074206e41388c95017e15cc03485510b62427404b4071858e000425e8527006614ac22288ba80c7000402484bd033e003c2cf80d9027604e4000806903aa03d43458685140613040b94055858e1ce49a28922801f12f4007801d858e000429588fd004a0d8c1f5823b033e316c214848306b6221411e894c801f01a403183e7146e0b1c00084bd0476099429384df00e2003c16a8003046e1adc6b8842900a201547058f1d1db6035c00e406380c62c2c25e800f05aa0b7459f809f058e08ec132828f0a4d027e00083fb0d6e029412c4063801e0bcc04f80631649027e000800f05ce0f4403882d500060a0499c80190d6e023c4148c671ae2056c76680531cf9026e23f8190812f11fc0644095830e1402049c05b218d02461138316811b114c1a7408b8b920d52044c22701dd021e9898002810b42c40014083845223c203ec00315c901e6114895080ef18a400140738c46000a034c68f204200041638c4f1bfa00fc034804b0a4e122c7ac80030e2a05bc473804d012d01c60e781c0801f000429e92b1058e000402581cf0476099429e85272446003c03982c7000208ec132804b0a4e073c73e90210e12020c038407389f24082025c00100ee162418080330536142403981cf00f240848f58709009605b4913861108860c2c40c881b0ffe1e9c0468197092e1562025c00100ee16240d0804a80f3000403b8589034201e4025c09f009501e600080770b120c04019829b00e6073c03c843d0d6e35fa03cc0010d6e251c0e04077858e0684205407389c20b1c11d826500be068403988fd0097012c0cf407380020b544ea805f039e14f48f58177130e037a038c0df09f21e6a037c001014101a600085d480cf2c2c031c76516450176451900c80b718b40014059834e1c82023c001014214ec15782d50a120bdc4fb856b0b761dac09c86bf0539010e2128b708077241c00f88d7077a45aa01bc4b5059214740cf860308be160c0cf851908e9006e01d8bfe801f00044df815b131d003611d81a10c6e11ca001c00f0b26003c349848b0002003c0218f9701ee03f402381d5001e0a041b1803700061a4c11d831300320e9448189eb24ee0034366925b0035011e863800e8087003c34986cf001e1a4c2458001006e003c07f804311ce08ac29e4043800200940ea4041847606da01bc00f0d2616c2007c00f189e0004171803706c614f201dc5431779009e517813917fd006e12b8678802700044e3897f133e274a007c037001e)))) (q (q (ReplayFast.packedGroup 6 0x42144069800611d2033c0011929019600181ff0011018e001843080c30004117405d800601aa02dc00302c5016616a800880ab000c199404f8012000c2bb404b800615f2024c003107d011616390ba80833db4004403f858e26e201ec001116500ee5548008807300049aa4037800200f2019c2c71fa900c60008080805b0be4004402b81460022014c49d0011008e0018c1a80430004067401f8002040200ec00317f5006e0018bd0802f000c5be4015800628b2009c2fd0011004617f8008801f000c5f8400d8006000434d40098002271c0018001001227747c5869a8013000c00086d4800b0004293845f01124e840f49247006d000e0338001000a003c004823b02ce207c28082c700020024007803f001a073c0e087550476059c4598c5f0f721e9429e8265000a207c0ab8013000613bc28480212236336a001c2c700260024006800f039e08ec0b3800502ee0dcc02d80110005004e004800f039e08ec0b3800500b60172006c00f0476059c0e7800500b60d8c47e83eb001a01742104011801a1e0c04386cf0cf221ec451901702ea4c7c00181fd1245003600084ec801300240068001013a003c01f853d02e6028c28983fa801b00041638009001a22ec00281d50386055c0078373007e0044823853d02e60624031813911ba1eb43d2810903250046163800d000a003c1b9805b000600440bc81250eba326c0a88039073e09f2008c009000200140ea81c3001e00fc0b9801302720042009c2c7001e00fc1b9801a801b000400281d503861644007400980024c34002800f089e207c1b180cf001201bc0068013083636f2009c00106c6033c0078003046e1a94009844d10623f746c783571b91004e007805b08363702008c00f00b6000c11b86a51b1636746cd844d10623f741ab8d98801b000487c89c680130b1c000838d000a003c227930d0a56142440f8363019e055c1b98003001201ec66d801280130b1c00081d500120014007844f103e4c341b180cf06e6016c451801f22d61ccc11483b50132071c2ba4009800a071400583630e66005c004801102ca0e8c2d683e50ca60a2c51a4005858e000400680050022002400b8033001e021c323802300b6395c367802d04c200741b980930d160054014802b00620754163800f007e14d448d863700fd00c6007805b000624844fc92a680570b1c014801d001e0dcc0438005001a016c367868b002a00fc001839f006100a61638001001e0dcc0438005001a016c367868b002a024c0088009002e191c0118e57003a00fc00181510cf200a4896892310ee17b4145802b0a9e04bc01d92a70a6a075201dc00103aa0fb480083a280570b1c007808700b61b3c0028373001a054434580150cf200a44918093000637d41d18920805310ac98f4015852a19c40a884b9193d003616380010066003c1b980050022005c02d802d0a12007401f81cf053600341b18cdd07d64e043738421008204cc049819f00be00541c685d3033229bc3d184ad101a131c2b189d1162a0bcc52c4015800204cc0e78509001e00fc03485d31305003600081cf000a004400b802d001e00fc0068093002a040402080450043073c0078cdb00c20412006c00d002b00040018033000a4e040fe81cf20d2003c02d86cf0126248c01484b91be90036007805b033e0b1c00080050022005c02083a3071a007414d81cf0066003c043802d0a120dcc01f800300be099c00a8065001a00ac9aa4015839e003c01f8003011e0f9c21081330ba60664537865914da1e8c2b19240801b007414d81cf0066003c043802d0a1200fc0018065057a039c0254005801e016c001800d08ce00140cf400d8ade0b1c000803b039e005401080670066003c04386470046016c72b86cf005a098400e8373007e000c24291ed1362013c345819f001a01241c283870a160f0413184210aae40cc25d86db068d0126001839f04ce054c1e6403b8002003c0198015019e000c024807500f600ec0ea4049801e016c0cf4015858e0004010800f010e191c011805b0d9e00b4130801d06e6000c02481d51236101c242804f00aa00542ab9167070a0e2c133819e80ab00cc007805b10f2067a024c021001e021c02d80030092249c151836080930b1c1f3800303fa0084007805b1cae1b3c043801d06e600fc210804900b2015409f86090d3e07dc57a404980020f9c2108133039e00741b188bb00060084033802d0a12003c01f822100da0e34024406d858e00041f38421039e0d8c033802d001e0dcc01f806d206601a4082804480db003c02d80031a7642d40fb868880d3000400780610426033202cc3e7001e016c0018387073e0154210887b0942249a02ac00f00b6000c07481528097012c2104021858e019c007801d06e600fc01083630052073c018c03100aa0a22018c001003a22ec007803f0e4e3a0c0af8c8680530074007803f0e4e00a42218e8280530004007803f003a22ec28b89fb05ce0522010c00100ce00cc007808700b6395c367802d0a120074001802111762a849b992a7071a00a413c805f00f60014233856f01aa235c018800f007e0702014c00f00b600a2010c067001e016c3678021005336d40cf4021800200cc007805b00ce00fc00e8727000608dc3528059076215d44598411039e072406780690746219c18e82950042) (ReplayFast.packedGroup 4 0x55c0ad807f0476067c022806b00a216e4272402f87d608ec164819f0c1e014c035402d8592009c7e7805b1fd2196c26080348057008c1648001003e009c0e78065009601ec7e7807300c6056c73e402780d20094024401f80460b24003801f01ea01bc0cf401f800a008c027800701060b240328067006e0f8402080390ed200ac5fa40058096000e7c5800c8003008c1648013000206840e7915f005a01ec7e78077000a018c039806502b6048402e40018046007c16480130a0201640178067000200dc013816d00f216b40218002804f00dc03282a100260ddc0368f2f1406192c2d68026806f003c0368014805f01946b8401f801a007c7c5897b005d00b68af804a803f008c16484f500ae00dc023802d00ca0164038805704c2070c0aa8467003d01c648c8c34808f03fc7c5802f8096457c003402d80aa0242011c0230b4a16440e1802e804701c4046401389c200f40068f8b00961fb402783e900f215d433586f10d32223c03a80130036008c00b802d139a011c03e4013809e0044356801317ae21745618047a64601fa01cca7d002900260a3873306ce437c25d80950071000e0018047001101fe00181a280f7000c346407780060aea03ac00301950006000859e80e700041cc4071800613f2037c0030d2101b61a1800880d7)) (q (ReplayFast.packedGroup 3 0x6c0058733176200a4006804f039e00f47c5801910561c9c0bb875f1d19001e000803d000a004c0038a11177a006c00780411762237401487ad101e19f46e586e706ea0082007c00f0009001e0028007001f2c4c0274007800e00440074007800e004400a4007800a08a40a08007000200f4284801300760f4c3d687a5001a3e2c4bd8157046a005c3b4817f0e8e2e0a00bc013003a1dcc00b400180460b24000801f00de147200fc0550a26117c16493a1003e01340cf80c50061007e1648513003e01840cf401f8a26117c113803f016601349d040018002008c164801f039e009c01583eb19ba17ac0168075005e) (q (ReplayFast.packedGroup 1 0xf40058007039e33740048025001a000c03a815d27221ee43d2819f00be106c0cb40098452117c23e803300110036000803d000a001c0e78a6302ba) (ReplayFast.packedGroup 0 0x130002001411481410a12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31292 : (runProg 6 (evenMask 217) (s31292,get4 s31292 0) p31292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h12 h24 h34 h60 h64 h76 h80 h88 h96 h98 h99 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31292 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z927,Z5118,Z927,Z927⟩,⟨(R u29 Z1568 29),(R (R Z5851 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2591 49),(R Z7120 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4040 u60 60) u124 124),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1070 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1974 u104 104),(R (R Z6254 u34 34) u98 98),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2812 u39 39),(R (R Z7357 u34 34) u98 98),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z347,(R Z4527 u96 96),Z347,Z347⟩,⟨(R u24 Z1222 24),(R Z5455 u96 96),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2238,(R Z6578 u99 99),Z2238,Z2238⟩,⟨(R Z2994 u124 124),(R (R Z7695 u34 34) u98 98),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z569 12),Z4768,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1407,(R (R Z5650 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u109 Z2365 109),(R Z6852 u99 99),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3325⟩⟩,⟨⟨⟨Z35,Z3737,Z35,Z35⟩,⟨Z970,Z5173,Z970,Z970⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5960,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2660,(R Z7206 u99 99),Z2660,Z2660⟩⟩,⟨⟨Z261,(R (R Z4180 u60 60) u124 124),Z261,Z261⟩,⟨Z1139,Z5338,Z1139,Z1139⟩,⟨Z2050,(R Z6368 u99 99),Z2050,Z2050⟩,⟨(R u103 Z2833 103),Z7496,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4576,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1321,(R (R Z5503 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2273,(R Z6723 u104 104),Z2273,Z2273⟩,⟨Z3045,(R (R (R Z7735 u34 34) u98 98) u99 99),Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4798,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1460 u76 76) u96 96),(R (R Z5706 u60 60) u124 124),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6918,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z994 24),Z5208,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1835,Z6050,Z1835,Z1835⟩,⟨(R u113 Z2719 113),(R (R (R Z7249 u34 34) u98 98) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z290,Z4276,Z290,Z290⟩,⟨Z1186,(R Z5369 u96 96),Z1186,Z1186⟩,⟨Z2148,Z6444,Z2148,Z2148⟩,⟨(R u24 Z2859 24),(R Z7533 u99 99),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z492,(R (R Z4682 u60 60) u124 124),Z492,Z492⟩,⟨Z1352,(R Z5541 u96 96),Z1352,Z1352⟩,⟨(R u109 Z2316 109),(R Z6770 u99 99),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,(R (R Z7761 u34 34) u98 98),Z3183,Z3183⟩⟩,⟨⟨(R Z748 u16 16),(R Z4849 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5737 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),Z6986,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3889,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1017,(R Z5264 u96 96),Z1017,Z1017⟩,⟨(R u109 Z1905 109),Z6148,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2773,(R (R Z7322 u34 34) u98 98),Z2773,Z2773⟩⟩,⟨⟨Z328,Z4384,Z328,Z328⟩,⟨(R u24 Z1206 24),Z5408,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2197,(R (R (R Z6538 u34 34) u98 98) u104 104),Z2197,Z2197⟩,⟨(R u113 Z2934 113),(R (R Z7595 u34 34) u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z524,Z4720,Z524,Z524⟩,⟨Z1385,(R Z5601 u96 96),Z1385,Z1385⟩,⟨(R u45 Z2333 45),(R Z6830 u99 99),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u64 Z3266 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5067,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2529 49),(R Z7014 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,(R Z5139 u96 96),Z932,Z932⟩,⟨(R u93 Z1592 93),Z5858,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2612 113),(R (R (R Z7128 u34 34) u98 98) u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z193 u76 76),Z4131,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u93 Z1083 93),Z5317,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R Z6262 u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2818,(R Z7371 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u24 Z359 24),(R (R (R Z4543 u60 60) u96 96) u124 124),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1254,(R Z5460 u96 96),Z1254,Z1254⟩,⟨Z2242,(R Z6596 u99 99),Z2242,Z2242⟩,⟨Z2999,(R Z7705 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z579 12),(R Z4773 u96 96),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1411,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1411,Z1411⟩,⟨(R u45 Z2386 45),(R Z6861 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,Z5182,Z980,Z980⟩,⟨(R Z1786 u39 39),Z5980,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2667,(R (R Z7217 u34 34) u98 98),Z2667,Z2667⟩⟩,⟨⟨Z268,Z4215,Z268,Z268⟩,⟨(R Z1144 u88 88),Z5343,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2056,Z6386,Z2056,Z2056⟩,⟨Z2846,Z7515,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z441 65),Z4584,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,(R (R Z5518 u60 60) u124 124),Z1330,Z1330⟩,⟨(R (R Z2293 u76 76) u124 124),Z6737,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3049 u124 124),(R (R (R Z7739 u34 34) u98 98) u99 99),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z671,Z4803,Z671,Z671⟩,⟨(R u29 Z1468 29),(R Z5716 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u64 Z2452 64),Z6925,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z998,(R (R Z5232 u60 60) u124 124),Z998,Z998⟩,⟨(R Z1840 u34 34),(R Z6070 u104 104),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2742,(R Z7266 u104 104),Z2742,Z2742⟩⟩,⟨⟨Z294,(R (R Z4304 u60 60) u124 124),Z294,Z294⟩,⟨Z1192,Z5376,Z1192,Z1192⟩,⟨(R Z2160 u34 34),(R Z6500 u99 99),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R (R Z2888 u88 88) u128 128),Z7547,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z504,Z4696,Z504,Z504⟩,⟨Z1356,Z5572,Z1356,Z1356⟩,⟨(R u109 Z2320 109),Z6793,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3206 u128 128),(R (R Z7774 u99 99) u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4858 u96 96),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1497 93),(R Z5742 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z6992 u34 34) u98 98) u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3994,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1024,(R (R Z5274 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1924,Z6191,Z1924,Z1924⟩,⟨Z2777,Z7330,Z2777,Z2777⟩⟩,⟨⟨Z332,(R (R Z4412 u60 60) u124 124),Z332,Z332⟩,⟨(R u24 Z1210 24),(R (R Z5415 u60 60) u124 124),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2209,(R (R Z6544 u34 34) u98 98),Z2209,Z2209⟩,⟨Z2956,(R Z7606 u104 104),Z2956,Z2956⟩⟩,⟨⟨Z554,(R (R Z4724 u60 60) u124 124),Z554,Z554⟩,⟨Z1391,(R Z5607 u96 96),Z1391,Z1391⟩,⟨(R u45 Z2337 45),Z6834,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u64 Z3273 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5074,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),Z5797,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2552 113),Z7042,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z957,(R (R (R Z5145 u60 60) u96 96) u124 124),Z957,Z957⟩,⟨(R Z1604 u96 96),Z5862,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2628,(R (R Z7137 u99 99) u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z226 65),Z4149,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1107 24),(R (R Z5324 u60 60) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6276,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2822,Z7379,Z2822,Z2822⟩⟩,⟨⟨(R u24 Z369 24),(R Z4550 u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1286 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2247,Z6660,Z2247,Z2247⟩,⟨Z3018,(R Z7709 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4784,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u12 Z1416 12),(R (R Z5690 u60 60) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2409 109),(R Z6893 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z985,(R (R Z5191 u60 60) u124 124),Z985,Z985⟩,⟨(R Z1791 u39 39),(R Z5996 u99 99),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2676 u124 124),(R Z7239 u99 99),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z281,Z4239,Z281,Z281⟩,⟨Z1148,Z5353,Z1148,Z1148⟩,⟨(R u109 Z2115 109),(R (R Z6412 u34 34) u98 98),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2851 64),Z7520,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z455,(R (R Z4612 u60 60) u124 124),Z455,Z455⟩,⟨Z1342,Z5531,Z1342,Z1342⟩,⟨(R u45 Z2299 45),Z6753,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7744 u34 34) u98 98) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z694 u16 16),Z4816,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1484 93),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6950 u99 99),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1002 24),Z5249,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1864,Z6118,Z1864,Z1864⟩,⟨Z2754,Z7307,Z2754,Z2754⟩⟩,⟨⟨Z298,(R Z4326 u96 96),Z298,Z298⟩,⟨(R Z1197 u88 88),Z5380,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2174,Z6510,Z2174,Z2174⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z7580 u104 104),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z508 u76 76),Z4704,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1360,(R (R Z5578 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u109 Z2324 109),Z6801,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,(R Z7803 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4873 u60 60) u124 124),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1502 29),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2516 113),(R (R Z6996 u34 34) u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3506⟩⟩,⟨⟨⟨Z173,Z4012,Z173,Z173⟩,⟨Z1031,Z5298,Z1031,Z1031⟩,⟨Z1940,(R Z6202 u104 104),Z1940,Z1940⟩,⟨Z2782,Z7346,Z2782,Z2782⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4458 u60 60) u124 124),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1214 24),Z5426,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2214,(R (R Z6552 u34 34) u98 98),Z2214,Z2214⟩,⟨Z2978,Z7613,Z2978,Z2978⟩⟩,⟨⟨Z558,Z4731,Z558,Z558⟩,⟨Z1395,(R (R Z5622 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u109 Z2357 109),(R (R (R Z6840 u34 34) u98 98) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u64 Z3280 64)⟩,⟨⟨Z906,Z5081,Z906,Z906⟩,⟨(R u29 Z1554 29),(R (R Z5811 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2575,(R Z7060 u104 104),Z2575,Z2575⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3721,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z962,Z5158,Z962,Z962⟩,⟨(R u64 (R u24 Z1621 24) 64),(R (R Z5869 u60 60) u124 124),(R u64 (R u24 Z1621 24) 64),(R u64 (R u24 Z1621 24) 64)⟩,⟨Z2651,Z7181,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z239 65),Z4163,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1127,Z5333,Z1127,Z1127⟩,⟨Z2044,Z6350,Z2044,Z2044⟩,⟨(R u103 Z2829 103),(R (R Z7491 u34 34) u98 98),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z384 80),Z4564,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1299 93),Z5493,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u12 Z2257 12),Z6717,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3041,Z7716,Z3041,Z3041⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4790,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u12 Z1427 12),Z5697,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6908 u99 99),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z990 24),(R Z5197 u96 96),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1825,Z6016,Z1825,Z1825⟩,⟨(R u49 Z2700 49),Z7243,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z286,Z4247,Z286,Z286⟩,⟨(R u24 Z1154 24),(R Z5364 u96 96),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2128 109),Z6426,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 (R u24 Z2855 24) 64),(R (R Z7525 u34 34) u98 98),(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨(R u12 Z472 12),Z4667,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1347,(R Z5536 u96 96),Z1347,Z1347⟩,⟨(R u45 Z2312 45),Z6759,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7749 u34 34) u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z724,Z4831,Z724,Z724⟩,⟨(R u93 Z1488 93),(R Z5733 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2498 49),Z6965,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1006 24),(R Z5259 u96 96),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z6132 u34 34) u98 98),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2768,Z7313,Z2768,Z2768⟩⟩,⟨⟨Z321,(R (R Z4359 u60 60) u124 124),Z321,Z321⟩,⟨(R u24 Z1202 24),Z5389,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2184 u98 98),Z6520,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u113 Z2921 113),(R (R (R Z7588 u34 34) u98 98) u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4712 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1380,(R Z5587 u96 96),Z1380,Z1380⟩,⟨Z2329,(R Z6810 u104 104),Z2329,Z2329⟩,(R Z3259 u128 128)⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R Z4898 u60 60) u124 124),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u29 Z1506 29),(R Z5752 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2521 113),(R Z7004 u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3555⟩⟩,⟨⟨⟨Z180,Z4035,Z180,Z180⟩,⟨(R Z1038 u88 88),(R (R Z5307 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1949 u34 34),Z6238,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2786,Z7351,Z2786,Z2786⟩⟩,⟨⟨Z343,(R (R Z4503 u60 60) u124 124),Z343,Z343⟩,⟨(R u24 Z1218 24),Z5438,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2225,(R (R Z6560 u34 34) u98 98),Z2225,Z2225⟩,⟨Z2990,(R (R Z7691 u34 34) u98 98),Z2990,Z2990⟩⟩,⟨⟨(R Z562 u76 76),Z4756,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1402,Z5642,Z1402,Z1402⟩,⟨(R u109 Z2361 109),(R (R Z6844 u34 34) u98 98),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3318⟩,⟨⟨Z921,Z5100,Z921,Z921⟩,⟨(R u29 Z1564 29),(R (R Z5844 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2587 49),(R Z7086 u99 99),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z929,(R (R Z5124 u60 60) u124 124),Z929,Z929⟩,⟨(R u29 Z1569 29),Z5853,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2602 113),Z7121,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z190,Z4043,Z190,Z190⟩,⟨(R u93 Z1076 93),Z5312,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z6256 u34 34) u98 98),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2815,(R (R Z7360 u34 34) u98 98),Z2815,Z2815⟩⟩,⟨⟨Z353,(R Z4538 u96 96),Z353,Z353⟩,⟨(R u24 Z1224 24),(R Z5457 u96 96),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R Z2239 u99 99),(R Z6580 u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z2995 u124 124),(R (R Z7697 u99 99) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u12 Z573 12),Z4769,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1408,(R (R Z5651 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2382,(R Z6854 u99 99),Z2382,Z2382⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,Z5174,Z971,Z971⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5968,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2661,Z7209,Z2661,Z2661⟩⟩,⟨⟨Z262,Z4183,Z262,Z262⟩,⟨Z1140,Z5340,Z1140,Z1140⟩,⟨(R Z2053 u39 39),Z6377,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2835,Z7499,Z2835,Z2835⟩⟩,⟨⟨Z429,(R (R Z4578 u60 60) u124 124),Z429,Z429⟩,⟨Z1322,(R (R Z5506 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2279,Z6732,Z2279,Z2279⟩,⟨(R Z3046 u124 124),(R (R (R Z7736 u34 34) u98 98) u99 99),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4799,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R Z5708 u96 96),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2424 109),Z6921,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3850,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z995 24),(R Z5211 u96 96),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1836,(R (R Z6062 u34 34) u98 98),Z1836,Z1836⟩,⟨(R u113 Z2720 113),(R (R Z7251 u34 34) u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z291,Z4280,Z291,Z291⟩,⟨Z1187,(R (R (R Z5370 u60 60) u96 96) u124 124),Z1187,Z1187⟩,⟨(R Z2157 u34 34),(R (R Z6494 u34 34) u98 98),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u64 (R u24 Z2860 24) 64),(R Z7534 u99 99),(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨Z495,(R (R Z4683 u60 60) u124 124),Z495,Z495⟩,⟨Z1353,(R (R Z5548 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u109 Z2317 109),(R Z6771 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3201,(R (R Z7769 u99 99) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u80 Z755 80),(R Z4854 u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1493 93),(R Z5739 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),Z6987,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3979,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1018,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1018,Z1018⟩,⟨(R u109 Z1906 109),Z6154,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2774,(R Z7323 u99 99),Z2774,Z2774⟩⟩,⟨⟨Z329,Z4406,Z329,Z329⟩,⟨(R u24 Z1207 24),(R (R Z5409 u60 60) u124 124),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2198,(R (R (R Z6540 u34 34) u98 98) u104 104),Z2198,Z2198⟩,⟨(R u113 Z2939 113),(R Z7599 u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z531,(R (R Z4721 u60 60) u124 124),Z531,Z531⟩,⟨Z1388,(R Z5602 u96 96),Z1388,Z1388⟩,⟨(R u45 Z2334 45),(R Z6831 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5070 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1532 93),(R (R Z5783 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2531 49),Z7017,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,(R Z5141 u96 96),Z933,Z933⟩,⟨(R u93 Z1593 93),Z5859,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2614 113),(R (R (R Z7129 u34 34) u98 98) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4138,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1091,Z5318,Z1091,Z1091⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R Z6264 u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨(R u103 Z2819 103),(R Z7372 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u24 Z363 24),(R (R (R Z4544 u60 60) u96 96) u124 124),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u29 Z1255 29),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2243,(R Z6606 u104 104),Z2243,Z2243⟩,⟨Z3011,(R Z7706 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z580 12),Z4774,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1412,(R Z5662 u96 96),Z1412,Z1412⟩,⟨(R u45 Z2394 45),Z6884,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z981,(R (R Z5184 u60 60) u124 124),Z981,Z981⟩,⟨(R Z1787 u39 39),Z5988,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2670,(R Z7219 u104 104),Z2670,Z2670⟩⟩,⟨⟨Z270,Z4216,Z270,Z270⟩,⟨(R Z1145 u88 88),Z5345,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2083,Z6394,Z2083,Z2083⟩,⟨(R u24 Z2847 24),Z7516,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u65 Z446 65),Z4587,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1333,(R Z5521 u96 96),Z1333,Z1333⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z6738 u34 34) u98 98),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3050 u124 124),(R (R (R Z7741 u34 34) u98 98) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z688,Z4809,Z688,Z688⟩,⟨(R u29 Z1473 29),(R Z5718 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2457 u16 16),Z6926,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z999,(R Z5236 u96 96),Z999,Z999⟩,⟨(R Z1842 u34 34),Z6075,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨Z2748,(R Z7267 u104 104),Z2748,Z2748⟩⟩,⟨⟨Z295,Z4308,Z295,Z295⟩,⟨Z1193,Z5377,Z1193,Z1193⟩,⟨(R Z2162 u34 34),(R Z6502 u104 104),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7550,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z505,(R (R Z4698 u60 60) u124 124),Z505,Z505⟩,⟨Z1357,Z5573,Z1357,Z1357⟩,⟨(R u109 Z2321 109),Z6795,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3207 u128 128),(R Z7776 u99 99),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z776,Z4859,Z776,Z776⟩,⟨(R u93 Z1499 93),(R Z5743 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z6993 u34 34) u98 98) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4006 u96 96),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1025,Z5279,Z1025,Z1025⟩,⟨Z1928,(R (R Z6194 u34 34) u98 98),Z1928,Z1928⟩,⟨Z2778,(R (R Z7343 u34 34) u98 98),Z2778,Z2778⟩⟩,⟨⟨(R u103 Z333 103),Z4422,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1211 24),(R (R Z5416 u60 60) u124 124),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2211,(R (R Z6546 u34 34) u98 98),Z2211,Z2211⟩,⟨Z2965,(R Z7607 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z555,(R (R Z4726 u60 60) u124 124),Z555,Z555⟩,⟨Z1392,Z5610,Z1392,Z1392⟩,⟨(R u45 Z2338 45),Z6835,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5075,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1536 93),(R (R Z5799 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2553 113),(R (R Z7043 u34 34) u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,(R Z5147 u96 96),Z958,Z958⟩,⟨(R u64 Z1613 64),(R (R Z5863 u60 60) u124 124),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2647,(R Z7146 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z227 65),Z4151,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1108 24),Z5325,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2041,Z6278,Z2041,Z2041⟩,⟨(R u103 Z2823 103),Z7383,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4552 u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1287 93),Z5475,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u12 Z2249 12),Z6668,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3023 u60 60),(R Z7710 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4785,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u12 Z1419 12),Z5693,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6895,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z986,Z5192,Z986,Z986⟩,⟨Z1818,(R Z5998 u104 104),Z1818,Z1818⟩,⟨(R Z2678 u124 124),(R Z7240 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z282,(R (R Z4242 u60 60) u124 124),Z282,Z282⟩,⟨(R u24 Z1149 24),Z5359,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2116 109),(R Z6414 u99 99),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2852,(R (R (R Z7522 u34 34) u98 98) u99 99),Z2852,Z2852⟩⟩,⟨⟨Z459,Z4659,Z459,Z459⟩,⟨Z1343,(R Z5532 u96 96),Z1343,Z1343⟩,⟨(R u45 Z2302 45),(R (R Z6754 u34 34) u98 98),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7745 u34 34) u98 98) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),Z4821,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5723 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2490 49),Z6952,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1003,Z5253,Z1003,Z1003⟩,⟨(R (R (R Z1865 u98 98) u99 99) u104 104),Z6120,(R (R (R Z1865 u98 98) u99 99) u104 104),(R (R (R Z1865 u98 98) u99 99) u104 104)⟩,⟨Z2762,Z7309,Z2762,Z2762⟩⟩,⟨⟨Z299,Z4343,Z299,Z299⟩,⟨(R Z1198 u88 88),Z5381,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2175,Z6512,Z2175,Z2175⟩,⟨Z2893,Z7582,Z2893,Z2893⟩⟩,⟨⟨(R Z509 u76 76),Z4708,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1368,(R (R Z5581 u60 60) u124 124),Z1368,Z1368⟩,⟨(R u109 Z2325 109),Z6807,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3216 64),(R Z7805 u104 104),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u80 Z818 80),(R (R Z4886 u60 60) u124 124),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u29 Z1503 29),(R Z5748 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2517 113),(R (R Z6998 u34 34) u98 98),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3545⟩⟩,⟨⟨⟨Z174,Z4023,Z174,Z174⟩,⟨Z1035,Z5299,Z1035,Z1035⟩,⟨(R Z1945 u34 34),Z6207,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2783,Z7348,Z2783,Z2783⟩⟩,⟨⟨Z340,(R Z4470 u96 96),Z340,Z340⟩,⟨(R u24 Z1215 24),Z5429,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2218,(R (R Z6554 u34 34) u98 98),Z2218,Z2218⟩,⟨Z2979,(R (R (R Z7688 u34 34) u98 98) u99 99),Z2979,Z2979⟩⟩,⟨⟨(R Z559 u76 76),Z4732,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1396,Z5623,Z1396,Z1396⟩,⟨(R u109 Z2358 109),(R (R Z6841 u34 34) u98 98),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u64 Z3284 64)⟩,⟨⟨Z907,(R (R Z5085 u60 60) u124 124),Z907,Z907⟩,⟨(R u29 Z1555 29),(R (R Z5814 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2576 49),Z7082,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3724,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z967,(R (R Z5162 u60 60) u124 124),Z967,Z967⟩,⟨(R u64 (R u24 Z1624 24) 64),(R (R Z5870 u60 60) u124 124),(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R Z2652 u60 60),Z7183,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z244,Z4175,Z244,Z244⟩,⟨Z1128,Z5335,Z1128,Z1128⟩,⟨Z2045,Z6358,Z2045,Z2045⟩,⟨(R u103 Z2830 103),(R Z7492 u99 99),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z390 80),Z4565,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1304,Z5495,Z1304,Z1304⟩,⟨(R u12 Z2260 12),Z6720,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3042,Z7724,Z3042,Z3042⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4794,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u12 Z1430 12),(R (R Z5699 u60 60) u124 124),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2420 109),(R Z6909 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3385⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3821,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z991,Z5198,Z991,Z991⟩,⟨Z1826,Z6020,Z1826,Z1826⟩,⟨(R u113 Z2708 113),Z7244,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z287,Z4251,Z287,Z287⟩,⟨(R u24 Z1155 24),(R Z5366 u96 96),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2133,Z6428,Z2133,Z2133⟩,⟨(R u24 Z2856 24),(R (R Z7526 u34 34) u98 98),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u12 Z475 12),Z4671,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1348,(R Z5537 u96 96),Z1348,Z1348⟩,⟨(R u109 Z2313 109),Z6766,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,(R (R Z7754 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4835 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5734 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),(R (R Z6982 u34 34) u98 98),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1007 24),(R Z5261 u96 96),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z6136 u99 99),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2769,Z7314,Z2769,Z2769⟩⟩,⟨⟨(R Z322 u39 39),Z4364,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u24 Z1203 24),(R (R Z5400 u60 60) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2185,Z6528,Z2185,Z2185⟩,⟨(R u113 Z2927 113),(R (R (R Z7589 u34 34) u98 98) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z518 12),Z4715,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1381,(R (R Z5595 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u45 Z2330 45),Z6812,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R u80 (R Z828 u76 76) 80) u96 96),(R (R Z4901 u60 60) u124 124),(R (R u80 (R Z828 u76 76) 80) u96 96),(R (R u80 (R Z828 u76 76) 80) u96 96)⟩,⟨(R u29 Z1508 29),(R (R Z5758 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2523 49),(R Z7010 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3564⟩⟩,⟨⟨⟨Z183,Z4036,Z183,Z183⟩,⟨(R Z1040 u88 88),Z5308,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1971 u98 98) u104 104),Z6244,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2787,(R (R (R Z7353 u34 34) u98 98) u99 99),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4504 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1219 24),(R (R Z5440 u60 60) u124 124),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2231,(R (R Z6564 u34 34) u98 98),Z2231,Z2231⟩,⟨Z2991,(R (R Z7692 u34 34) u98 98),Z2991,Z2991⟩⟩,⟨⟨(R Z563 u76 76),Z4758,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1403,(R (R Z5644 u60 60) u124 124),Z1403,Z1403⟩,⟨(R u109 Z2362 109),(R (R Z6845 u34 34) u98 98),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3319⟩,⟨⟨Z922,(R (R Z5112 u60 60) u124 124),Z922,Z922⟩,⟨(R u29 Z1565 29),(R (R Z5847 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2588 49),Z7088,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z930,(R (R Z5135 u60 60) u124 124),Z930,Z930⟩,⟨(R u93 Z1590 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2603 113),Z7125,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z191 u76 76),Z4044,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1077 93),Z5313,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2019 103),(R Z6258 u99 99),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2816 103),(R (R Z7362 u99 99) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4540 u96 96),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1226 24),(R Z5458 u96 96),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R Z2240 u99 99),(R Z6588 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z2996 u124 124),(R Z7698 u99 99),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u12 Z574 12),Z4770,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1409,(R Z5657 u96 96),Z1409,Z1409⟩,⟨(R u45 Z2383 45),(R Z6856 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z972,(R (R Z5175 u60 60) u124 124),Z972,Z972⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5974,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,Z7210,Z2664,Z2664⟩⟩,⟨⟨Z263,Z4187,Z263,Z263⟩,⟨(R Z1142 u88 88),(R Z5341 u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2054 u39 39),Z6378,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2840,(R (R Z7512 u34 34) u98 98),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4579 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,(R (R Z5507 u60 60) u124 124),Z1327,Z1327⟩,⟨(R (R Z2291 u76 76) u124 124),Z6734,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3047 u124 124),(R (R (R Z7737 u34 34) u98 98) u99 99),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4801,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R Z5713 u96 96),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨Z2435,(R (R Z6922 u34 34) u98 98),Z2435,Z2435⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z996 24),(R (R Z5219 u60 60) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1837,(R (R Z6064 u34 34) u98 98),Z1837,Z1837⟩,⟨Z2731,(R (R Z7252 u34 34) u98 98),Z2731,Z2731⟩⟩,⟨⟨Z292,Z4300,Z292,Z292⟩,⟨Z1190,Z5373,Z1190,Z1190⟩,⟨(R Z2158 u34 34),(R (R Z6496 u34 34) u98 98),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2867,(R Z7537 u99 99),Z2867,Z2867⟩⟩,⟨⟨Z502,Z4691,Z502,Z502⟩,⟨Z1354,Z5567,Z1354,Z1354⟩,⟨(R u109 Z2318 109),Z6772,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3202,(R (R Z7770 u99 99) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u80 Z756 80),(R Z4855 u96 96),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1495 93),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),Z6989,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3988,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1019,(R Z5266 u96 96),Z1019,Z1019⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6156,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2775,(R Z7324 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4410 u60 60) u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1208 24),(R (R Z5412 u60 60) u124 124),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2199,(R (R Z6542 u34 34) u98 98),Z2199,Z2199⟩,⟨Z2942,(R Z7603 u99 99),Z2942,Z2942⟩⟩,⟨⟨Z550,(R (R Z4722 u60 60) u124 124),Z550,Z550⟩,⟨Z1389,(R Z5603 u96 96),Z1389,Z1389⟩,⟨(R u45 Z2335 45),Z6832,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u64 Z3268 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5072,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1533 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2549 113),Z7025,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z934,(R Z5142 u96 96),Z934,Z934⟩,⟨(R u93 Z1594 93),(R (R Z5860 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2616 113),(R (R Z7131 u34 34) u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4139,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1095,Z5322,Z1095,Z1095⟩,⟨(R (R u103 Z2027 103) u104 104),Z6270,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2820,(R Z7375 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u24 Z365 24),(R Z4547 u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1278,(R Z5462 u96 96),Z1278,Z1278⟩,⟨Z2244,(R Z6612 u104 104),Z2244,Z2244⟩,⟨Z3015,(R Z7707 u104 104),Z3015,Z3015⟩⟩,⟨⟨(R u12 Z581 12),Z4779,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1413,(R (R Z5669 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u45 Z2395 45),Z6890,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z983,(R (R Z5187 u60 60) u124 124),Z983,Z983⟩,⟨(R Z1788 u39 39),(R (R Z5990 u34 34) u98 98),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2673,Z7225,Z2673,Z2673⟩⟩,⟨⟨Z276,Z4227,Z276,Z276⟩,⟨Z1146,(R (R Z5349 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u45 Z2084 45),Z6408,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 (R u24 Z2849 24) 64),Z7517,(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4610 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,Z5526,Z1335,Z1335⟩,⟨(R u45 Z2297 45),(R Z6740 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3051,(R (R (R Z7742 u34 34) u98 98) u104 104),Z3051,Z3051⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4810 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1476 29),(R Z5719 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2468 80),Z6948,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1000 24),(R (R Z5244 u60 60) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1843,Z6078,Z1843,Z1843⟩,⟨Z2749,(R Z7270 u104 104),Z2749,Z2749⟩⟩,⟨⟨Z296,Z4312,Z296,Z296⟩,⟨(R Z1195 u88 88),Z5378,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2165,(R Z6503 u104 104),Z2165,Z2165⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z7555,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4699 u60 60) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1358,(R (R Z5574 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u109 Z2322 109),(R (R Z6796 u34 34) u98 98),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3208 u128 128),(R Z7792 u99 99),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 Z805 80),Z4862,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1500,(R (R (R Z5744 u60 60) u96 96) u124 124),Z1500,Z1500⟩,⟨(R u113 Z2514 113),(R (R Z6994 u34 34) u98 98),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4007 u96 96),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1029,(R (R Z5282 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1938,(R (R Z6196 u34 34) u98 98),Z1938,Z1938⟩,⟨Z2780,(R Z7344 u99 99),Z2780,Z2780⟩⟩,⟨⟨Z334,(R Z4426 u96 96),Z334,Z334⟩,⟨(R u24 Z1212 24),Z5417,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2212,(R (R Z6548 u34 34) u98 98),Z2212,Z2212⟩,⟨Z2966,(R Z7608 u104 104),Z2966,Z2966⟩⟩,⟨⟨Z556,(R (R Z4727 u60 60) u124 124),Z556,Z556⟩,⟨Z1393,(R (R Z5614 u60 60) u124 124),Z1393,Z1393⟩,⟨(R u45 Z2339 45),Z6837,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u64 Z3278 64)⟩,⟨⟨Z883,(R Z5077 u96 96),Z883,Z883⟩,⟨(R Z1552 u96 96),(R (R Z5804 u60 60) u124 124),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u113 Z2555 113),(R Z7045 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z959,Z5150,Z959,Z959⟩,⟨(R u64 (R u24 Z1615 24) 64),(R (R Z5866 u60 60) u124 124),(R u64 (R u24 Z1615 24) 64),(R u64 (R u24 Z1615 24) 64)⟩,⟨(R Z2649 u60 60),Z7177,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z4152,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1111 24),(R Z5329 u96 96),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2042,Z6280,Z2042,Z2042⟩,⟨(R u103 Z2827 103),Z7388,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z380,Z4556,Z380,Z380⟩,⟨(R u93 Z1292 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u12 Z2251 12),Z6696,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3037,Z7713,Z3037,Z3037⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4788 u96 96),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u12 Z1421 12),Z5694,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2411 109),Z6901,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z988,Z5193,Z988,Z988⟩,⟨Z1823,(R Z6000 u104 104),Z1823,Z1823⟩,⟨(R Z2679 u124 124),Z7241,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z284,(R (R Z4243 u60 60) u124 124),Z284,Z284⟩,⟨(R u24 Z1151 24),(R (R Z5360 u60 60) u124 124),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z2121 109),(R Z6416 u99 99),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u24 Z2853 24),(R (R (R Z7523 u34 34) u98 98) u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4662 u60 60) u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1344,(R Z5533 u96 96),Z1344,Z1344⟩,⟨(R u45 Z2303 45),(R Z6756 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7746 u34 34) u98 98) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4823 u60 60) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1486 93),(R Z5724 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2495 49),Z6953,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1004,Z5254,Z1004,Z1004⟩,⟨(R (R (R Z1866 u98 98) u99 99) u104 104),Z6128,(R (R (R Z1866 u98 98) u99 99) u104 104),(R (R (R Z1866 u98 98) u99 99) u104 104)⟩,⟨Z2763,(R (R Z7310 u34 34) u98 98),Z2763,Z2763⟩⟩,⟨⟨Z300,Z4354,Z300,Z300⟩,⟨(R Z1199 u88 88),(R (R Z5387 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2178,Z6515,Z2178,Z2178⟩,⟨(R u49 Z2895 49),Z7583,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4710 u60 60) u124 124),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1369,(R (R Z5584 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u109 Z2326 109),(R (R Z6808 u34 34) u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3237,(R Z7806 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R (R u80 (R Z824 u76 76) 80) u96 96),(R (R Z4891 u60 60) u124 124),(R (R u80 (R Z824 u76 76) 80) u96 96),(R (R u80 (R Z824 u76 76) 80) u96 96)⟩,⟨(R u29 Z1504 29),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2518 113),(R (R Z7001 u99 99) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3546⟩⟩,⟨⟨⟨Z177,Z4030,Z177,Z177⟩,⟨(R Z1036 u88 88),(R (R Z5300 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1946 u34 34),Z6210,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2784,Z7349,Z2784,Z2784⟩⟩,⟨⟨(R u103 Z341 103),(R Z4471 u96 96),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1216 24),(R Z5432 u96 96),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2219,(R (R Z6556 u34 34) u98 98),Z2219,Z2219⟩,⟨Z2982,(R (R (R Z7689 u34 34) u98 98) u104 104),Z2982,Z2982⟩⟩,⟨⟨(R Z560 u76 76),Z4752,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1400,(R (R Z5635 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u109 Z2359 109),(R (R Z6842 u34 34) u98 98),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u64 (R Z3290 u60 60) 64)⟩,⟨⟨Z908,Z5087,Z908,Z908⟩,⟨(R u29 Z1556 29),(R (R Z5815 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2578 49),Z7084,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z968,Z5163,Z968,Z968⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5872 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2653 u60 60),Z7202,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z247,(R (R Z4178 u60 60) u124 124),Z247,Z247⟩,⟨Z1131,Z5336,Z1131,Z1131⟩,⟨Z2046,(R (R Z6362 u34 34) u98 98),Z2046,Z2046⟩,⟨Z2831,Z7494,Z2831,Z2831⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4568,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1307,(R (R Z5496 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2269,(R (R Z6721 u34 34) u98 98),Z2269,Z2269⟩,⟨Z3043,(R (R (R (R Z7733 u34 34) u98 98) u99 99) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4796 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1435 u60 60),(R (R Z5702 u60 60) u124 124),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 Z2421 109),Z6911,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3390⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z992,Z5201,Z992,Z992⟩,⟨Z1827,Z6024,Z1827,Z1827⟩,⟨(R u113 Z2713 113),Z7245,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z288,Z4254,Z288,Z288⟩,⟨(R u24 Z1156 24),(R Z5367 u96 96),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2136,Z6434,Z2136,Z2136⟩,⟨(R u64 Z2857 64),(R (R Z7527 u34 34) u98 98),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z478,Z4678,Z478,Z478⟩,⟨Z1349,(R Z5538 u96 96),Z1349,Z1349⟩,⟨(R u109 Z2314 109),Z6768,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3169 64),(R (R Z7756 u34 34) u98 98),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4839,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1490 93),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),(R Z6984 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3467⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3885,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u24 Z1008 24),(R Z5262 u96 96),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1871,(R Z6138 u104 104),Z1871,Z1871⟩,⟨Z2771,Z7315,Z2771,Z2771⟩⟩,⟨⟨(R Z323 u39 39),Z4368,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1204 24),(R (R Z5405 u60 60) u124 124),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2187 u98 98),(R (R (R Z6534 u34 34) u98 98) u99 99),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u113 Z2928 113),(R (R Z7591 u34 34) u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z519 12),Z4716,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1383,(R Z5598 u96 96),Z1383,Z1383⟩,⟨(R u45 Z2331 45),Z6814,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R u80 (R Z829 u76 76) 80) u96 96),(R (R Z4902 u60 60) u124 124),(R (R u80 (R Z829 u76 76) 80) u96 96),(R (R u80 (R Z829 u76 76) 80) u96 96)⟩,⟨(R u29 Z1509 29),(R (R Z5771 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2524 49),(R Z7011 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3566⟩⟩,⟨⟨⟨Z186,(R (R Z4038 u60 60) u124 124),Z186,Z186⟩,⟨(R Z1041 u88 88),Z5309,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1972 u98 98) u104 104),Z6251,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2796,(R (R (R Z7354 u34 34) u98 98) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u103 Z345 103),(R Z4516 u96 96),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1220 24),Z5449,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R Z2236 u99 99),(R (R Z6570 u99 99) u104 104),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2992,(R (R Z7693 u34 34) u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u12 Z567 12),Z4761,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1404,(R (R Z5647 u60 60) u124 124),Z1404,Z1404⟩,⟨(R u109 Z2363 109),(R (R Z6846 u34 34) u98 98),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3320⟩,⟨⟨Z923,(R Z5116 u96 96),Z923,Z923⟩,⟨(R u29 Z1566 29),Z5849,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2589 49),Z7089,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z931,(R Z5138 u96 96),Z931,Z931⟩,⟨(R u93 Z1591 93),(R (R Z5857 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2605 113),Z7126,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z192 u76 76),Z4047,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u93 Z1082 93),(R Z5316 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R Z6260 u99 99),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2817,(R Z7370 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z357,(R (R (R Z4542 u60 60) u96 96) u124 124),Z357,Z357⟩,⟨(R u24 Z1227 24),(R Z5459 u96 96),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R Z2241 u99 99),(R Z6594 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z2998 u124 124),(R Z7703 u99 99),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u12 Z575 12),Z4772,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1410,(R Z5658 u96 96),Z1410,Z1410⟩,⟨(R u45 Z2385 45),(R Z6858 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z979,(R (R Z5180 u60 60) u124 124),Z979,Z979⟩,⟨Z1773,Z5978,Z1773,Z1773⟩,⟨Z2666,Z7216,Z2666,Z2666⟩⟩,⟨⟨Z267,(R Z4211 u96 96),Z267,Z267⟩,⟨(R Z1143 u88 88),Z5342,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2055 u39 39),Z6379,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u24 Z2844 24),(R Z7513 u99 99),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u65 Z440 65),Z4583,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1328,Z5516,Z1328,Z1328⟩,⟨(R (R Z2292 u76 76) u124 124),Z6735,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3048 u124 124),(R (R (R Z7738 u34 34) u98 98) u99 99),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4802 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z5714 u60 60) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u64 Z2443 64),(R Z6924 u104 104),(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3857,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z997,(R Z5224 u96 96),Z997,Z997⟩,⟨Z1838,(R Z6066 u99 99),Z1838,Z1838⟩,⟨Z2734,(R Z7265 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z293,(R (R Z4302 u60 60) u124 124),Z293,Z293⟩,⟨Z1191,Z5375,Z1191,Z1191⟩,⟨Z2159,(R Z6498 u99 99),Z2159,Z2159⟩,⟨(R (R Z2887 u104 104) u128 128),Z7546,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z503,Z4694,Z503,Z503⟩,⟨Z1355,(R (R Z5569 u60 60) u124 124),Z1355,Z1355⟩,⟨(R u109 Z2319 109),Z6774,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3205 u128 128),(R (R Z7773 u99 99) u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4856 u60 60) u96 96) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1496 93),(R Z5741 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),Z6990,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3990,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1023,(R Z5267 u96 96),Z1023,Z1023⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6164,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2776,Z7327,Z2776,Z2776⟩⟩,⟨⟨Z331,(R (R Z4411 u60 60) u124 124),Z331,Z331⟩,⟨(R u24 Z1209 24),Z5413,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2206,(R (R Z6543 u34 34) u98 98),Z2206,Z2206⟩,⟨Z2946,(R Z7605 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z551,(R (R Z4723 u60 60) u124 124),Z551,Z551⟩,⟨Z1390,(R (R (R Z5605 u60 60) u96 96) u124 124),Z1390,Z1390⟩,⟨(R u45 Z2336 45),Z6833,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u64 Z3272 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5073,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),(R (R Z5787 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2550 113),Z7039,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R Z5144 u96 96),Z941,Z941⟩,⟨(R u93 Z1595 93),(R (R Z5861 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2626 u99 99),(R (R Z7132 u34 34) u98 98),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4147 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1096 24),Z5323,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z6272,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R u103 Z2821 103),Z7378,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z366,(R Z4548 u96 96),Z366,Z366⟩,⟨(R u93 Z1281 93),(R Z5463 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u12 Z2246 12),(R Z6616 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3017,(R Z7708 u104 104),Z3017,Z3017⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4781 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1414,Z5674,Z1414,Z1414⟩,⟨(R u45 Z2398 45),(R (R Z6891 u34 34) u98 98),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z984,(R (R Z5190 u60 60) u124 124),Z984,Z984⟩,⟨Z1789,(R (R Z5992 u34 34) u98 98),Z1789,Z1789⟩,⟨(R Z2675 u124 124),(R (R Z7238 u34 34) u98 98),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z277,Z4238,Z277,Z277⟩,⟨(R Z1147 u88 88),(R Z5352 u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z6410 u34 34) u98 98),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u24 Z2850 24),Z7518,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4611 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1337,(R (R Z5529 u60 60) u124 124),Z1337,Z1337⟩,⟨(R u45 Z2298 45),Z6748,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7743 u34 34) u98 98) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4815 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1483 29),(R Z5721 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u80 Z2474 80),(R (R Z6949 u34 34) u98 98),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1001 24),(R Z5247 u96 96),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1844 u34 34),Z6086,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2750,Z7284,Z2750,Z2750⟩⟩,⟨⟨Z297,Z4314,Z297,Z297⟩,⟨(R Z1196 u88 88),(R (R Z5379 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2166,(R Z6504 u104 104),Z2166,Z2166⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R Z7578 u34 34) u98 98),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4700 u60 60) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1359,Z5577,Z1359,Z1359⟩,⟨(R u109 Z2323 109),Z6800,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,(R Z7801 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4865 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1501 29),(R Z5746 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),(R (R Z6995 u34 34) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3505⟩⟩,⟨⟨⟨Z164,Z4010,Z164,Z164⟩,⟨Z1030,(R (R Z5295 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1939,(R Z6198 u99 99),Z1939,Z1939⟩,⟨Z2781,(R Z7345 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u103 Z335 103),Z4442,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1213 24),(R Z5420 u96 96),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2213,(R (R Z6550 u34 34) u98 98),Z2213,Z2213⟩,⟨(R Z2970 u60 60),(R Z7610 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z557,(R (R Z4728 u60 60) u124 124),Z557,Z557⟩,⟨Z1394,Z5618,Z1394,Z1394⟩,⟨(R u109 Z2356 109),(R (R (R Z6839 u34 34) u98 98) u99 99),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u64 Z3279 64)⟩,⟨⟨Z904,Z5079,Z904,Z904⟩,⟨Z1553,(R (R Z5808 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2557 113),(R (R Z7058 u34 34) u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,(R (R Z5154 u60 60) u124 124),Z960,Z960⟩,⟨(R u64 Z1619 64),(R (R Z5867 u60 60) u124 124),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R Z2650 u60 60),(R Z7180 u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4162,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,Z5330,Z1114,Z1114⟩,⟨Z2043,Z6288,Z2043,Z2043⟩,⟨Z2828,Z7490,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z381 80),Z4563,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1293 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u12 Z2255 12),Z6713,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3038,Z7714,Z3038,Z3038⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4789,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u12 Z1425 12),(R (R Z5695 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2412 109),(R (R Z6907 u34 34) u98 98),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,Z5194,Z989,Z989⟩,⟨Z1824,Z6008,Z1824,Z1824⟩,⟨(R Z2680 u124 124),Z7242,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z285,(R (R Z4244 u60 60) u124 124),Z285,Z285⟩,⟨(R u24 Z1153 24),(R Z5363 u96 96),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u109 Z2122 109),(R Z6418 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2854 64),(R (R Z7524 u34 34) u98 98),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4663 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1346,(R Z5535 u96 96),Z1346,Z1346⟩,⟨(R u45 Z2306 45),Z6757,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7748 u34 34) u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z722,Z4824,Z722,Z722⟩,⟨(R u93 Z1487 93),(R Z5732 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2497 49),(R (R Z6961 u34 34) u98 98),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1005,(R (R Z5255 u60 60) u124 124),Z1005,Z1005⟩,⟨(R (R (R Z1867 u98 98) u99 99) u104 104),(R (R Z6130 u34 34) u98 98),(R (R (R Z1867 u98 98) u99 99) u104 104),(R (R (R Z1867 u98 98) u99 99) u104 104)⟩,⟨Z2764,(R Z7311 u99 99),Z2764,Z2764⟩⟩,⟨⟨Z308,(R (R Z4358 u60 60) u124 124),Z308,Z308⟩,⟨Z1200,Z5388,Z1200,Z1200⟩,⟨(R Z2183 u98 98),Z6518,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u49 Z2902 49),Z7586,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z512,(R (R Z4711 u60 60) u124 124),Z512,Z512⟩,⟨Z1370,(R (R Z5585 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u109 Z2328 109),(R Z6809 u99 99),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3258 u128 128),(R Z7809 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z4895 u60 60) u124 124),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u29 Z1505 29),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2519 113),(R Z7003 u99 99),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3547⟩⟩,⟨⟨⟨Z179,Z4034,Z179,Z179⟩,⟨(R Z1037 u88 88),(R (R Z5304 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1948,Z6218,Z1948,Z1948⟩,⟨Z2785,Z7350,Z2785,Z2785⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4502 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1217 24),Z5436,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2222,(R (R Z6558 u34 34) u98 98),Z2222,Z2222⟩,⟨Z2989,(R (R Z7690 u34 34) u98 98),Z2989,Z2989⟩⟩,⟨⟨(R Z561 u76 76),Z4755,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1401,(R (R Z5640 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u109 Z2360 109),(R (R Z6843 u34 34) u98 98),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3317⟩,⟨⟨Z920,(R (R Z5099 u60 60) u124 124),Z920,Z920⟩,⟨(R u29 Z1557 29),(R (R Z5840 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2579 49),(R (R Z7085 u34 34) u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,Z5164,Z969,Z969⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5954,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2654 u60 60),(R (R Z7205 u34 34) u98 98),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z256,(R (R Z4179 u60 60) u124 124),Z256,Z256⟩,⟨Z1138,(R (R Z5337 u60 60) u124 124),Z1138,Z1138⟩,⟨Z2049,(R Z6366 u99 99),Z2049,Z2049⟩,⟨(R u103 Z2832 103),Z7495,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z406,Z4575,Z406,Z406⟩,⟨Z1311,(R (R Z5500 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2270,(R Z6722 u99 99),Z2270,Z2270⟩,⟨Z3044,(R (R (R Z7734 u34 34) u98 98) u99 99),Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4797,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1441,(R (R Z5705 u60 60) u124 124),Z1441,Z1441⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6912,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3405⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z993,(R (R Z5205 u60 60) u124 124),Z993,Z993⟩,⟨Z1828,Z6030,Z1828,Z1828⟩,⟨(R u113 Z2714 113),(R (R (R Z7248 u34 34) u98 98) u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z289,Z4256,Z289,Z289⟩,⟨(R u24 Z1158 24),(R Z5368 u96 96),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2139,Z6436,Z2139,Z2139⟩,⟨(R u64 (R u24 Z2858 24) 64),(R (R Z7529 u34 34) u98 98),(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨Z491,Z4679,Z491,Z491⟩,⟨Z1351,(R (R (R Z5539 u60 60) u96 96) u124 124),Z1351,Z1351⟩,⟨(R u109 Z2315 109),(R (R Z6769 u34 34) u98 98),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3171 64),(R (R Z7757 u34 34) u98 98),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4846 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1491 93),(R Z5736 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2507 113),Z6985,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3488⟩⟩,⟨⟨⟨Z141,Z3888,Z141,Z141⟩,⟨Z1009,(R Z5263 u96 96),Z1009,Z1009⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6146,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2772,Z7321,Z2772,Z2772⟩⟩,⟨⟨(R Z325 u39 39),(R Z4379 u96 96),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u24 Z1205 24),Z5407,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2189,(R (R (R Z6536 u34 34) u98 98) u99 99),Z2189,Z2189⟩,⟨(R u113 Z2933 113),(R (R Z7592 u34 34) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4718,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1384,(R Z5599 u96 96),Z1384,Z1384⟩,⟨(R u45 Z2332 45),(R (R Z6829 u34 34) u98 98),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3263⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5062 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1510 29),(R (R Z5776 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2526 49),(R Z7012 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3572⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4039 u60 60) u124 124),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u29 Z1044 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1973 u98 98) u104 104),Z6252,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R Z2811 u39 39),(R (R Z7356 u34 34) u98 98),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4519 u96 96),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 Z1221 24),(R (R Z5451 u60 60) u124 124),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R Z2237 u99 99),(R (R Z6572 u99 99) u104 104),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z2993 u124 124),(R (R Z7694 u34 34) u98 98),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4765 u60 60) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1406,Z5648,Z1406,Z1406⟩,⟨(R u109 Z2364 109),(R (R Z6848 u99 99) u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3321⟩,⟨⟨Z926,Z5117,Z926,Z926⟩,⟨(R u29 Z1567 29),(R (R Z5850 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2590 49),(R (R Z7118 u34 34) u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31292 ok31292)
